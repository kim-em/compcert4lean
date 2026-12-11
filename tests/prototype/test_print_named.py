"""Check the bridge's print_named operation through the Python bridge client."""

import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
from compile_batch import working_directory
from compile_c import parse_args
from prototype import BUILD, REPO, BridgeServer, CompileError, LeanSession, compile_source, prepare

SOURCE = r"""
#include <stdarg.h>
#include <stdio.h>
struct flags { unsigned low : 1; unsigned : 3; unsigned high : 4; };
struct flags settings = {1, 2};
static int hidden = 5;
#pragma section ODD "\xff.odd" "\xff.odd" standard RW
#pragma use_section ODD odd
int odd = 6;
_Alignas(64) int aligned[4] = {1, 2, 3, 4};
const int table[3] = {7, 8, 9};
int *pointers[2] = {&hidden, &aligned[1]};
int counter;
signed char bytes[2] = {-1, 17};
static int twice(int value) { return 2 * value; }
inline int square(int value) { return value * value; }
int apply(int value) {
  counter += twice(value) + hidden + table[value % 3] + *pointers[value & 1];
  printf("%s %d\n", "apply", counter);
  return counter;
}
int sum(int count, ...) {
  va_list arguments;
  int total = 0;
  va_start(arguments, count);
  while (count-- > 0) total += va_arg(arguments, int);
  va_end(arguments);
  return total;
}
"""

# Expanding a variadic function's frame interns __compcert_va_saveregs.
VARIADIC = r"""
int sentinel = 1;
int first(int count, ...) {
  __builtin_va_list arguments;
  int total = 0;
  __builtin_va_start(arguments, count);
  while (count-- > 0) total += __builtin_va_arg(arguments, int);
  return total;
}
"""

# Two translation units with clashing statics, linked by merge_units below.
UNIT_A = r"""
#include <stdio.h>
static int count = 1;
static int helper(void) { return count; }
int b(void);
int a(void) { return helper(); }
int main(void) { printf("%d %d\n", a(), b()); return 0; }
"""
UNIT_B = r"""
static int count = 2;
static int helper(void) { return count * 10; }
int b(void) { return helper(); }
"""


def map_identifiers(value, rename):
    """Rename the identifiers in an Asm interchange value, leaving labels alone."""
    if not isinstance(value, list):
        return value
    match value:
        case ["Pcall_s" | "Pjmp_s" as tag, identifier, signature]:
            return [tag, rename(identifier), signature]
        case ["Pmov_rs", register, identifier]:
            return ["Pmov_rs", register, rename(identifier)]
        case ["Addrmode", base, index, ["inr", [identifier, offset]]]:
            return ["Addrmode", base, index, ["inr", [rename(identifier), offset]]]
        case ["BA_loadglobal", chunk, identifier, offset]:
            return ["BA_loadglobal", chunk, rename(identifier), offset]
        case ["BA_addrglobal" | "Init_addrof" as tag, identifier, offset]:
            return [tag, rename(identifier), offset]
    return [map_identifiers(child, rename) for child in value]


def merge_units(units):
    """Link (unit name, csyntax, asm) triples into one renumbered program, with
    statics renamed to name.unit, as a client linking in Lean would."""
    keys, names, chosen, public, main = {}, {}, {}, set(), None
    def defined(definition):
        kind, body = definition
        return body[0] == "Internal" if kind == "Gfun" else bool(body[2])
    order = []
    for unit, csyntax, asm in units:
        facts = dict((number, entry) for number, entry in csyntax["declarations"])
        local = {}
        for number, name in csyntax["names"]:
            static = facts.get(number, {}).get("storage") == "static"
            key = f"{name}.{unit}" if static else name
            local[number] = keys.setdefault(key, str(len(keys) + 1))
            names[local[number]] = key
        _, definitions, unit_public, unit_main = asm["program"]
        for number, definition in definitions:
            identifier = local[number]
            entry = (map_identifiers(definition, local.__getitem__), facts.get(number))
            if identifier not in chosen:
                order.append(identifier)
                chosen[identifier] = entry
            elif defined(definition):
                assert not defined(chosen[identifier][0]), names[identifier]
                chosen[identifier] = entry
        public |= {local[number] for number in unit_public}
        main = main or local[unit_main]
    program = ["AProgram", [[identifier, chosen[identifier][0]] for identifier in order], sorted(public), main]
    declarations = [[identifier, chosen[identifier][1]] for identifier in order if chosen[identifier][1]]
    asm = {key: units[0][2][key] for key in ["format", "target", "allocator"]}
    return {**asm, "program": program}, [[number, name] for number, name in names.items()], declarations


FLAGS = [(["-O0"], {"pic": False, "pie": False, "common": False, "optimization": "O0"}),
         (["-O2"], {"pic": False, "pie": False, "common": False, "optimization": "O2"}),
         (["-O0", "-fpic"], {"pic": True, "pie": False, "common": False, "optimization": "O0"}),
         (["-O2", "-fcommon"], {"pic": False, "pie": False, "common": True, "optimization": "O2"})]


class PrintNamedTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root = (REPO.parent / "CompCert").resolve()
        prepare(cls.root)
        cls.artifacts = Path(tempfile.mkdtemp(prefix="print-named-test-", dir=BUILD))
        print(f"Artifacts: {cls.artifacts}", flush=True)

    def setUp(self):
        self.folder = self.artifacts / self._testMethodName
        self.folder.mkdir()
        self.session = BridgeServer(self.root, self.folder)
        self.lean = LeanSession(self.folder)
        self.addCleanup(self.session.close)
        self.addCleanup(self.lean.close)
        self.source = self.folder / "unit.c"
        self.source.write_bytes(SOURCE.replace("\\xff", "\xff").encode("latin-1"))

    def compile(self, label, flags, source=None):
        folder = self.folder / label
        with working_directory(self.folder):
            compile_source(parse_args([str(source or self.source), *flags, "-S", "-o", str(self.folder / (label + ".s")),
                                       "--compcert-root", str(self.root)]),
                           prepared=True, artifact_dir=folder, lean_session=self.lean,
                           bridge_session=self.session)
        return folder, json.loads((folder / "csyntax.json").read_text())

    def print_named(self, folder, configuration, names, declarations=None, *, input=None, label="named",
                    defaults=False):
        request = {"operation": "print_named", "root": str(self.root), "configuration": configuration,
                   "names": names, "input": str(input or folder / "asm.json"),
                   "output": str(folder / (label + ".s"))}
        if declarations is not None:
            request["declarations"] = declarations
        if defaults is not False:
            request["default_declarations"] = defaults
        self.session.request(request, deadline=time.monotonic() + 120)
        return (folder / (label + ".s")).read_text("latin-1")

    def test_declarations_reproduce_print(self):
        for index, (flags, configuration) in enumerate(FLAGS):
            with self.subTest(flags=flags):
                folder, csyntax = self.compile(str(index), flags)
                printed = self.print_named(folder, configuration, csyntax["names"], csyntax["declarations"])
                self.assertEqual(printed, (folder / "output.s").read_text("latin-1"))
                self.assertRegex(printed, r"\.align\s+64\s*\n\s*\.globl\s+aligned")
                self.assertIn("call\t__compcert_va_saveregs", printed)
                self.assertTrue(any(name == "" for _, name in csyntax["names"]))
                self.assertIn(["user", [255] + [ord(c) for c in ".odd"], True, False],
                              [section for _, facts in csyntax["declarations"] for section in facts["sections"]])

    def test_expansion_atoms_avoid_supplied_identifiers(self):
        source = self.folder / "variadic.c"
        source.write_text(VARIADIC)
        configuration = FLAGS[0][1]
        folder, csyntax = self.compile("variadic", FLAGS[0][0], source)
        for label, declarations in [("named", csyntax["declarations"]), ("plain", None)]:
            with self.subTest(label):
                printed = self.print_named(folder, configuration, csyntax["names"], declarations, label=label,
                                           defaults=declarations is None)
                self.assertRegex(printed, r"\.globl\s+sentinel\s*\nsentinel:")
                self.assertRegex(printed, r"\.globl\s+first\s*\nfirst:")
                self.assertIn("call\t__compcert_va_saveregs", printed)
        self.assertEqual(self.print_named(folder, configuration, csyntax["names"], csyntax["declarations"]),
                         (folder / "output.s").read_text("latin-1"))
        # A program renumbered from 1, as a client linking in Lean produces: the
        # interned helper must not take the atom of a supplied identifier.
        asm = json.loads((folder / "asm.json").read_text())
        _, definitions, public, main = asm["program"]
        sentinel = {name: number for number, name in csyntax["names"]}["sentinel"]
        variable = next(definition for number, definition in definitions if number == sentinel)
        definitions = [[number, variable if number == "1" else definition] for number, definition in definitions]
        asm["program"] = ["AProgram", definitions, sorted(set(public) | {"1"}), main]
        renumbered = folder / "renumbered.json"
        renumbered.write_text(json.dumps(asm))
        names = [[number, "extra" if number == "1" else name] for number, name in csyntax["names"]]
        printed = self.print_named(folder, configuration, names, input=renumbered, label="renumbered",
                                   defaults=True)
        self.assertRegex(printed, r"\.globl\s+extra\s*\nextra:")
        self.assertEqual(printed.count("__compcert_va_saveregs"), 1)

    def test_two_units_link_and_run(self):
        flags, configuration = FLAGS[0]
        units = []
        for unit, text in [("a", UNIT_A), ("b", UNIT_B)]:
            source = self.folder / (unit + ".c")
            source.write_text(text)
            folder, csyntax = self.compile(unit, flags, source)
            units.append((unit, csyntax, json.loads((folder / "asm.json").read_text())))
        asm, names, declarations = merge_units(units)
        linked = self.folder / "linked.json"
        linked.write_text(json.dumps(asm))
        printed = self.print_named(self.folder, configuration, names, declarations, input=linked, label="linked")
        for symbol in ["count.a", "count.b", "helper.a", "helper.b"]:
            self.assertRegex(printed, rf"\n{re.escape(symbol)}:")
            self.assertNotRegex(printed, rf"\.globl\s+{re.escape(symbol)}\b")
        program = self.folder / "linked"
        subprocess.run(["cc", "-no-pie", "-o", str(program), str(self.folder / "linked.s"),
                        str(self.root / "runtime/libcompcert.a")], check=True)
        result = subprocess.run([str(program)], capture_output=True, text=True, check=True, timeout=10)
        self.assertEqual(result.stdout, "1 20\n")

    def test_inline_assembly_is_rejected(self):
        source = self.folder / "inline.c"
        source.write_text('int counter;\nint get(void) { int value;\n'
                          'asm("movl counter(%%rip), %0" : "=r"(value)); return value; }\n')
        flags, configuration = FLAGS[0]
        folder, csyntax = self.compile("inline", flags + ["-finline-asm"], source)
        with self.assertRaises(CompileError):
            self.print_named(folder, configuration, csyntax["names"], csyntax["declarations"])

    def test_names_only_follows_public_list(self):
        configuration = FLAGS[0][1]
        folder, csyntax = self.compile("plain", FLAGS[0][0])
        with self.assertRaises(CompileError):
            self.print_named(folder, configuration, csyntax["names"], label="rejected")
        printed = self.print_named(folder, configuration, csyntax["names"], defaults=True)
        globals_ = set(re.findall(r"\.globl\s+(\S+)", printed))
        self.assertTrue({"apply", "aligned", "table", "pointers"} <= globals_, globals_)
        self.assertFalse({"hidden", "twice"} & globals_, globals_)
        asm = json.loads((folder / "asm.json").read_text())
        bare = folder / "bare.json"
        bare.write_text(json.dumps({key: asm[key] for key in ["format", "target", "allocator", "program"]}))
        self.assertEqual(self.print_named(folder, configuration, csyntax["names"], input=bare, label="bare",
                                          defaults=True), printed)

    def test_invalid_requests_are_rejected(self):
        configuration = FLAGS[0][1]
        folder, csyntax = self.compile("plain", FLAGS[0][0])
        names, declarations = csyntax["names"], csyntax["declarations"]
        identifier = {name: number for number, name in names}
        asm = json.loads((folder / "asm.json").read_text())
        legacy = folder / "legacy.json"
        legacy.write_text(json.dumps({**asm, "format": "compcert4lean-prototype-v2"}))
        noncanonical = [["0" + number, name] for number, name in names]
        undeclared = folder / "undeclared.json"
        _, definitions, public, main = asm["program"]
        undeclared.write_text(json.dumps({**asm, "program": ["AProgram", [
            entry for entry in definitions if entry[0] != identifier["printf"]],
            [number for number in public if number != identifier["printf"]], main]}))
        patched = lambda symbol, **fields: [[number, {**facts, **fields}] if number == identifier[symbol]
                                            else [number, facts] for number, facts in declarations]
        renamed = lambda old, new: [[number, new if name == old else name] for number, name in names]
        odd_section = [section for number, facts in declarations if number == identifier["odd"]
                       for section in facts["sections"]][0]
        debug = folder / "debug.json"
        annotation = ["Pbuiltin", ["EF_debug", "3", identifier["apply"], []], [], ["BR_none"]]
        debug.write_text(json.dumps({**asm, "program": ["AProgram", [
            [number, ["Gfun", ["Internal", ["Asm_coq_function", definition[1][1][1],
                                            [annotation] + definition[1][1][2]]]]]
            if number == identifier["apply"] else [number, definition]
            for number, definition in definitions], public, main]}))
        cases = {
            "duplicate identifier": (names + [names[0]], None, None, configuration),
            "noncanonical identifier": (noncanonical, None, None, configuration),
            "missing name": ([entry for entry in names if entry[1] != "apply"], None, None, configuration),
            "shared name": ([[number, "apply" if name == "twice" else name] for number, name in names],
                            None, None, configuration),
            "empty symbol name": ([[number, "" if name == "twice" else name] for number, name in names],
                                  None, None, configuration),
            "label namespace": ([[number, ".L100" if name == "twice" else name] for number, name in names],
                                None, None, configuration),
            "unnamed reference": ([entry for entry in names if entry[1] != "printf"], None, undeclared,
                                  configuration),
            "label reference": (renamed("printf", ".L5"), None, undeclared, configuration),
            "mask name": (renamed("twice", "__negd_mask"), None, None, configuration),
            "defined helper": (renamed("twice", "__compcert_va_saveregs"), None, None, configuration),
            "runtime prefix": (renamed("twice", "__compcert_mine"), None, None, configuration),
            "runtime section": (names, [[number, {**facts, "sections": [["user", "__compcert_va_saveregs", True, False]]}]
                                        if number == identifier["odd"] else [number, facts]
                                        for number, facts in declarations], None, configuration),
            "alignment dropped": (names, patched("aligned", alignment=None), None, configuration),
            "zero alignment": (names, patched("aligned", alignment="0"), None, configuration),
            "alignment not a power of two": (names, patched("aligned", alignment="48"), None, configuration),
            "conflicting section flags": (names, patched("hidden", sections=[[*odd_section[:2], False, False]]),
                                          None, configuration),
            "quote in section name": (names, patched("odd", sections=[["user", 'odd" ,"ax', True, False]]),
                                      None, configuration),
            "newline in section name": (names, patched("odd", sections=[["user", "odd\n\tnop", True, False]]),
                                        None, configuration),
            "debug annotation": (names, declarations, debug, configuration),
            "variable sections": (names, patched("aligned", sections=[["data", "init"], ["data", "init"]]),
                                  None, configuration),
            "function sections": (names, patched("apply", sections=[["text"], ["literal", "0"]]),
                                  None, configuration),
            "function alignment": (names, patched("apply", alignment="16"), None, configuration),
            "string literal name": (renamed("bytes", "__stringlit_9.unit"), None, None, configuration),
            "quoted name": (renamed("twice", '"__compcert_va_saveregs"'), None, None, configuration),
            "leading digit": (renamed("twice", "2twice"), None, None, configuration),
            "location counter": (renamed("twice", "."), None, None, configuration),
            "section name": (renamed("twice", [255] + [ord(c) for c in ".odd"]), declarations, None, configuration),
            "relocation mismatch": (names, None, None, {**configuration, "pic": True}),
            "format version": (names, None, legacy, configuration),
            "missing declaration": (names, [entry for entry in declarations if entry[0] != identifier["apply"]],
                                    None, configuration),
            "duplicate declaration": (names, declarations + [declarations[0]], None, configuration),
            "visibility": (names, [[number, {**facts, "storage": "default"}] if number == identifier["hidden"]
                                   else [number, facts] for number, facts in declarations], None, configuration),
        }
        for label, (case_names, case_declarations, case_input, case_configuration) in cases.items():
            with self.subTest(label):
                with self.assertRaises(CompileError):
                    self.print_named(folder, case_configuration, case_names, case_declarations,
                                     input=case_input, label="rejected", defaults=case_declarations is None)
                self.assertIsNone(self.session.process)
        for label, case_declarations, defaults in [("neither", None, False), ("both", declarations, True),
                                                   ("opt-out", None, "yes")]:
            with self.subTest(label):
                with self.assertRaises(CompileError):
                    self.print_named(folder, configuration, names, case_declarations, label="rejected",
                                     defaults=defaults)
                self.assertIsNone(self.session.process)
        printed = self.print_named(folder, configuration, names, declarations)
        self.assertEqual(printed, (folder / "output.s").read_text("latin-1"))
        self.print_named(folder, configuration, names, input=undeclared, label="undeclared", defaults=True)
        common_flags, common = FLAGS[3]
        common_folder, common_csyntax = self.compile("common", common_flags)
        with self.assertRaises(CompileError):
            self.print_named(common_folder, common, common_csyntax["names"], label="rejected", defaults=True)


if __name__ == "__main__":
    unittest.main()
