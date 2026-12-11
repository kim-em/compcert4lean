import CompCert4Lean.Foundation.Logic
import CompCert4Lean.Foundation.Numbers
import CompCert4Lean.Backend.Tunneling
import CompCert4Lean.Common.Linking
import CompCert4Lean.Common.Smallstep

/-!
# Correctness surface for branch tunneling

The executable definitions in this module mirror the source proof module.
Proof obligations are recorded as transparent proposition descriptors for the
later proof-migration phase; no theorem placeholder is introduced here.
-/

namespace CompCert4Lean.Backend.Tunnelingproof

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Foundation.Logic.Rocq.Coq.Init.Specif
open CompCert4Lean.Backend.LTL
open CompCert4Lean.Backend.Tunneling
open CompCert4Lean.Backend.Locations
open CompCert4Lean.X86.Machregs
open CompCert4Lean.X86.Op
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Events
open CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Linking
open CompCert4Lean.Common.Memory
open CompCert4Lean.Common.Smallstep
open CompCert4Lean.Common.Values
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

private abbrev CompilerConfig := CompCert4Lean.Config.CompilerConfig

private def peqNode (x y : node) :
    CompCert4Lean.Foundation.Logic.Support.Sumbool (x = y) (x ≠ y) :=
  U.elt_eq x y

/-! ## Program matching and branch-map definitions -/

def match_prog (p tp : program) : Prop :=
  @match_program fundef Unit fundef Unit
    (Linker_fundef function) Linker_unit
    (fun _ f tf => tf = tunnel_fundef f)
    (fun x y : Unit => x = y) p tp

def measure_branch (u : U.t) (pc s : node) (f : node → Nat) : node → Nat :=
  fun x =>
    match peqNode (U.repr u s) pc with
    | .left _ => f x
    | .right _ =>
        match peqNode (U.repr u x) pc with
        | .left _ => f x + f s + 1
        | .right _ => f x

def measure_cond (u : U.t) (pc s1 s2 : node) (f : node → Nat) : node → Nat :=
  fun x =>
    match peqNode (U.repr u s1) pc with
    | .left _ => f x
    | .right _ =>
        match peqNode (U.repr u x) pc with
        | .left _ => f x + Nat.max (f s1) (f s2) + 1
        | .right _ => f x

def branch_map_correct_1 (c : code) (u : U.t) (f : node → Nat) : Prop :=
  ∀ pc,
    match PTree.get pc c with
    | some (Lbranch s :: _) =>
        U.repr u pc = pc ∨ (U.repr u pc = U.repr u s ∧ f s < f pc)
    | _ => U.repr u pc = pc

def branch_map_correct_2 (fn : function) (c : code) (u : U.t)
    (f : node → Nat) : Prop :=
  ∀ pc,
    match PTree.get pc fn.fn_code with
    | some (Lbranch s :: _) =>
        U.repr u pc = pc ∨ (U.repr u pc = U.repr u s ∧ f s < f pc)
    | some (Lcond _cond _args s1 s2 :: _) =>
        U.repr u pc = pc ∨
          (PTree.get pc c = none ∧ U.repr u pc = U.repr u s1 ∧
            U.repr u pc = U.repr u s2 ∧ f s1 < f pc ∧ f s2 < f pc)
    | _ => U.repr u pc = pc

def code_compat (fn : function) (c : code) : Prop :=
  ∀ pc b, PTree.get pc c = some b → PTree.get pc fn.fn_code = some b

def code_invariant (c0 c1 c2 : code) : Prop :=
  ∀ pc, PTree.get pc c0 = none → PTree.get pc c1 = PTree.get pc c2

def branch_map_correct (fn : function) (u : U.t) (f : node → Nat) : Prop :=
  ∀ pc,
    match PTree.get pc fn.fn_code with
    | some (Lbranch s :: _) =>
        U.repr u pc = pc ∨ (U.repr u pc = U.repr u s ∧ f s < f pc)
    | some (Lcond _cond _args s1 s2 :: _) =>
        U.repr u pc = pc ∨
          (U.repr u pc = U.repr u s1 ∧ U.repr u pc = U.repr u s2 ∧
            f s1 < f pc ∧ f s2 < f pc)
    | _ => U.repr u pc = pc

def branch_target (fn : function) (pc : node) : node :=
  U.repr (record_gotos fn) pc

/-! The source witness is computational: proof erasure removes only its
correctness field, while retaining the function built by the two folds.  Keep
that executable carrier separate from the source-shaped result descriptor. -/

private def record_branch_measure
    (st : U.t × (node → Nat)) (pc : node) (b : bblock) : U.t × (node → Nat) :=
  match b with
  | Lbranch s :: _ =>
      (U.union st.1 pc s, measure_branch st.1 pc s st.2)
  | _ => st

private def record_branches_measure (fn : function) : U.t × (node → Nat) :=
  PTree.fold record_branch_measure fn.fn_code (U.empty, fun _ => 0)

private def record_cond_measure
    (st : (((code × U.t) × Bool) × (node → Nat)))
    (pc : node) (b : bblock) : (((code × U.t) × Bool) × (node → Nat)) :=
  let next := record_cond st.1 pc b
  match b with
  | Lcond _cond _args s1 s2 :: _ =>
      match peqNode (U.repr st.1.1.2 s1) (U.repr st.1.1.2 s2) with
      | .left _ => (next, measure_cond st.1.1.2 pc s1 s2 st.2)
      | .right _ => (next, st.2)
  | _ => (next, st.2)

private def record_conds_1_witness (cu : code × U.t) (f : node → Nat) :
    node → Nat :=
  (PTree.fold record_cond_measure cu.1 (((cu.1, cu.2), false), f)).2

private def record_conds_1_measure (cu : code × U.t) (f : node → Nat) :
    (((code × U.t) × Bool) × (node → Nat)) :=
  (record_conds_1 cu, record_conds_1_witness cu f)

private abbrev cond_measure_state := (code × U.t) × (node → Nat)

private def record_conds_measure_rel
    (s' s : cond_measure_state) : Prop :=
  PTree_Properties.cardinal s'.1.1 < PTree_Properties.cardinal s.1.1

private theorem record_conds_measure_rel_wf :
    WellFounded record_conds_measure_rel := by
  exact InvImage.wf
    (fun s : cond_measure_state => PTree_Properties.cardinal s.1.1)
    Nat.lt_wfRel.wf

private theorem record_conds_measure_termination :
    ∀ (cu : code × U.t) (f : node → Nat),
      (record_conds_1_measure cu f).1.2 = true →
        PTree_Properties.cardinal (record_conds_1_measure cu f).1.1.1 <
          PTree_Properties.cardinal cu.1 := by
  intro cu f hchanged
  rcases cu with ⟨c0, u0⟩
  let P : code → ((code × U.t) × Bool) → Prop := fun c s =>
    (∀ pc, PTree.get pc c = none → PTree.get pc s.1.1 = PTree.get pc c0) ∧
      (PTree_Properties.cardinal s.1.1 + (if s.2 then 1 else 0) ≤
        PTree_Properties.cardinal c0)
  have hfold : P c0 (PTree.fold record_cond c0 ((c0, u0), false)) := by
    apply PTree_Properties.fold_rec_proof
    · intro m m' a hget hP
      refine ⟨?_, hP.2⟩
      intro pc hnone
      exact hP.1 pc (by
        rw [hget pc]
        exact hnone)
    · constructor
      · intro pc hnone
        simpa [PTree.get] using hnone
      · simp [PTree_Properties.cardinal, PTree.elements, PTree.xelements]
    · intro m a k b hnone hsome hP
      rcases a with ⟨⟨c, u⟩, changed⟩
      change PTree.tree bblock at c
      unfold P at hP ⊢
      change
        (∀ pc, PTree.get pc m = none → PTree.get pc c = PTree.get pc c0) ∧
          (PTree_Properties.cardinal c + (if changed = true then 1 else 0) ≤
            PTree_Properties.cardinal c0) at hP
      have hset_none :
          ∀ pc v, PTree.get pc (PTree.set k v m) = none →
            PTree.get pc m = none := by
        intro pc v hpc
        have hset := PTree.getSet_equation (A := bblock) pc k v m
        rw [hset] at hpc
        split at hpc <;> simp_all
      have hpreserve :
          ∀ pc, PTree.get pc (PTree.set k b m) = none →
            PTree.get pc c = PTree.get pc c0 := by
        intro pc hpc
        exact hP.1 pc (hset_none pc b hpc)
      cases b with
      | nil =>
          simp [record_cond]
          exact ⟨hpreserve, hP.2⟩
      | cons instr tail =>
          cases instr with
          | Lop op args res =>
              simp [record_cond]
              exact ⟨hpreserve, hP.2⟩
          | Lload chunk addr args dst =>
              simp [record_cond]
              exact ⟨hpreserve, hP.2⟩
          | Lgetstack sl ofs ty dst =>
              simp [record_cond]
              exact ⟨hpreserve, hP.2⟩
          | Lsetstack src sl ofs ty =>
              simp [record_cond]
              exact ⟨hpreserve, hP.2⟩
          | Lstore chunk addr args src =>
              simp [record_cond]
              exact ⟨hpreserve, hP.2⟩
          | Lcall sig ros =>
              simp [record_cond]
              exact ⟨hpreserve, hP.2⟩
          | Ltailcall sig ros =>
              simp [record_cond]
              exact ⟨hpreserve, hP.2⟩
          | Lbuiltin ef args res =>
              simp [record_cond]
              exact ⟨hpreserve, hP.2⟩
          | Lbranch succ =>
              simp [record_cond]
              exact ⟨hpreserve, hP.2⟩
          | Lcond cond args s1 s2 =>
              delta record_cond
              cases hpeq : peq (U.repr u s1) (U.repr u s2) with
              | right hneq =>
                  simp [hpeq]
                  exact ⟨hpreserve, hP.2⟩
              | left heq =>
                  simp [hpeq]
                  let block : bblock := Lcond cond args s1 s2 :: tail
                  have hsome_block : PTree.get k c0 = some block := by
                    simpa [block] using hsome
                  have hcode : PTree.get k c = some block := by
                    rw [hP.1 k hnone]
                    exact hsome_block
                  have hcard := PTree_Properties.cardinal_remove_proof
                    (V := bblock) k c block hcode
                  refine ⟨?_, ?_⟩
                  · intro pc hpc
                    let block : bblock := Lcond cond args s1 s2 :: tail
                    have hpc_block :
                        PTree.get pc (PTree.set k block m) = none := by
                      simpa [block] using hpc
                    have hpc_ne : pc ≠ k := by
                      intro heqpc
                      subst pc
                      have hset := PTree.getSet_equation
                        (A := bblock) k k block m
                      rw [hset] at hpc_block
                      simp at hpc_block
                    have hpc' : PTree.get pc m = none :=
                      hset_none pc block hpc_block
                    have hremove := @PTree.getRemove_equation bblock pc k c
                    calc
                      PTree.get pc (PTree.remove k c) = PTree.get pc c := by
                        rw [hremove]
                        simp [hpc_ne]
                      _ = PTree.get pc c0 := hP.1 pc hpc'
                  · omega
          | Ljumptable arg tbl =>
              simp [record_cond]
              exact ⟨hpreserve, hP.2⟩
          | Lreturn =>
              simp [record_cond]
              exact ⟨hpreserve, hP.2⟩
  let c0tree : PTree.tree bblock := c0
  have hchanged' :
      (PTree.fold record_cond c0tree ((c0tree, u0), false)).2 = true := by
    simpa [record_conds_1_measure, record_conds_1, c0tree] using hchanged
  have hbound :
      PTree_Properties.cardinal
          (PTree.fold record_cond c0tree ((c0tree, u0), false)).1.1 +
        (if (PTree.fold record_cond c0tree ((c0tree, u0), false)).2 = true then 1 else 0) ≤
      PTree_Properties.cardinal c0tree := by
    simpa [c0tree, Prod.fst, Prod.snd] using hfold.2
  simp [hchanged'] at hbound
  have hlt :
      PTree_Properties.cardinal
          (PTree.fold record_cond c0tree ((c0tree, u0), false)).1.1 <
        PTree_Properties.cardinal c0tree := by
    omega
  simpa [record_conds_1_measure, record_conds_1, c0tree] using hlt

private def record_conds_measure_wf
    (cu : cond_measure_state) : U.t × (node → Nat) :=
  WellFounded.fix record_conds_measure_rel_wf (fun cu rec =>
    let result := record_conds_1_measure cu.1 cu.2
    match hchanged : result.1.2 with
    | true =>
      rec (result.1.1, result.2)
        (record_conds_measure_termination cu.1 cu.2 (by simpa [hchanged]))
    | false =>
      (cu.1.2, cu.2)) cu

private def record_gotos_measure (fn : function) : U.t × (node → Nat) :=
  let branches := record_branches_measure fn
  record_conds_measure_wf ((fn.fn_code, branches.1), branches.2)

/-! This is the executable companion for the source `proj1_sig` witness.
The correctness field is deliberately a separate obligation: until proof
grinding supplies a value of `record_gotos_correct_1Statement`, the executable
provider must not fabricate one. -/
structure record_gotos_correct_1_companion (fn : function) : Type where
  witness : node → Nat

def record_gotos_correct_1_provider (fn : function) :
    record_gotos_correct_1_companion fn :=
  { witness := (record_gotos_measure fn).2 }

def record_gotos_correct_1_projection (fn : function) : node → Nat :=
  (record_gotos_correct_1_provider fn).witness

def record_gotos_correct_1_bridge (fn : function) : Prop :=
  branch_map_correct fn (record_gotos fn)
    (record_gotos_correct_1_projection fn)

def count_gotos (fn : function) (pc : node) : Nat :=
  record_gotos_correct_1_projection fn pc

def tunneled_block (f : function) (b : bblock) : bblock :=
  tunnel_block (record_gotos f) b

def locmap_lessdef (ls1 ls2 : locset) : Prop :=
  ∀ l, Val.lessdef (ls1 l) (ls2 l)

inductive match_stackframes : stackframe → stackframe → Prop where
  | intro (f : function) (sp : val) (ls0 : locset) (bb : bblock)
      (tls0 : locset) :
      locmap_lessdef ls0 tls0 →
      match_stackframes
        (Stackframe f sp ls0 bb)
        (Stackframe (tunnel_function f) sp tls0 (tunneled_block f bb))

/-! Authenticated source constructor endpoint.  Keep the relation's existing
constructor while exposing its reconciled flat identity. -/
abbrev match_stackframes_intro := @match_stackframes.intro

inductive match_states : state → state → Prop where
  | intro (s : List stackframe) (f : function) (sp : val) (pc : node)
      (ls : locset) (m : mem) (ts : List stackframe) (tls : locset)
      (tm : mem) :
      list_forall2 match_stackframes s ts →
      locmap_lessdef ls tls →
      Mem.extends m tm →
      match_states (State s f sp pc ls m)
        (State ts (tunnel_function f) sp (branch_target f pc) tls tm)
  | block (s : List stackframe) (f : function) (sp : val) (bb : bblock)
      (ls : locset) (m : mem) (ts : List stackframe) (tls : locset)
      (tm : mem) :
      list_forall2 match_stackframes s ts →
      locmap_lessdef ls tls →
      Mem.extends m tm →
      match_states (Block s f sp bb ls m)
        (Block ts (tunnel_function f) sp (tunneled_block f bb) tls tm)
  | interm_branch (s : List stackframe) (f : function) (sp : val)
      (pc : node) (bb : bblock) (ls : locset) (m : mem)
      (ts : List stackframe) (tls : locset) (tm : mem) :
      list_forall2 match_stackframes s ts →
      locmap_lessdef ls tls →
      Mem.extends m tm →
      match_states (Block s f sp (Lbranch pc :: bb) ls m)
        (State ts (tunnel_function f) sp (branch_target f pc) tls tm)
  | interm_cond (s : List stackframe) (f : function) (sp : val)
      (cond : condition) (args : List mreg) (pc1 pc2 : node) (bb : bblock)
      (ls : locset) (m : mem) (ts : List stackframe) (tls : locset)
      (tm : mem) :
      list_forall2 match_stackframes s ts →
      locmap_lessdef ls tls →
      Mem.extends m tm →
      branch_target f pc1 = branch_target f pc2 →
      match_states
        (Block s f sp (Lcond cond args pc1 pc2 :: bb) ls m)
        (State ts (tunnel_function f) sp (branch_target f pc1) tls tm)
  | call (s : List stackframe) (f : fundef) (ls : locset) (m : mem)
      (ts : List stackframe) (tls : locset) (tm : mem) :
      list_forall2 match_stackframes s ts →
      locmap_lessdef ls tls →
      Mem.extends m tm →
      match_states (Callstate s f ls m)
        (Callstate ts (tunnel_fundef f) tls tm)
  | return (s : List stackframe) (ls : locset) (m : mem)
      (ts : List stackframe) (tls : locset) (tm : mem) :
      list_forall2 match_stackframes s ts →
      locmap_lessdef ls tls →
      Mem.extends m tm →
      match_states (Returnstate s ls m) (Returnstate ts tls tm)

/-! Authenticated source constructor endpoints; these aliases preserve the
exact relation propositions and constructor obligations above. -/
abbrev match_states_intro := @match_states.intro
abbrev match_states_block := @match_states.block
abbrev match_states_interm_branch := @match_states.interm_branch
abbrev match_states_interm_cond := @match_states.interm_cond
abbrev match_states_call := @match_states.call
abbrev match_states_return := @match_states.return

def measure : state → Nat
  | State _ f _ pc _ _ => count_gotos f pc * 2
  | Block _ f _ (Lbranch pc :: _) _ _ => count_gotos f pc * 2 + 1
  | Block _ f _ (Lcond _ _ pc1 pc2 :: _) _ _ =>
      Nat.max (count_gotos f pc1) (count_gotos f pc2) * 2 + 1
  | Block _ _ _ _ _ _ => 0
  | Callstate _ _ _ _ => 0
  | Returnstate _ _ _ => 0

/-! ## Exact statement descriptors for later proof migration -/

def transf_program_matchStatement : Prop :=
  ∀ p : program, match_prog p (tunnel_program p)

def record_branch_correctStatement : Type :=
  ∀ (c : code) (u : U.t) (f : node → Nat) (pc : node) (b : bblock),
    branch_map_correct_1 (PTree.remove pc c) u f →
    PTree.get pc c = some b →
    sig (fun f' : node → Nat =>
      branch_map_correct_1 c (record_branch u pc b) f')

def record_branches_correctStatement : Type :=
  ∀ fn : function,
    sig (fun f : node → Nat =>
      branch_map_correct_1 fn.fn_code (record_branches fn) f)

def record_cond_correctStatement : Type :=
  ∀ (fn : function) (c : code) (u : U.t) (changed : Bool)
    (f : node → Nat) (pc : node) (b : bblock),
    branch_map_correct_2 fn c u f →
    PTree.get pc fn.fn_code = some b →
    PTree.get pc c ≠ none →
    sig (fun f' : node → Nat =>
      branch_map_correct_2 fn
        (record_cond ((c, u), changed) pc b).1.1
        (record_cond ((c, u), changed) pc b).1.2 f')

def record_conds_1_correctStatement : Type :=
  ∀ (fn : function) (c : code) (u : U.t) (f : node → Nat),
    branch_map_correct_2 fn c u f →
      code_compat fn c →
      -- `PLift` keeps the Coq proof component inside this Type-level product.
      PLift (code_compat fn (record_conds_1 (c, u)).1.1) ×
      sig (fun f' : node → Nat =>
        branch_map_correct_2 fn
          (record_conds_1 (c, u)).1.1 (record_conds_1 (c, u)).1.2 f')

def record_conds_correctStatement : Type :=
  ∀ (fn : function) (cu : code × U.t),
    sig (fun f : node → Nat => branch_map_correct_2 fn cu.1 cu.2 f) →
    code_compat fn cu.1 →
    sig (fun f : node → Nat =>
      branch_map_correct fn (record_conds cu) f)

def record_gotos_correct_1Statement : Type :=
  ∀ fn : function,
    sig (fun f : node → Nat => branch_map_correct fn (record_gotos fn) f)

def record_gotos_correctStatement : Prop :=
  ∀ (fn : function) (pc : node),
    match PTree.get pc fn.fn_code with
    | some (Lbranch s :: _) =>
        branch_target fn pc = pc ∨
          (branch_target fn pc = branch_target fn s ∧
            count_gotos fn s < count_gotos fn pc)
    | some (Lcond _cond _args s1 s2 :: _) =>
        branch_target fn pc = pc ∨
          (branch_target fn pc = branch_target fn s1 ∧
            branch_target fn pc = branch_target fn s2 ∧
            count_gotos fn s1 < count_gotos fn pc ∧
            count_gotos fn s2 < count_gotos fn pc)
    | _ => branch_target fn pc = pc

def functions_translatedStatement : Prop :=
  ∀ (prog tprog : program), match_prog prog tprog →
    ∀ (v : val) (f : fundef),
      Genv.find_funct (Genv.globalenv prog) v = some f →
      Genv.find_funct (Genv.globalenv tprog) v = some (tunnel_fundef f)

def function_ptr_translatedStatement : Prop :=
  ∀ (prog tprog : program), match_prog prog tprog →
    ∀ (v : block) (f : fundef),
      Genv.find_funct_ptr (Genv.globalenv prog) v = some f →
      Genv.find_funct_ptr (Genv.globalenv tprog) v = some (tunnel_fundef f)

def symbols_preservedStatement : Prop :=
  ∀ (prog tprog : program), match_prog prog tprog →
    ∀ id, Genv.find_symbol (Genv.globalenv tprog) id =
      Genv.find_symbol (Genv.globalenv prog) id

def senv_preservedStatement : Prop :=
  ∀ (prog tprog : program), match_prog prog tprog →
    Senv.equiv (Genv.to_senv (Genv.globalenv prog))
      (Genv.to_senv (Genv.globalenv tprog))

def sig_preservedStatement : Prop :=
  ∀ f : fundef, funsig (tunnel_fundef f) = funsig f

def reglist_lessdefStatement : Prop :=
  ∀ (rl : List mreg) (ls1 ls2 : locset),
    locmap_lessdef ls1 ls2 →
    Val.lessdef_list (reglist ls1 rl) (reglist ls2 rl)

def locmap_set_lessdefStatement : Prop :=
  ∀ (ls1 ls2 : locset) (v1 v2 : val) (l : loc),
    locmap_lessdef ls1 ls2 → Val.lessdef v1 v2 →
    locmap_lessdef (Locmap.set l v1 ls1) (Locmap.set l v2 ls2)

def locmap_set_undef_lessdefStatement : Prop :=
  ∀ (ls1 ls2 : locset) (l : loc), locmap_lessdef ls1 ls2 →
    locmap_lessdef (Locmap.set l Vundef ls1) ls2

def locmap_undef_regs_lessdefStatement : Prop :=
  ∀ (rl : List mreg) (ls1 ls2 : locset), locmap_lessdef ls1 ls2 →
    locmap_lessdef (undef_regs rl ls1) (undef_regs rl ls2)

def locmap_undef_regs_lessdef_1Statement : Prop :=
  ∀ (rl : List mreg) (ls1 ls2 : locset), locmap_lessdef ls1 ls2 →
    locmap_lessdef (undef_regs rl ls1) ls2

def locmap_getpair_lessdefStatement : Prop :=
  ∀ (p : rpair loc) (ls1 ls2 : locset), locmap_lessdef ls1 ls2 →
    Val.lessdef (Locmap.getpair p ls1) (Locmap.getpair p ls2)

def locmap_getpairs_lessdefStatement : Prop :=
  ∀ (pl : List (rpair loc)) (ls1 ls2 : locset), locmap_lessdef ls1 ls2 →
    Val.lessdef_list (pl.map (fun p => Locmap.getpair p ls1))
      (pl.map (fun p => Locmap.getpair p ls2))

def locmap_setpair_lessdefStatement : Prop :=
  ∀ (p : rpair mreg) (ls1 ls2 : locset) (v1 v2 : val),
    locmap_lessdef ls1 ls2 → Val.lessdef v1 v2 →
    locmap_lessdef (Locmap.setpair p v1 ls1) (Locmap.setpair p v2 ls2)

def locmap_setres_lessdefStatement : Prop :=
  ∀ (res : builtin_res mreg) (ls1 ls2 : locset) (v1 v2 : val),
    locmap_lessdef ls1 ls2 → Val.lessdef v1 v2 →
    locmap_lessdef (Locmap.setres res v1 ls1) (Locmap.setres res v2 ls2)

def locmap_undef_caller_save_regs_lessdefStatement : Prop :=
  ∀ (cfg : CompilerConfig) (ls1 ls2 : locset), locmap_lessdef ls1 ls2 →
    locmap_lessdef (undef_caller_save_regs cfg ls1)
      (undef_caller_save_regs cfg ls2)

def find_function_translatedStatement : Prop :=
  ∀ (prog tprog : program), match_prog prog tprog →
    ∀ (ros : Sum mreg ident) (ls tls : locset) (fd : fundef),
      locmap_lessdef ls tls →
      find_function (Genv.globalenv prog) ros ls = some fd →
      find_function (Genv.globalenv tprog) ros tls = some (tunnel_fundef fd)

def call_regs_lessdefStatement : Prop :=
  ∀ (ls1 ls2 : locset), locmap_lessdef ls1 ls2 →
    locmap_lessdef (call_regs ls1) (call_regs ls2)

def return_regs_lessdefStatement : Prop :=
  ∀ (cfg : CompilerConfig) (caller1 callee1 caller2 callee2 : locset),
    locmap_lessdef caller1 caller2 → locmap_lessdef callee1 callee2 →
    locmap_lessdef (return_regs cfg caller1 callee1)
      (return_regs cfg caller2 callee2)

def match_parent_locsetStatement : Prop :=
  ∀ (s ts : List stackframe),
    list_forall2 match_stackframes s ts →
    locmap_lessdef (parent_locset s) (parent_locset ts)

def tunnel_step_correctStatement
    [binary64_certificate :
      CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
        (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
    [binary32_certificate :
      CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
        (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)] : Prop :=
  ∀ (cfg : CompilerConfig) (xi : ExternalCalls) (prog tprog : program),
    match_prog prog tprog →
    ∀ (st1 : state) (t : trace) (st2 : state),
      step (binary64_certificate := binary64_certificate)
        (binary32_certificate := binary32_certificate)
        cfg xi (Genv.globalenv prog) st1 t st2 →
      ∀ st1', match_states st1 st1' →
        (∃ st2',
          step (binary64_certificate := binary64_certificate)
            (binary32_certificate := binary32_certificate)
            cfg xi (Genv.globalenv tprog) st1' t st2' ∧
          match_states st2 st2') ∨
        (measure st2 < measure st1 ∧ t = E0 ∧ match_states st2 st1')

def transf_initial_statesStatement : Prop :=
  ∀ (prog tprog : program), match_prog prog tprog →
    ∀ st1, initial_state prog st1 →
      ∃ st2, initial_state tprog st2 ∧ match_states st1 st2

def transf_final_statesStatement : Prop :=
  ∀ (st1 st2 : state) (r : CompCert4Lean.Lib.Integers.int),
    match_states st1 st2 → final_state st1 r → final_state st2 r

def transf_program_correctStatement
    [binary64_certificate :
      CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
        (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
    [binary32_certificate :
      CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
        (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)] : Prop :=
  ∀ (cfg : CompilerConfig) (xi : ExternalCalls) (prog tprog : program),
    match_prog prog tprog →
    forward_simulation
      (semantics (binary64_certificate := binary64_certificate)
        (binary32_certificate := binary32_certificate) cfg xi prog)
      (semantics (binary64_certificate := binary64_certificate)
        (binary32_certificate := binary32_certificate) cfg xi tprog)

end CompCert4Lean.Backend.Tunnelingproof

namespace CompCert4Lean.Backend.Tunnelingproof

open CompCert4Lean.Backend.Tunneling
open CompCert4Lean.Backend.LTL
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Linking
open CompCert4Lean.Lib.Coqlib

theorem transf_program_match : transf_program_matchStatement := by
  letI : Linker fundef := Linker_fundef function
  letI : Linker program := Linker_prog fundef Unit
  intro p
  unfold match_prog tunnel_program
    CompCert4Lean.Common.AST.transform_program
  constructor
  · induction p.prog_defs with
    | nil => exact list_forall2.nil _
    | cons hd tl ih =>
        cases hd with
        | mk id gd =>
            cases gd with
            | Gfun f =>
                change list_forall2 _
                  ((id, Gfun f) :: tl)
                  ((id, Gfun (tunnel_fundef f)) ::
                    List.map (transform_program_globdef tunnel_fundef) tl)
                apply list_forall2.cons
                · constructor
                  · rfl
                  · apply match_globdef.match_globdef_fun (ctx' := p)
                    · exact linkorder_refl _
                    · rfl
                · exact ih
            | Gvar v =>
                change list_forall2 _
                  ((id, Gvar v) :: tl)
                  ((id, Gvar v) ::
                    List.map (transform_program_globdef tunnel_fundef) tl)
                apply list_forall2.cons
                · constructor
                  · rfl
                  · apply match_globdef.match_globdef_var
                    exact match_globvar.match_globvar_intro _ _ _ _ _ _ rfl
                · exact ih
  · exact ⟨rfl, rfl⟩

end CompCert4Lean.Backend.Tunnelingproof

namespace CompCert4Lean.Backend.Tunnelingproof

open CompCert4Lean.Backend.Tunneling
open CompCert4Lean.Backend.LTL
open CompCert4Lean.Lib.UnionFind
open CompCert4Lean.Lib.Maps

private theorem tunnel_map_get_set {M : MAP} {A : Type} (x y : M.elt)
    (v : A) (m : M.t A) :
    M.get x (M.set y v m) = if _h : x = y then some v else M.get x m := by
  rw [M.gsspec]
  cases hxy : M.elt_eq x y with
  | left h => simp [h]
  | right h => simp [h]

private theorem tunnel_repr_res_none {M : MAP} (uf : UF.t M) (a : UF.elt M) :
    M.get (UF.repr M uf a) uf.m = none := by
  apply uf.mwf.induction a
  intro x ih
  rw [UF.repr_unroll_proof M uf x]
  cases h : M.get x uf.m with
  | none => simpa [h]
  | some y => simpa [h] using ih y (by
      change M.get x uf.m = some y
      exact h)

private theorem tunnel_repr_canonical {M : MAP} (uf : UF.t M) (a : UF.elt M) :
    UF.repr M uf (UF.repr M uf a) = UF.repr M uf a := by
  rw [UF.repr_none_proof M uf (UF.repr M uf a) (tunnel_repr_res_none uf a)]

private theorem tunnel_repr_none {M : MAP} (uf : UF.t M) (a : UF.elt M)
    (h : M.get a uf.m = none) : UF.repr M uf a = a :=
  UF.repr_none_proof M uf a h

private theorem tunnel_repr_some {M : MAP} (uf : UF.t M) (a a' : UF.elt M)
    (h : M.get a uf.m = some a') : UF.repr M uf a = UF.repr M uf a' :=
  UF.repr_some_proof M uf a a' h

private theorem tunnel_repr_identify_1 {M : MAP} (uf : UF.t M) (a b : UF.elt M)
    (ha : M.get a uf.m = none) (hn : UF.repr M uf b ≠ a) (x : UF.elt M)
    (hx : UF.repr M uf x ≠ a) :
    UF.repr M (UF.identify M uf a b ha hn) x = UF.repr M uf x := by
  revert hx
  apply (UF.identify M uf a b ha hn).mwf.induction x
  intro x ih hx
  rw [UF.repr_unroll_proof M (UF.identify M uf a b ha hn) x]
  cases hnew : M.get x (UF.identify M uf a b ha hn).m with
  | none =>
      simp only [hnew]
      change M.get x (M.set a b uf.m) = none at hnew
      rw [tunnel_map_get_set] at hnew
      by_cases hxa : x = a
      · subst x
        simp at hnew
      · simp [hxa] at hnew
        exact (tunnel_repr_none uf x hnew).symm
  | some y =>
      simp only [hnew]
      change M.get x (M.set a b uf.m) = some y at hnew
      rw [tunnel_map_get_set] at hnew
      by_cases hxa : x = a
      · subst x
        simp at hnew
        subst y
        exact False.elim (hx (tunnel_repr_none uf a ha))
      · simp [hxa] at hnew
        have hy : UF.repr M uf y ≠ a := by
          intro hya
          apply hx
          exact (tunnel_repr_some uf x y hnew).trans hya
        exact (ih y (by
          change M.get x (M.set a b uf.m) = some y
          rw [tunnel_map_get_set]
          simp [hxa, hnew]) hy).trans (tunnel_repr_some uf x y hnew).symm

private theorem tunnel_repr_identify_2 {M : MAP} (uf : UF.t M) (a b : UF.elt M)
    (ha : M.get a uf.m = none) (hn : UF.repr M uf b ≠ a) (x : UF.elt M)
    (hx : UF.repr M uf x = a) :
    UF.repr M (UF.identify M uf a b ha hn) x = UF.repr M uf b := by
  revert hx
  apply (UF.identify M uf a b ha hn).mwf.induction x
  intro x ih hx
  rw [UF.repr_unroll_proof M (UF.identify M uf a b ha hn) x]
  cases hnew : M.get x (UF.identify M uf a b ha hn).m with
  | none =>
      simp only [hnew]
      change M.get x (M.set a b uf.m) = none at hnew
      rw [tunnel_map_get_set] at hnew
      by_cases hxa : x = a
      · subst x
        simp at hnew
      · simp [hxa] at hnew
        exact False.elim (hxa ((tunnel_repr_none uf x hnew).symm.trans hx))
  | some y =>
      simp only [hnew]
      change M.get x (M.set a b uf.m) = some y at hnew
      rw [tunnel_map_get_set] at hnew
      by_cases hxa : x = a
      · subst x
        simp at hnew
        subst y
        exact tunnel_repr_identify_1 uf a b ha hn b hn
      · simp [hxa] at hnew
        apply ih y (by
          change M.get x (M.set a b uf.m) = some y
          rw [tunnel_map_get_set]
          simp [hxa, hnew])
        exact (tunnel_repr_some uf x y hnew).symm.trans hx

private theorem tunnel_repr_union_1 {M : MAP} (uf : UF.t M) (a b x : UF.elt M)
    (hx : UF.repr M uf x ≠ UF.repr M uf a) :
    UF.repr M (UF.union M uf a b) x = UF.repr M uf x := by
  unfold UF.union
  dsimp
  split <;> rename_i h
  · rfl
  · apply tunnel_repr_identify_1
    exact hx

private theorem tunnel_repr_union_2 {M : MAP} (uf : UF.t M) (a b x : UF.elt M)
    (hx : UF.repr M uf x = UF.repr M uf a) :
    UF.repr M (UF.union M uf a b) x = UF.repr M uf b := by
  unfold UF.union
  dsimp
  split
  · next heq => exact hx.trans heq
  · next heq =>
      exact (tunnel_repr_identify_2 uf (UF.repr M uf a) (UF.repr M uf b) _ _ x hx).trans
        (tunnel_repr_canonical uf b)

private theorem tunnel_repr_union_3 {M : MAP} (uf : UF.t M) (a b : UF.elt M) :
    UF.repr M (UF.union M uf a b) b = UF.repr M uf b := by
  by_cases h : UF.repr M uf a = UF.repr M uf b
  · unfold UF.union
    dsimp
    simp [h]
  · exact tunnel_repr_union_1 uf a b b (Ne.symm h)

private theorem tunnel_sameclass_union_2 {M : MAP} (uf : UF.t M)
    (a b x y : UF.elt M) (hxy : UF.repr M uf x = UF.repr M uf y) :
    UF.repr M (UF.union M uf a b) x = UF.repr M (UF.union M uf a b) y := by
  by_cases hx : UF.repr M uf x = UF.repr M uf a
  · rw [tunnel_repr_union_2 uf a b x hx]
    rw [tunnel_repr_union_2 uf a b y (hxy.symm.trans hx)]
  · rw [tunnel_repr_union_1 uf a b x hx]
    rw [tunnel_repr_union_1 uf a b y (by
      intro hy
      exact hx (hxy.trans hy))]
    exact hxy

private theorem tunnel_u_repr_union_1 (uf : U.t) (a b x : U.elt)
    (hx : U.repr uf x ≠ U.repr uf a) :
    U.repr (U.union uf a b) x = U.repr uf x := by
  cases uf
  unfold U.repr at hx
  unfold U.repr U.union
  apply tunnel_repr_union_1
  exact hx

private theorem tunnel_u_repr_union_2 (uf : U.t) (a b x : U.elt)
    (hx : U.repr uf x = U.repr uf a) :
    U.repr (U.union uf a b) x = U.repr uf b := by
  cases uf
  unfold U.repr at hx
  unfold U.repr U.union
  apply tunnel_repr_union_2
  exact hx

private theorem tunnel_u_repr_union_3 (uf : U.t) (a b : U.elt) :
    U.repr (U.union uf a b) b = U.repr uf b := by
  cases uf
  unfold U.repr U.union
  apply tunnel_repr_union_3

private theorem tunnel_u_sameclass_union_2 (uf : U.t) (a b x y : U.elt)
    (hxy : U.repr uf x = U.repr uf y) :
    U.repr (U.union uf a b) x = U.repr (U.union uf a b) y := by
  cases uf
  unfold U.repr at hxy
  unfold U.repr U.union
  apply tunnel_sameclass_union_2
  exact hxy

def record_branch_correct : record_branch_correctStatement := by
  intro c u f pc b hmap hget
  have hpc : U.repr u pc = pc := by
    have hremove := PTree.grs_proof pc c
    have h := hmap pc
    simp only [hremove] at h
    exact h
  have hdefault : branch_map_correct_1 c u f := by
    intro p
    by_cases hppc : p = pc
    · subst p
      rw [hget]
      cases b with
      | nil => exact hpc
      | cons instr tail =>
          cases instr with
          | Lbranch s => exact Or.inl hpc
          | Lop op args res => exact hpc
          | Lload chunk addr args dst => exact hpc
          | Lgetstack sl ofs ty dst => exact hpc
          | Lsetstack src sl ofs ty => exact hpc
          | Lstore chunk addr args src => exact hpc
          | Lcall sig ros => exact hpc
          | Ltailcall sig ros => exact hpc
          | Lbuiltin ef args res => exact hpc
          | Ljumptable arg tbl => exact hpc
          | Lreturn => exact hpc
          | Lcond cond args s1 s2 => exact hpc
    · have hremove := PTree.gro_proof c hppc
      have h := hmap p
      simp only [hremove] at h
      exact h
  cases b with
  | nil => exact ⟨f, hdefault⟩
  | cons instr tail =>
      cases instr with
      | Lbranch s =>
          refine ⟨measure_branch u pc s f, ?_⟩
          intro p
          by_cases hppc : p = pc
          · subst p
            rw [hget]
            simp only [record_branch]
            cases hs : peqNode (U.repr u s) pc with
            | left heq => exact Or.inl ((tunnel_u_repr_union_2 u pc s pc rfl).trans heq)
            | right hne =>
                right
                refine ⟨(tunnel_u_repr_union_2 u pc s pc rfl).trans
                  (tunnel_u_repr_union_3 u pc s).symm, ?_⟩
                unfold measure_branch
                cases hpc' : peqNode (U.repr u pc) pc with
                | left heq => simp [hs, hpc']; omega
                | right hnepc => exact False.elim (hnepc hpc)
          · have hpreserve : U.repr u p = p → U.repr (U.union u pc s) p = p := by
              intro hp
              exact (tunnel_u_repr_union_1 u pc s p (by
                intro hrepr
                apply hppc
                exact hp.symm.trans (hrepr.trans hpc))).trans hp
            have hpmap := hdefault p
            cases hpget : PTree.get p c with
            | none =>
                simp only [hpget] at hpmap
                simpa [record_branch] using hpreserve hpmap
            | some block =>
                cases block with
                | nil =>
                    simp only [hpget] at hpmap
                    simpa [record_branch] using hpreserve hpmap
                | cons pinstr ptail =>
                    cases pinstr with
                    | Lbranch ps =>
                        simp only [hpget] at hpmap
                        simp only [record_branch] at hpmap ⊢
                        cases hpmap with
                        | inl hp => exact Or.inl (hpreserve hp)
                        | inr hp =>
                            right
                            refine ⟨tunnel_u_sameclass_union_2 u pc s p ps hp.1, ?_⟩
                            unfold measure_branch
                            cases hs : peqNode (U.repr u s) pc with
                            | left heq => simpa [hs] using hp.2
                            | right hne =>
                                cases hps : peqNode (U.repr u ps) pc with
                                | left heqps =>
                                    cases hp' : peqNode (U.repr u p) pc with
                                    | left heqp => simp [hs, hps, hp']; omega
                                    | right hnep =>
                                        exact False.elim (hnep (hp.1.trans heqps))
                                | right hneps =>
                                    cases hp' : peqNode (U.repr u p) pc with
                                    | left heqp =>
                                        exact False.elim (hneps (hp.1.symm.trans heqp))
                                    | right hnep => simpa [hs, hps, hp'] using hp.2
                    | Lop op args res => simp only [hpget] at hpmap; simpa [record_branch] using hpreserve hpmap
                    | Lload chunk addr args dst => simp only [hpget] at hpmap; simpa [record_branch] using hpreserve hpmap
                    | Lgetstack sl ofs ty dst => simp only [hpget] at hpmap; simpa [record_branch] using hpreserve hpmap
                    | Lsetstack src sl ofs ty => simp only [hpget] at hpmap; simpa [record_branch] using hpreserve hpmap
                    | Lstore chunk addr args src => simp only [hpget] at hpmap; simpa [record_branch] using hpreserve hpmap
                    | Lcall sig ros => simp only [hpget] at hpmap; simpa [record_branch] using hpreserve hpmap
                    | Ltailcall sig ros => simp only [hpget] at hpmap; simpa [record_branch] using hpreserve hpmap
                    | Lbuiltin ef args res => simp only [hpget] at hpmap; simpa [record_branch] using hpreserve hpmap
                    | Ljumptable arg tbl => simp only [hpget] at hpmap; simpa [record_branch] using hpreserve hpmap
                    | Lreturn => simp only [hpget] at hpmap; simpa [record_branch] using hpreserve hpmap
                    | Lcond cond args s1 s2 => simp only [hpget] at hpmap; simpa [record_branch] using hpreserve hpmap
      | Lop op args res => exact ⟨f, hdefault⟩
      | Lload chunk addr args dst => exact ⟨f, hdefault⟩
      | Lgetstack sl ofs ty dst => exact ⟨f, hdefault⟩
      | Lsetstack src sl ofs ty => exact ⟨f, hdefault⟩
      | Lstore chunk addr args src => exact ⟨f, hdefault⟩
      | Lcall sig ros => exact ⟨f, hdefault⟩
      | Ltailcall sig ros => exact ⟨f, hdefault⟩
      | Lbuiltin ef args res => exact ⟨f, hdefault⟩
      | Ljumptable arg tbl => exact ⟨f, hdefault⟩
      | Lreturn => exact ⟨f, hdefault⟩
      | Lcond cond args s1 s2 => exact ⟨f, hdefault⟩

end CompCert4Lean.Backend.Tunnelingproof

namespace CompCert4Lean.Backend.Tunnelingproof

open CompCert4Lean.Backend.Tunneling
open CompCert4Lean.Backend.LTL
open CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Logic.Rocq.Coq.Init.Specif
open CompCert4Lean.Lib.UnionFind
open CompCert4Lean.Lib.Maps

noncomputable def record_branches_correct : record_branches_correctStatement := by
  intro fn
  let P : PTree.t bblock → U.t → Prop := fun m u =>
    Nonempty (sig (fun f => branch_map_correct_1 m u f))
  have hfold : P fn.fn_code (PTree.fold record_branch fn.fn_code U.empty) := by
    apply PTree_Properties.fold_rec_proof (P := P)
    · intro m m' u hext hP
      let hP' := Classical.choice hP
      refine ⟨⟨hP'.1, ?_⟩⟩
      intro pc
      rw [← hext pc]
      exact hP'.2 pc
    · refine ⟨⟨fun _ => 0, ?_⟩⟩
      intro pc
      have hempty : PTree.get pc (PTree.empty bblock) = none := rfl
      rw [hempty]
      exact U.repr_empty_proof pc
    · intro m u pc bb hnone hfinal hP
      let hP' := Classical.choice hP
      have hpc : U.repr u pc = pc := by
        have hp := hP'.2 pc
        rw [hnone] at hp
        exact hp
      have hmap : branch_map_correct_1 (PTree.remove pc (PTree.set pc bb m)) u hP'.1 := by
        intro p
        rw [PTree.getRemove_equation]
        by_cases heq : p = pc
        · subst p
          simp [hpc]
        · rw [PTree.getSet_equation]
          simp [heq]
          exact hP'.2 p
      have hget : PTree.get pc (PTree.set pc bb m) = some bb := by
        simp [PTree.getSet_equation]
      exact ⟨record_branch_correct (PTree.set pc bb m) u hP'.1 pc bb hmap hget⟩
  exact Classical.choice hfold

end CompCert4Lean.Backend.Tunnelingproof

namespace CompCert4Lean.Backend.Tunnelingproof

open CompCert4Lean.Backend.Tunneling
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Linking
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

private abbrev tunneling_fundef := CompCert4Lean.Backend.LTL.fundef

private theorem tunneling_symbol_add_global
    (ge1 ge2 : Genv.t tunneling_fundef Unit) (id : ident)
    (hm : ∀ id', PTree.get id' ge2.genv_symb = PTree.get id' ge1.genv_symb)
    (hn : ge2.genv_next = ge1.genv_next) :
    ∀ id', PTree.get id' (PTree.set id ge2.genv_next ge2.genv_symb) =
      PTree.get id' (PTree.set id ge1.genv_next ge1.genv_symb) := by
  intro id'
  have h2 := @PTree.getSet_equation _ id' id ge2.genv_next ge2.genv_symb
  have h1 := @PTree.getSet_equation _ id' id ge1.genv_next ge1.genv_symb
  by_cases h : id' = id
  · rw [h2, h1]
    simp only [dif_pos h]
    exact congrArg some hn
  · rw [h2, h1]
    simp only [dif_neg h]
    exact hm id'

private theorem tunneling_match_genvs_add_global
    (R : globdef tunneling_fundef Unit → globdef tunneling_fundef Unit → Prop)
    (ge1 ge2 : Genv.t tunneling_fundef Unit) (id : ident)
    (g1 g2 : globdef tunneling_fundef Unit)
    (hm : Genv.match_genvs R ge1 ge2) (hg : R g1 g2) :
    Genv.match_genvs R (Genv.add_global ge1 (id, g1))
      (Genv.add_global ge2 (id, g2)) := by
  constructor
  · exact congrArg PArith.BinPos.Pos.succ hm.mge_next
  · exact tunneling_symbol_add_global ge1 ge2 id hm.mge_symb hm.mge_next
  · intro b
    change option_rel R
      (PTree.get b (PTree.set ge1.genv_next g1 ge1.genv_defs))
      (PTree.get b (PTree.set ge2.genv_next g2 ge2.genv_defs))
    have h1 := @PTree.getSet_equation (globdef tunneling_fundef Unit) b
      ge1.genv_next g1 ge1.genv_defs
    have h2 := @PTree.getSet_equation (globdef tunneling_fundef Unit) b
      ge2.genv_next g2 ge2.genv_defs
    by_cases h : b = ge1.genv_next
    · have h' : b = ge2.genv_next := h.trans hm.mge_next.symm
      rw [h1, h2]
      simp only [dif_pos h, dif_pos h']
      exact option_rel.some g1 g2 hg
    · have h' : b ≠ ge2.genv_next := by
        intro hb
        apply h
        exact hb.trans hm.mge_next
      rw [h1, h2]
      simp only [dif_neg h, dif_neg h']
      exact hm.mge_defs b

private theorem tunneling_match_genvs_add_globals
    (R : globdef tunneling_fundef Unit → globdef tunneling_fundef Unit → Prop)
    (xs ys : List (ident × globdef tunneling_fundef Unit))
    (hxy : list_forall2 (fun a b => a.1 = b.1 ∧ R a.2 b.2) xs ys)
    (ge1 ge2 : Genv.t tunneling_fundef Unit) (hm : Genv.match_genvs R ge1 ge2) :
    Genv.match_genvs R (Genv.add_globals ge1 xs) (Genv.add_globals ge2 ys) := by
  induction hxy generalizing ge1 ge2 with
  | nil => simpa [Genv.add_globals] using hm
  | @cons a xs b ys hab htail ih =>
      rcases a with ⟨aid, ag⟩
      rcases b with ⟨bid, bg⟩
      change aid = bid ∧ R ag bg at hab
      rcases hab with ⟨rfl, hab⟩
      simp only [Genv.add_globals, List.foldl_cons]
      apply ih
      simpa using (tunneling_match_genvs_add_global R ge1 ge2 aid ag bg hm hab)

private theorem tunneling_globalenvs_match
    (prog tprog : CompCert4Lean.Backend.LTL.program)
    (hm : match_prog prog tprog) :
    Genv.match_genvs
      (@match_globdef (CompCert4Lean.Backend.LTL.program)
        tunneling_fundef Unit tunneling_fundef Unit
        (@Linker_prog tunneling_fundef Unit
          (Linker_fundef CompCert4Lean.Backend.LTL.function) Linker_unit)
        (fun (_ : CompCert4Lean.Backend.LTL.program) f tf =>
          tf = tunnel_fundef f)
        (fun x y : Unit => x = y) prog)
      (Genv.globalenv prog) (Genv.globalenv tprog) := by
  letI : Linker tunneling_fundef :=
    Linker_fundef CompCert4Lean.Backend.LTL.function
  letI : Linker (CompCert4Lean.Backend.LTL.program) :=
    Linker_prog tunneling_fundef Unit
  unfold match_prog match_program match_program_gen at hm
  let R : globdef tunneling_fundef Unit → globdef tunneling_fundef Unit → Prop :=
    match_globdef
      (fun (_ : CompCert4Lean.Backend.LTL.program) f tf =>
        tf = tunnel_fundef f)
      (fun x y : Unit => x = y) prog
  have hempty : Genv.match_genvs R
      (Genv.empty_genv tunneling_fundef Unit prog.prog_public)
      (Genv.empty_genv tunneling_fundef Unit tprog.prog_public) := by
    constructor
    · rfl
    · intro id'
      rfl
    · intro b
      exact option_rel.none R
  have hlist_of : ∀ (xs ys : List (ident × globdef tunneling_fundef Unit)),
      list_forall2 (match_ident_globdef
        (fun (_ : CompCert4Lean.Backend.LTL.program) f tf =>
          tf = tunnel_fundef f)
        (fun x y : Unit => x = y) prog) xs ys →
      list_forall2 (fun a b => a.1 = b.1 ∧ R a.2 b.2) xs ys := by
    intro xs ys h
    induction h with
    | nil => exact list_forall2.nil _
    | @cons a xs b ys hab htail ih =>
        apply list_forall2.cons
        · constructor
          · exact hab.1
          · simpa [R, tunneling_fundef] using hab.2
        · exact ih
  have hlist := hlist_of prog.prog_defs tprog.prog_defs hm.1
  exact tunneling_match_genvs_add_globals R prog.prog_defs tprog.prog_defs
    hlist _ _ hempty

theorem functions_translated : functions_translatedStatement := by
  intro prog tprog hm v f hfind
  have hg := tunneling_globalenvs_match prog tprog hm
  unfold Genv.find_funct at hfind ⊢
  cases v with
  | Vundef => simp at hfind
  | Vint n => simp at hfind
  | Vlong n => simp at hfind
  | Vfloat n => simp at hfind
  | Vsingle n => simp at hfind
  | Vptr b ofs =>
      cases hzero : CompCert4Lean.Lib.Integers.Ptrofs.eq ofs
          CompCert4Lean.Lib.Integers.Ptrofs.zero with
      | false => simp [hzero] at hfind
      | true =>
          simp [hzero] at hfind ⊢
          unfold Genv.find_funct_ptr Genv.find_def at hfind ⊢
          cases h1 : PTree.get b (Genv.globalenv prog).genv_defs with
          | none => simp [h1] at hfind
          | some gd1 =>
              cases gd1 with
              | Gfun f1 =>
                  have hf : f1 = f := by simpa [h1] using hfind
                  subst f1
                  cases h2 : PTree.get b (Genv.globalenv tprog).genv_defs with
                  | none =>
                      have hd := hg.mge_defs b
                      simp [h1, h2] at hd
                      cases hd
                  | some gd2 =>
                      cases gd2 with
                      | Gfun f2 =>
                          have hd := hg.mge_defs b
                          simp [h1, h2] at hd
                          cases hd with
                          | some x y hrel =>
                              cases hrel with
                              | match_globdef_fun ctx' f1 f2 horder htrans =>
                                  simpa using htrans
                      | Gvar v2 =>
                          have hd := hg.mge_defs b
                          simp [h1, h2] at hd
                          cases hd with
                          | some x y hrel => cases hrel
              | Gvar v1 => simp [h1] at hfind

end CompCert4Lean.Backend.Tunnelingproof

namespace CompCert4Lean.Backend.Tunnelingproof

open CompCert4Lean.Backend.Tunneling
open CompCert4Lean.Backend.LTL
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Linking
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps

theorem function_ptr_translated : function_ptr_translatedStatement := by
  intro prog tprog hm b f hfind
  have hg := tunneling_globalenvs_match prog tprog hm
  unfold Genv.find_funct_ptr Genv.find_def at hfind ⊢
  cases h1 : PTree.get b (Genv.globalenv prog).genv_defs with
  | none => simp [h1] at hfind
  | some gd1 =>
      cases gd1 with
      | Gfun f1 =>
          have hf : f1 = f := by simpa [h1] using hfind
          subst f1
          cases h2 : PTree.get b (Genv.globalenv tprog).genv_defs with
          | none =>
              have hd := hg.mge_defs b
              simp [h1, h2] at hd
              cases hd
          | some gd2 =>
              cases gd2 with
              | Gfun f2 =>
                  have hd := hg.mge_defs b
                  simp [h1, h2] at hd
                  cases hd with
                  | some x y hrel =>
                      cases hrel with
                      | match_globdef_fun ctx' f1 f2 horder htrans =>
                          simpa using htrans
              | Gvar v2 =>
                  have hd := hg.mge_defs b
                  simp [h1, h2] at hd
                  cases hd with
                  | some x y hrel => cases hrel
      | Gvar v1 => simp [h1] at hfind

theorem symbols_preserved : symbols_preservedStatement := by
  intro prog tprog hm id
  have hg := tunneling_globalenvs_match prog tprog hm
  simpa [Genv.find_symbol] using hg.mge_symb id

private theorem tunneling_add_globals_public {F V : Type}
    (ge : Genv.t F V) (gl : List (ident × globdef F V)) :
    (Genv.add_globals ge gl).genv_public = ge.genv_public := by
  induction gl generalizing ge with
  | nil => rfl
  | cons x xs ih =>
      simp only [Genv.add_globals, List.foldl]
      exact ih (Genv.add_global ge x)

theorem senv_preserved : senv_preservedStatement := by
  intro prog tprog hm
  unfold Senv.equiv
  constructor
  · intro id
    exact symbols_preserved prog tprog hm id
  constructor
  · intro id
    change Genv.public_symbol (Genv.globalenv tprog) id =
      Genv.public_symbol (Genv.globalenv prog) id
    have ht : (Genv.globalenv tprog).genv_public = tprog.prog_public := by
      unfold Genv.globalenv
      exact tunneling_add_globals_public _ _
    have hp : (Genv.globalenv prog).genv_public = prog.prog_public := by
      unfold Genv.globalenv
      exact tunneling_add_globals_public _ _
    unfold Genv.public_symbol
    rw [symbols_preserved prog tprog hm id]
    unfold match_prog match_program match_program_gen at hm
    rw [ht, hp, hm.2.2]
  · intro b
    change Genv.block_is_volatile (Genv.globalenv tprog) b =
      Genv.block_is_volatile (Genv.globalenv prog) b
    have hg := tunneling_globalenvs_match prog tprog hm
    unfold Genv.block_is_volatile Genv.find_var_info Genv.find_def
    cases h1 : PTree.get b (Genv.globalenv prog).genv_defs with
    | none =>
        cases h2 : PTree.get b (Genv.globalenv tprog).genv_defs with
        | none => rfl
        | some gd2 =>
            have hd := hg.mge_defs b
            simp [h1, h2] at hd
            cases hd
    | some gd1 =>
        cases h2 : PTree.get b (Genv.globalenv tprog).genv_defs with
        | none =>
            have hd := hg.mge_defs b
            simp [h1, h2] at hd
            cases hd
        | some gd2 =>
            have hd := hg.mge_defs b
            simp [h1, h2] at hd
            cases hd with
            | some x y hrel =>
                cases hrel with
                | match_globdef_fun ctx' f1 f2 horder htrans => rfl
                | match_globdef_var v1 v2 hvar =>
                    cases hvar
                    rfl

theorem sig_preserved : sig_preservedStatement := by
  intro f
  cases f <;> rfl

end CompCert4Lean.Backend.Tunnelingproof

namespace CompCert4Lean.Backend.Tunnelingproof

open CompCert4Lean.Backend.Tunneling
open CompCert4Lean.Backend.LTL
open CompCert4Lean.Backend.Locations
open CompCert4Lean.Common.Values
open CompCert4Lean.Common.AST

private theorem tunneling_load_result_lessdef
    (chunk : CompCert4Lean.Common.AST.memory_chunk)
    (v1 v2 : val) : Val.lessdef v1 v2 →
      Val.lessdef (Val.load_result chunk v1) (Val.load_result chunk v2) := by
  intro h
  cases h with
  | lessdef_refl v => exact Val.lessdef_refl _
  | lessdef_undef =>
      cases chunk <;> cases v2 <;>
        exact Val.lessdef_undef _

theorem reglist_lessdef : reglist_lessdefStatement := by
  intro rl ls1 ls2 hls
  induction rl with
  | nil => exact Val.lessdef_list_nil
  | cons r rl ih =>
      exact Val.lessdef_list_cons _ _ _ _ (hls (R r)) ih

theorem locmap_set_lessdef : locmap_set_lessdefStatement := by
  intro ls1 ls2 v1 v2 l hls hv l'
  unfold Locmap.set
  cases heq : Loc.eq l l' with
  | left hll =>
      subst l'
      cases l with
      | R r => simpa [Locmap.set, heq] using hv
      | S sl ofs ty =>
          exact tunneling_load_result_lessdef (chunk_of_type ty) v1 v2 hv
  | right hdiff =>
      cases hdif : Loc.diff_dec l l' with
      | left hdiff' =>
          have hbase := hls l'
          simpa [Locmap.set, heq, hdiff, hdif] using hbase
      | right hndiff =>
          exact Val.lessdef_refl _

theorem locmap_set_undef_lessdef : locmap_set_undef_lessdefStatement := by
  intro ls1 ls2 l hls l'
  unfold Locmap.set
  cases heq : Loc.eq l l' with
  | left hll =>
      subst l'
      cases l with
      | R r => exact Val.lessdef_undef _
      | S sl ofs ty =>
          cases ty <;> exact Val.lessdef_undef _
  | right hneq =>
      cases hdif : Loc.diff_dec l l' with
      | left hdiff =>
          have hbase := hls l'
          simpa [Locmap.set, heq, hneq, hdif] using hbase
      | right hndiff =>
          exact Val.lessdef_undef _

theorem locmap_undef_regs_lessdef : locmap_undef_regs_lessdefStatement := by
  intro rl
  induction rl with
  | nil =>
      intro ls1 ls2 hls
      exact hls
  | cons r rl ih =>
      intro ls1 ls2 hls
      apply locmap_set_lessdef
      · exact ih ls1 ls2 hls
      · exact Val.lessdef_refl _

end CompCert4Lean.Backend.Tunnelingproof

namespace CompCert4Lean.Backend.Tunnelingproof

open CompCert4Lean.Backend.Tunneling
open CompCert4Lean.Backend.LTL
open CompCert4Lean.Backend.Locations
open CompCert4Lean.Common.Values
open CompCert4Lean.Common.AST

private theorem tunneling_longofwords_lessdef
    (v1 v2 v1' v2' : val) :
    Val.lessdef v1 v1' → Val.lessdef v2 v2' →
      Val.lessdef (Val.longofwords v1 v2) (Val.longofwords v1' v2') := by
  intro h1 h2
  cases h1 with
  | lessdef_undef => exact Val.lessdef_undef _
  | lessdef_refl x =>
      cases h2 with
      | lessdef_undef =>
          cases v1 <;> exact Val.lessdef_undef _
      | lessdef_refl y => exact Val.lessdef_refl _

private theorem tunneling_loword_lessdef (v v' : val) :
    Val.lessdef v v' → Val.lessdef (Val.loword v) (Val.loword v') := by
  intro h
  cases h with
  | lessdef_undef => exact Val.lessdef_undef _
  | lessdef_refl x => exact Val.lessdef_refl _

private theorem tunneling_hiword_lessdef (v v' : val) :
    Val.lessdef v v' → Val.lessdef (Val.hiword v) (Val.hiword v') := by
  intro h
  cases h with
  | lessdef_undef => exact Val.lessdef_undef _
  | lessdef_refl x => exact Val.lessdef_refl _

theorem locmap_undef_regs_lessdef_1 : locmap_undef_regs_lessdef_1Statement := by
  intro rl
  induction rl with
  | nil =>
      intro ls1 ls2 hls
      exact hls
  | cons r rl ih =>
      intro ls1 ls2 hls
      apply locmap_set_undef_lessdef
      exact ih ls1 ls2 hls

theorem locmap_getpair_lessdef : locmap_getpair_lessdefStatement := by
  intro p ls1 ls2 hls
  cases p with
  | One l => exact hls l
  | Twolong lhi llo =>
      unfold Locmap.getpair
      apply tunneling_longofwords_lessdef
      · exact hls lhi
      · exact hls llo

theorem locmap_getpairs_lessdef : locmap_getpairs_lessdefStatement := by
  intro pl
  induction pl with
  | nil =>
      intro ls1 ls2 hls
      exact Val.lessdef_list_nil
  | cons p pl ih =>
      intro ls1 ls2 hls
      apply Val.lessdef_list_cons
      · exact locmap_getpair_lessdef p ls1 ls2 hls
      · exact ih ls1 ls2 hls

theorem locmap_setpair_lessdef : locmap_setpair_lessdefStatement := by
  intro p ls1 ls2 v1 v2 hls hv
  cases p with
  | One r =>
      exact locmap_set_lessdef ls1 ls2 v1 v2 (R r) hls hv
  | Twolong rhi rlo =>
      unfold Locmap.setpair
      apply locmap_set_lessdef
      · apply locmap_set_lessdef
        · exact hls
        · exact tunneling_hiword_lessdef v1 v2 hv
      · exact tunneling_loword_lessdef v1 v2 hv

end CompCert4Lean.Backend.Tunnelingproof

namespace CompCert4Lean.Backend.Tunnelingproof

open CompCert4Lean.Backend.Tunneling
open CompCert4Lean.Backend.LTL
open CompCert4Lean.Backend.Locations
open CompCert4Lean.Common.Values
open CompCert4Lean.Common.AST

theorem locmap_setres_lessdef : locmap_setres_lessdefStatement := by
  intro res
  induction res with
  | BR r =>
      intro ls1 ls2 v1 v2 hls hv
      simpa [Locmap.setres] using
        (locmap_set_lessdef ls1 ls2 v1 v2 (R r) hls hv)
  | BR_none =>
      intro ls1 ls2 v1 v2 hls hv
      simpa [Locmap.setres] using hls
  | BR_splitlong hi lo ih_hi ih_lo =>
      intro ls1 ls2 v1 v2 hls hv
      apply ih_lo
      · exact ih_hi ls1 ls2 (Val.hiword v1) (Val.hiword v2) hls
          (tunneling_hiword_lessdef v1 v2 hv)
      · exact tunneling_loword_lessdef v1 v2 hv

theorem locmap_undef_caller_save_regs_lessdef :
    locmap_undef_caller_save_regs_lessdefStatement := by
  intro cfg ls1 ls2 hls l
  cases l with
  | R r =>
      simp only [CompCert4Lean.Backend.LTL.undef_caller_save_regs]
      split
      · exact hls (R r)
      · exact Val.lessdef_undef _
  | S sl ofs ty =>
      cases sl with
      | Local => exact hls (S .Local ofs ty)
      | Incoming => exact hls (S .Incoming ofs ty)
      | Outgoing => exact Val.lessdef_undef _

theorem call_regs_lessdef : call_regs_lessdefStatement := by
  intro ls1 ls2 hls l
  cases l with
  | R r =>
      simpa [CompCert4Lean.Backend.LTL.call_regs] using hls (R r)
  | S sl ofs ty =>
      cases sl with
      | Local => exact Val.lessdef_undef _
      | Incoming =>
          simpa [CompCert4Lean.Backend.LTL.call_regs] using
            hls (S .Outgoing ofs ty)
      | Outgoing => exact Val.lessdef_undef _

end CompCert4Lean.Backend.Tunnelingproof

namespace CompCert4Lean.Backend.Tunnelingproof

open CompCert4Lean.Backend.Tunneling
open CompCert4Lean.Backend.LTL
open CompCert4Lean.Backend.Locations
open CompCert4Lean.Common.Values
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Globalenvs

theorem find_function_translated : find_function_translatedStatement := by
  intro prog tprog hm ros ls tls fd hls hfind
  cases ros with
  | inl r =>
      unfold CompCert4Lean.Backend.LTL.find_function at hfind ⊢
      simp only [Sum.rec] at hfind ⊢
      have hinv := Genv.find_funct_inv (F := fundef) (V := Unit)
        (Genv.globalenv prog) (ls (R r)) fd hfind
      rcases hinv with ⟨b, hptr⟩
      have hld := hls (R r)
      rw [hptr] at hld
      have hEq : tls (R r) = ls (R r) := by
        rw [hptr]
        generalize heq : tls (R r) = v at hld
        cases hld with
        | lessdef_refl v' => rfl
      rw [hEq]
      have htranslated := functions_translated prog tprog hm
        (ls (R r)) fd hfind
      exact htranslated
  | inr symb =>
      unfold CompCert4Lean.Backend.LTL.find_function at hfind ⊢
      simp only [Sum.rec] at hfind ⊢
      cases hs : Genv.find_symbol (Genv.globalenv prog) symb with
      | none => simp [hs] at hfind
      | some b =>
          have hs' := symbols_preserved prog tprog hm symb
          rw [hs', hs]
          exact function_ptr_translated prog tprog hm b fd
            (by simpa [hs] using hfind)

end CompCert4Lean.Backend.Tunnelingproof

namespace CompCert4Lean.Backend.Tunnelingproof

open CompCert4Lean.Backend.Tunneling
open CompCert4Lean.Backend.LTL
open CompCert4Lean.Backend.Locations
open CompCert4Lean.Common.Values

theorem return_regs_lessdef : return_regs_lessdefStatement := by
  intro cfg caller1 callee1 caller2 callee2 hcaller hcallee l
  cases l with
  | R r =>
      simp only [CompCert4Lean.Backend.LTL.return_regs]
      split
      · exact hcaller (R r)
      · exact hcallee (R r)
  | S sl ofs ty =>
      cases sl with
      | Local => exact hcaller (S .Local ofs ty)
      | Incoming => exact hcaller (S .Incoming ofs ty)
      | Outgoing => exact Val.lessdef_undef _

theorem match_parent_locset : match_parent_locsetStatement := by
  intro s ts h
  induction h with
  | nil =>
      intro l
      exact Val.lessdef.lessdef_refl _
  | cons a1 b1 hab hrest ih =>
      cases hab
      assumption

end CompCert4Lean.Backend.Tunnelingproof

namespace CompCert4Lean.Backend.Tunnelingproof

open CompCert4Lean.Backend.Tunneling
open CompCert4Lean.Backend.LTL
open CompCert4Lean.Backend.Locations
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Common.Linking
open CompCert4Lean.Common.Memory
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.Values
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps
open Lean Elab Tactic Meta

private def tunnelingPrivateName (suffix : String) : Name :=
  let p := Name.str (Name.str (Name.str (Name.str Name.anonymous "_private") "CompCert4Lean") "Lib") "Integers"
  let base := Name.num p 0
  suffix.splitOn "." |>.foldl Name.str base

private theorem tunneling_wordcore_add_val {bits : Nat}
    (x y : CompCert4Lean.Lib.Integers.WordCore.Word bits) :
    (CompCert4Lean.Lib.Integers.WordCore.add x y).val =
      (x.val + y.val) % (2 ^ bits) := by
  run_tac
    let lctx ← getLCtx
    let xF := (lctx.findFromUserName? `x).get!
    let yF := (lctx.findFromUserName? `y).get!
    let e ← mkAppM
      (tunnelingPrivateName "CompCert4Lean.Lib.Integers.WordCore.add_val")
      #[mkFVar xF.fvarId, mkFVar yF.fvarId]
    closeMainGoal Name.anonymous e

private theorem tunneling_wordcore_zero_val (bits : Nat) :
    (CompCert4Lean.Lib.Integers.WordCore.zero bits).val = 0 := by
  unfold CompCert4Lean.Lib.Integers.WordCore.zero
  run_tac
    let lctx ← getLCtx
    let bF := (lctx.findFromUserName? `bits).get!
    let e ← mkAppM
      (tunnelingPrivateName "CompCert4Lean.Lib.Integers.WordCore.val_repr_residue")
      #[mkFVar bF.fvarId,
        mkConst ``CompCert4Lean.Foundation.Numbers.Rocq.Coq.Numbers.BinNums.Z.Z0]
    closeMainGoal Name.anonymous e

private theorem tunneling_wordcore_val_lt {bits : Nat}
    (x : CompCert4Lean.Lib.Integers.WordCore.Word bits) :
    x.val < 2 ^ bits := by
  run_tac
    let lctx ← getLCtx
    let xF := (lctx.findFromUserName? `x).get!
    let e ← mkAppM
      (tunnelingPrivateName "CompCert4Lean.Lib.Integers.WordCore.val_lt")
      #[mkFVar xF.fvarId]
    closeMainGoal Name.anonymous e

private theorem tunneling_ptrofs_add_zero
    (ofs : CompCert4Lean.Lib.Integers.Ptrofs.int) :
    CompCert4Lean.Lib.Integers.Ptrofs.add ofs
      (CompCert4Lean.Lib.Integers.Ptrofs.repr (.Z0 : Z)) = ofs := by
  change CompCert4Lean.Lib.Integers.WordCore.add ofs
    (CompCert4Lean.Lib.Integers.WordCore.zero
      CompCert4Lean.Lib.Integers.Ptrofs.wordsize) = ofs
  apply CompCert4Lean.Lib.Integers.WordCore.ext_of_val_eq
  rw [tunneling_wordcore_add_val, tunneling_wordcore_zero_val, Nat.add_zero]
  exact Nat.mod_eq_of_lt (tunneling_wordcore_val_lt ofs)

private theorem tunneling_val_inject_refl (v : val) :
    Val.inject inject_id v v := by
  cases v with
  | Vint i => exact Val.inject.inject_int _
  | Vlong i => exact Val.inject.inject_long _
  | Vfloat f => exact Val.inject.inject_float _
  | Vsingle f => exact Val.inject.inject_single _
  | Vptr b ofs =>
      apply Val.inject.inject_ptr
      · rfl
      · exact (tunneling_ptrofs_add_zero ofs).symm
  | Vundef => exact Val.inject.val_inject_undef _

private theorem tunneling_memval_inject_refl (mv : memval) :
    memval_inject inject_id mv mv := by
  cases mv with
  | Byte n => exact memval_inject.byte _ _
  | Fragment v q n =>
      exact memval_inject.fragment _ _ _ _ _ (tunneling_val_inject_refl v)
  | Undef => exact memval_inject.undef _ _

private theorem tunneling_mem_extends_refl (m : mem) : Mem.extends m m := by
  refine ⟨rfl, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro b1 b2 delta ofs k p hmap hp
      have hpair : (b1, (.Z0 : Z)) = (b2, delta) := by
        simpa [CompCert4Lean.Common.Values.inject_id] using Option.some.inj hmap
      cases hpair
      change Mem.perm m b1 (ZArith.BinInt.Z.add ofs (.Z0 : Z)) k p
      have hzadd : ZArith.BinInt.Z.add ofs (.Z0 : Z) = ofs := by
        apply intOfZ_injective
        change intOfZ (zOfInt (intOfZ ofs + 0)) = intOfZ ofs
        rw [intOfZ_zOfInt]
        simp
      rw [hzadd]
      exact hp
    · intro b1 b2 delta chunk ofs p hmap hp
      have hpair : (b1, (.Z0 : Z)) = (b2, delta) := by
        simpa [CompCert4Lean.Common.Values.inject_id] using Option.some.inj hmap
      cases hpair
      refine ⟨.Z0, ?_⟩
      apply intOfZ_injective
      change 0 = intOfZ (ZArith.BinInt.Z.mul
        (CompCert4Lean.Common.Memdata.align_chunk chunk) (.Z0 : Z))
      change 0 = intOfZ (zOfInt (intOfZ
        (CompCert4Lean.Common.Memdata.align_chunk chunk) * 0))
      rw [intOfZ_zOfInt]
      simp
    · intro b1 ofs b2 delta hmap hp
      have hpair : (b1, (.Z0 : Z)) = (b2, delta) := by
        simpa [CompCert4Lean.Common.Values.inject_id] using Option.some.inj hmap
      cases hpair
      change memval_inject inject_id
        (ZMap.get ofs (PMap.get b1 m.mem_contents))
        (ZMap.get (ZArith.BinInt.Z.add ofs (.Z0 : Z))
          (PMap.get b1 m.mem_contents))
      have hzadd : ZArith.BinInt.Z.add ofs (.Z0 : Z) = ofs := by
        apply intOfZ_injective
        change intOfZ (zOfInt (intOfZ ofs + 0)) = intOfZ ofs
        rw [intOfZ_zOfInt]
        simp
      rw [hzadd]
      exact tunneling_memval_inject_refl _
  · intro b ofs k p hp
    exact Or.inl hp

private theorem tunneling_initial_store_init_data
    {prog tprog : program}
    (hsymb : ∀ id,
      Genv.find_symbol (Genv.globalenv tprog) id =
        Genv.find_symbol (Genv.globalenv prog) id)
    (m : mem) (b : positive) (p : Z) (i : init_data) :
    Genv.store_init_data (Genv.globalenv prog) m b p i =
      Genv.store_init_data (Genv.globalenv tprog) m b p i := by
  cases i with
  | Init_addrof symb ofs =>
      simp [Genv.store_init_data, hsymb symb]
  | _ => rfl

private theorem tunneling_initial_store_init_data_list
    {prog tprog : program}
    (hsymb : ∀ id,
      Genv.find_symbol (Genv.globalenv tprog) id =
        Genv.find_symbol (Genv.globalenv prog) id) :
    ∀ (m : mem) (b : positive) (p : Z) (il : List init_data),
      Genv.store_init_data_list (Genv.globalenv prog) m b p il =
        Genv.store_init_data_list (Genv.globalenv tprog) m b p il := by
  intro m b p il
  induction il generalizing m b p with
  | nil => rfl
  | cons i rest ih =>
      simp only [Genv.store_init_data_list]
      rw [tunneling_initial_store_init_data hsymb]
      cases h : Genv.store_init_data (Genv.globalenv tprog) m b p i with
      | none => simp [h]
      | some m' =>
          simp only [h]
          exact ih m' b (ZArith.BinInt.Z.add p (init_data_size i))

private theorem tunneling_initial_alloc_global
    [Linker program]
    {prog tprog : program}
    (hsymb : ∀ id,
      Genv.find_symbol (Genv.globalenv tprog) id =
        Genv.find_symbol (Genv.globalenv prog) id)
    {id : ident} {gd tg : globdef fundef Unit}
    (hgd : match_globdef
      (fun _ f tf => tf = tunnel_fundef f)
      (fun x y : Unit => x = y) prog gd tg)
    (m : mem) :
    Genv.alloc_global (Genv.globalenv prog) m (id, gd) =
      Genv.alloc_global (Genv.globalenv tprog) m (id, tg) := by
  cases hgd with
  | match_globdef_fun ctx' f1 f2 horder htrans => rfl
  | match_globdef_var v1 v2 hvar =>
      cases hvar with
      | match_globvar_intro info1 info2 init ro vol hinfo =>
          cases hinfo
          simp only [Genv.alloc_global]
          simp [tunneling_initial_store_init_data_list hsymb]

private theorem tunneling_initial_alloc_globals
    [Linker program]
    {prog tprog : program}
    (hsymb : ∀ id,
      Genv.find_symbol (Genv.globalenv tprog) id =
        Genv.find_symbol (Genv.globalenv prog) id)
    (gl tgl : List (ident × globdef fundef Unit))
    (hlist : list_forall2
      (match_ident_globdef
        (fun _ f tf => tf = tunnel_fundef f)
        (fun x y : Unit => x = y) prog) gl tgl) :
    ∀ (m m' : mem),
      Genv.alloc_globals (Genv.globalenv prog) m gl = some m' →
        Genv.alloc_globals (Genv.globalenv tprog) m tgl = some m' := by
  induction hlist with
  | nil =>
      intro m m' h
      simpa [Genv.alloc_globals] using h
  | cons hd thd hhd htl ih =>
      intro m m' h
      rcases hhd with ⟨hid, hgd⟩
      rcases hd with ⟨id, gd⟩
      rcases thd with ⟨tid, tgd⟩
      have halloc :
          Genv.alloc_global (Genv.globalenv prog) m (id, gd) =
            Genv.alloc_global (Genv.globalenv tprog) m (tid, tgd) := by
        change id = tid at hid
        subst tid
        exact tunneling_initial_alloc_global hsymb hgd m
      simp only [Genv.alloc_globals] at h ⊢
      rw [halloc] at h
      cases ha : Genv.alloc_global (Genv.globalenv tprog) m (tid, tgd) with
      | none => simp [ha] at h
      | some m1 =>
          simp only [ha] at h ⊢
          exact ih m1 m' h

theorem transf_initial_states : transf_initial_statesStatement := by
  letI : Linker fundef := Linker_fundef function
  letI : Linker Unit := Linker_unit
  letI : Linker program := Linker_prog fundef Unit
  intro prog tprog hmatch st1 hinit
  cases hinit with
  | intro b f m0 hmem hsymb hfun hsig =>
      refine ⟨Callstate [] (tunnel_fundef f)
        (Locmap.init Vundef) m0, ?_, ?_⟩
      · apply initial_state.intro b (tunnel_fundef f) m0
        · unfold Genv.init_mem at hmem ⊢
          exact tunneling_initial_alloc_globals
            (fun id => symbols_preserved prog tprog hmatch id)
            prog.prog_defs tprog.prog_defs hmatch.1 Mem.empty m0 hmem
        · change Genv.find_symbol (Genv.globalenv tprog) tprog.prog_main = some b
          rw [hmatch.2.1]
          rw [symbols_preserved prog tprog hmatch prog.prog_main]
          exact hsymb
        · exact function_ptr_translated prog tprog hmatch b f hfun
        · rw [sig_preserved f]
          exact hsig
      · exact match_states.call [] f (Locmap.init Vundef) m0 []
          (Locmap.init Vundef) m0 (list_forall2.nil _) (by
            intro l
            exact Val.lessdef.lessdef_refl _)
          (tunneling_mem_extends_refl m0)

end CompCert4Lean.Backend.Tunnelingproof

namespace CompCert4Lean.Backend.Tunnelingproof

open CompCert4Lean.Backend.Tunneling
open CompCert4Lean.Backend.LTL
open CompCert4Lean.Backend.Locations
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values

theorem transf_final_states : transf_final_statesStatement := by
  intro st1 st2 r hmatch hfinal
  cases hfinal with
  | intro rs m _ hresult =>
      cases hmatch with
      | «return» s ls m ts tls tm hframes hls hmem =>
          cases hframes
          have hld := locmap_getpair_lessdef
            (map_rpair R
              (CompCert4Lean.X86.Conventions1.loc_result signature_main)) rs tls hls
          rw [hresult] at hld
          have htarget : Locmap.getpair
              (map_rpair R
                (CompCert4Lean.X86.Conventions1.loc_result signature_main)) tls =
              Vint r := by
            generalize hv : Locmap.getpair
              (map_rpair R
                (CompCert4Lean.X86.Conventions1.loc_result signature_main)) tls = v at hld
            cases hld with
            | lessdef_refl v => rfl
          exact final_state.intro tls tm r htarget

end CompCert4Lean.Backend.Tunnelingproof
namespace CompCert4Lean.Backend.Tunnelingproof

open CompCert4Lean.Backend.Tunneling
open CompCert4Lean.Backend.LTL
open CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Logic.Rocq.Coq.Init.Specif
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.UnionFind
open CompCert4Lean.Lib.Maps

private def record_cond_correct_aux
    (fn : function) (c : code) (u : U.t) (changed : Bool)
    (f : node → Nat) (pc : node) (b : bblock)
    (BMC : branch_map_correct_2 fn c u f)
    (GET1 : PTree.get pc fn.fn_code = some b)
    (GET2 : PTree.get pc c ≠ none) :
    let result := record_cond ((c, u), changed) pc b
    sig (fun f' : node → Nat =>
      branch_map_correct_2 fn result.1.1 result.1.2 f') := by
  cases b with
  | nil => exact ⟨f, by simpa [record_cond] using BMC⟩
  | cons instr tail =>
      cases instr with
      | Lcond cond args s1 s2 =>
          delta record_cond
          cases hpeq : peq (U.repr u s1) (U.repr u s2) with
          | right hneq => exact ⟨f, by simp [hpeq, BMC]⟩
          | left heq =>
              simp [hpeq]
              refine ⟨measure_cond u pc s1 s2 f, ?_⟩
              have PC : U.repr u pc = pc := by
                have h := BMC pc
                rw [GET1] at h
                exact h.elim id (fun h => False.elim (GET2 h.1))
              have hmeasure : ∀ (x y : node),
                  U.repr u x = U.repr u y → f x < f y →
                  measure_cond u pc s1 s2 f x < measure_cond u pc s1 s2 f y := by
                intro x y hxy hlt
                unfold measure_cond
                cases htest : peqNode (U.repr u s1) pc with
                | left _ => simpa [htest] using hlt
                | right _ =>
                    cases hx : peqNode (U.repr u x) pc with
                    | left heqx =>
                        cases hy : peqNode (U.repr u y) pc with
                        | left heqy =>
                            simp [htest, hx, hy]
                            omega
                        | right hney =>
                            exact False.elim (hney (hxy.symm.trans heqx))
                    | right hnex =>
                        cases hy : peqNode (U.repr u y) pc with
                        | left heqy =>
                            exact False.elim (hnex (hxy.trans heqy))
                        | right _ => simpa [htest, hx, hy] using hlt
              intro p
              by_cases hpc : p = pc
              · subst p
                simp only [GET1]
                have hpc1 : U.repr (U.union u pc s1) pc = U.repr u s1 :=
                  tunnel_u_repr_union_2 u pc s1 pc rfl
                have hpc2 : U.repr (U.union u pc s1) s1 = U.repr u s1 :=
                  tunnel_u_repr_union_3 u pc s1
                have hpc3 : U.repr (U.union u pc s1) s2 = U.repr u s2 := by
                  by_cases hs : U.repr u s2 = U.repr u pc
                  · calc
                      U.repr (U.union u pc s1) s2 = U.repr u s1 :=
                        tunnel_u_repr_union_2 u pc s1 s2 hs
                      _ = U.repr u s2 := heq
                  · exact tunnel_u_repr_union_1 u pc s1 s2 hs
                rw [hpc1, hpc2, hpc3]
                cases htest : peqNode (U.repr u s1) pc with
                | left hsame => exact Or.inl hsame
                | right hdiff =>
                    right
                    have hs2pc : U.repr u s2 ≠ pc := by
                      intro hs
                      apply hdiff
                      exact heq.trans hs
                    refine ⟨PTree.grs_proof (A := bblock) pc c, rfl, heq, ?_, ?_⟩
                    · unfold measure_cond
                      cases hpc' : peqNode (U.repr u pc) pc with
                      | left _ =>
                          simp [htest, hpc']
                          calc
                            f s1 ≤ Nat.max (f s1) (f s2) := Nat.le_max_left _ _
                            _ < f pc + Nat.max (f s1) (f s2) + 1 := by omega
                      | right hnepc => exact False.elim (hnepc PC)
                    · unfold measure_cond
                      cases hpc' : peqNode (U.repr u pc) pc with
                      | left _ =>
                          cases hs2' : peqNode (U.repr u s2) pc with
                          | left heq2 => exact False.elim (hs2pc heq2)
                          | right _ =>
                              simp [htest, hpc', hs2']
                              calc
                                f s2 ≤ Nat.max (f s1) (f s2) := Nat.le_max_right _ _
                                _ < f pc + Nat.max (f s1) (f s2) + 1 := by omega
                      | right hnepc => exact False.elim (hnepc PC)
              · have hpreserve : U.repr u p = p → U.repr (U.union u pc s1) p = p := by
                  intro hp
                  exact (tunnel_u_repr_union_1 u pc s1 p (by
                    intro h
                    exact hpc (hp.symm.trans (h.trans PC)))).trans hp
                have hpB := BMC p
                cases hpget : PTree.get p fn.fn_code with
                | none =>
                    simp [hpget] at hpB ⊢
                    exact hpreserve hpB
                | some block =>
                    cases block with
                    | nil =>
                        simp [hpget] at hpB ⊢
                        exact hpreserve hpB
                    | cons pinstr ptail =>
                        cases pinstr with
                        | Lbranch ps =>
                            simp only [hpget] at hpB
                            simp only [branch_map_correct_2] at hpB ⊢
                            cases hpB with
                            | inl hp => exact Or.inl (hpreserve hp)
                            | inr hp =>
                                right
                                refine ⟨tunnel_u_sameclass_union_2 u pc s1 p ps hp.1, ?_⟩
                                exact hmeasure ps p hp.1.symm hp.2
                        | Lop op args' res => simp [hpget] at hpB ⊢; exact hpreserve hpB
                        | Lload chunk addr args' dst => simp [hpget] at hpB ⊢; exact hpreserve hpB
                        | Lgetstack sl ofs ty dst => simp [hpget] at hpB ⊢; exact hpreserve hpB
                        | Lsetstack src sl ofs ty => simp [hpget] at hpB ⊢; exact hpreserve hpB
                        | Lstore chunk addr args' src => simp [hpget] at hpB ⊢; exact hpreserve hpB
                        | Lcall sig ros => simp [hpget] at hpB ⊢; exact hpreserve hpB
                        | Ltailcall sig ros => simp [hpget] at hpB ⊢; exact hpreserve hpB
                        | Lbuiltin ef args' res => simp [hpget] at hpB ⊢; exact hpreserve hpB
                        | Lcond cond' args' s1' s2' =>
                            simp only [hpget] at hpB
                            simp only [branch_map_correct_2] at hpB ⊢
                            cases hpB with
                            | inl hp => exact Or.inl (hpreserve hp)
                            | inr hp =>
                                right
                                refine ⟨?_, tunnel_u_sameclass_union_2 u pc s1 p s1' hp.2.1, ?_, ?_, ?_⟩
                                · have hremove := PTree.gro_proof c hpc
                                  rw [hremove]
                                  exact hp.1
                                · exact tunnel_u_sameclass_union_2 u pc s1 p s2' hp.2.2.1
                                · exact hmeasure s1' p hp.2.1.symm hp.2.2.2.1
                                · exact hmeasure s2' p hp.2.2.1.symm hp.2.2.2.2
                        | Ljumptable arg tbl => simp [hpget] at hpB ⊢; exact hpreserve hpB
                        | Lreturn => simp [hpget] at hpB ⊢; exact hpreserve hpB
      | Lop op args res => exact ⟨f, by simpa [record_cond] using BMC⟩
      | Lload chunk addr args dst => exact ⟨f, by simpa [record_cond] using BMC⟩
      | Lgetstack sl ofs ty dst => exact ⟨f, by simpa [record_cond] using BMC⟩
      | Lsetstack src sl ofs ty => exact ⟨f, by simpa [record_cond] using BMC⟩
      | Lstore chunk addr args src => exact ⟨f, by simpa [record_cond] using BMC⟩
      | Lcall sig ros => exact ⟨f, by simpa [record_cond] using BMC⟩
      | Ltailcall sig ros => exact ⟨f, by simpa [record_cond] using BMC⟩
      | Lbuiltin ef args' res => exact ⟨f, by simpa [record_cond] using BMC⟩
      | Lbranch succ => exact ⟨f, by simpa [record_cond] using BMC⟩
      | Ljumptable arg tbl => exact ⟨f, by simpa [record_cond] using BMC⟩
      | Lreturn => exact ⟨f, by simpa [record_cond] using BMC⟩


def record_cond_correct : record_cond_correctStatement := by
  intro fn c u changed f pc b BMC GET1 GET2
  exact record_cond_correct_aux fn c u changed f pc b BMC GET1 GET2

end CompCert4Lean.Backend.Tunnelingproof

namespace CompCert4Lean.Backend.Tunnelingproof

open CompCert4Lean.Backend.Tunneling
open CompCert4Lean.Backend.LTL
open CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Logic.Rocq.Coq.Init.Specif
open CompCert4Lean.Lib.Maps

private theorem record_conds_fold_code_cases
    (c : code) (u : U.t) (changed : Bool) (pc : node) (b : bblock) :
    (record_cond ((c, u), changed) pc b).1.1 = c ∨
      (record_cond ((c, u), changed) pc b).1.1 = PTree.remove pc c := by
  cases b with
  | nil => exact Or.inl rfl
  | cons instr tail =>
      cases instr <;> try exact Or.inl rfl
      simp only [record_cond]
      split
      · exact Or.inr rfl
      · exact Or.inl rfl

noncomputable def record_conds_1_correct : record_conds_1_correctStatement := by
  intro fn c0 u0 f0 BMC0 COMPAT0
  let P : code → ((code × U.t) × Bool) → Type := fun cd st =>
    PLift (code_compat fn st.1.1) ×
      PLift (code_invariant cd st.1.1 c0) ×
      sig (fun f => branch_map_correct_2 fn st.1.1 st.1.2 f)
  have REC : P c0 (PTree.fold record_cond c0 ((c0, u0), false)) := by
    apply PTree_Properties.fold_ind_proof (P := P)
    · intro cd EMPTY
      exact ⟨⟨COMPAT0⟩, ⟨fun _ _ => rfl⟩, ⟨f0, BMC0⟩⟩
    · intro cd st pc b GET1 GET2 IH
      rcases st with ⟨⟨c, u⟩, changed⟩
      rcases IH with ⟨⟨COMPAT⟩, ⟨INV⟩, ⟨f, BMC⟩⟩
      have GET3 : PTree.get pc c = some b :=
        (INV pc (PTree.grs_proof pc cd)).trans GET2
      have CODES := record_conds_fold_code_cases c u changed pc b
      refine ⟨⟨?_⟩, ⟨?_⟩, ?_⟩
      · rcases CODES with SAME | REMOVED
        · rw [SAME]
          exact COMPAT
        · rw [REMOVED]
          intro p block GET
          by_cases EQ : p = pc
          · subst p
            rw [PTree.grs_proof (A := bblock) pc c] at GET
            cases GET
          · rw [PTree.gro_proof c EQ] at GET
            exact COMPAT p block GET
      · intro p GET
        have NE : p ≠ pc := by
          intro EQ
          subst p
          rw [GET1] at GET
          cases GET
        have OLD : PTree.get p c = PTree.get p c0 :=
          INV p (by rw [PTree.gro_proof cd NE]; exact GET)
        rcases CODES with SAME | REMOVED
        · rw [SAME]
          exact OLD
        · rw [REMOVED, PTree.gro_proof c NE]
          exact OLD
      · exact record_cond_correct fn c u changed f pc b BMC
          (COMPAT pc b GET3) (by rw [GET3]; simp)
  exact ⟨REC.1, REC.2.2⟩

end CompCert4Lean.Backend.Tunnelingproof

namespace CompCert4Lean.Backend.Tunnelingproof

open CompCert4Lean.Backend.Tunneling
open CompCert4Lean.Backend.LTL
open CompCert4Lean.Common.AST
open CompCert4Lean.Foundation.Logic.Rocq.Coq.Init.Specif
open CompCert4Lean.Lib.Maps

noncomputable def record_conds_correct : record_conds_correctStatement := by
  intro fn cu hmap hcompat
  let P : code × U.t → U.t → Type := fun cu u =>
    code_compat fn cu.1 →
      sig (fun f : node → Nat => branch_map_correct_2 fn cu.1 cu.2 f) →
      sig (fun f : node → Nat => branch_map_correct fn u f)
  have Hrec : ∀ cu : code × U.t, P cu (record_conds cu) := by
    apply record_conds_rec (P := P)
    · intro cu cu' changed hresult hchanged ih
      intro hcompat0 hmap0
      rcases cu with ⟨c, u⟩
      rcases hmap0 with ⟨f, BMC⟩
      have H1 := record_conds_1_correct fn c u f BMC hcompat0
      rcases H1 with ⟨⟨COMPAT1⟩, ⟨f1, BMC1⟩⟩
      subst changed
      have Htarget := ih (by simpa [hresult] using COMPAT1)
        ⟨f1, by simpa [hresult] using BMC1⟩
      simpa [P, hresult, record_conds] using Htarget
    · intro cu cu' changed hresult hunchanged
      intro hcompat0 hmap0
      rcases hmap0 with ⟨f, BMC⟩
      refine ⟨f, ?_⟩
      intro pc
      have BMCpc := BMC pc
      cases hget : PTree.get pc fn.fn_code with
      | none =>
          simpa [hget] using BMCpc
      | some bb =>
          cases bb with
          | nil =>
              simpa [hget] using BMCpc
          | cons instr tail =>
              cases instr with
              | Lcond cond args ifso ifnot =>
                  simp [hget] at BMCpc ⊢
                  rcases BMCpc with H | ⟨_, H⟩
                  · exact Or.inl H
                  · exact Or.inr H
              | _ =>
                  simpa [hget] using BMCpc
  exact Hrec cu hcompat hmap

end CompCert4Lean.Backend.Tunnelingproof

namespace CompCert4Lean.Backend.Tunnelingproof

open CompCert4Lean.Backend.Tunneling
open CompCert4Lean.Backend.LTL
open CompCert4Lean.Lib.Maps

noncomputable def record_gotos_correct_1 : record_gotos_correct_1Statement := by
  intro fn
  apply record_conds_correct fn (fn.fn_code, record_branches fn)
  · rcases record_branches_correct fn with ⟨f, BMC⟩
    refine ⟨f, ?_⟩
    intro pc
    have H := BMC pc
    cases GET : PTree.get pc fn.fn_code with
    | none => simpa [branch_map_correct_2, GET] using H
    | some bb =>
        cases bb with
        | nil => simpa [branch_map_correct_2, GET] using H
        | cons instr tail =>
            cases instr with
            | Lcond cond args s1 s2 =>
                left
                simpa [GET] using H
            | _ => simpa [branch_map_correct_2, GET] using H
  · intro pc b GET
    exact GET

end CompCert4Lean.Backend.Tunnelingproof

namespace CompCert4Lean.Backend.Tunnelingproof

open CompCert4Lean.Backend.Tunneling
open CompCert4Lean.Backend.LTL
open CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Coqlib

private theorem gotos_measure_branch_step
    (c : code) (u : U.t) (f : node → Nat) (pc : node) (b : bblock)
    (BMC : branch_map_correct_1 (PTree.remove pc c) u f)
    (GET : PTree.get pc c = some b) :
    branch_map_correct_1 c (record_branch_measure (u, f) pc b).1
      (record_branch_measure (u, f) pc b).2 := by
  have H := (record_branch_correct c u f pc b BMC GET).2
  cases b with
  | nil => exact H
  | cons instr tail => cases instr <;> exact H

private theorem gotos_measure_cond_step
    (fn : function) (c : code) (u : U.t) (changed : Bool)
    (f : node → Nat) (pc : node) (b : bblock)
    (BMC : branch_map_correct_2 fn c u f)
    (GET1 : PTree.get pc fn.fn_code = some b)
    (GET2 : PTree.get pc c ≠ none) :
    branch_map_correct_2 fn
      (record_cond_measure (((c, u), changed), f) pc b).1.1.1
      (record_cond_measure (((c, u), changed), f) pc b).1.1.2
      (record_cond_measure (((c, u), changed), f) pc b).2 := by
  cases b with
  | nil => simpa [record_cond_measure, record_cond] using BMC
  | cons instr tail =>
      cases instr with
      | Lcond cond args s1 s2 =>
          delta record_cond_measure record_cond
          rw [show peqNode = peq from rfl]
          cases hpeq : peq (U.repr u s1) (U.repr u s2) with
          | right hneq => simpa [hpeq] using BMC
          | left heq =>
              simp [hpeq]
              have PC : U.repr u pc = pc := by
                have h := BMC pc
                rw [GET1] at h
                exact h.elim id (fun h => False.elim (GET2 h.1))
              have hmeasure : ∀ (x y : node),
                  U.repr u x = U.repr u y → f x < f y →
                  measure_cond u pc s1 s2 f x < measure_cond u pc s1 s2 f y := by
                intro x y hxy hlt
                unfold measure_cond
                cases htest : peqNode (U.repr u s1) pc with
                | left _ => simpa [htest] using hlt
                | right _ =>
                    cases hx : peqNode (U.repr u x) pc with
                    | left heqx =>
                        cases hy : peqNode (U.repr u y) pc with
                        | left heqy =>
                            simp [htest, hx, hy]
                            omega
                        | right hney =>
                            exact False.elim (hney (hxy.symm.trans heqx))
                    | right hnex =>
                        cases hy : peqNode (U.repr u y) pc with
                        | left heqy =>
                            exact False.elim (hnex (hxy.trans heqy))
                        | right _ => simpa [htest, hx, hy] using hlt
              intro p
              by_cases hpc : p = pc
              · subst p
                simp only [GET1]
                have hpc1 : U.repr (U.union u pc s1) pc = U.repr u s1 :=
                  tunnel_u_repr_union_2 u pc s1 pc rfl
                have hpc2 : U.repr (U.union u pc s1) s1 = U.repr u s1 :=
                  tunnel_u_repr_union_3 u pc s1
                have hpc3 : U.repr (U.union u pc s1) s2 = U.repr u s2 := by
                  by_cases hs : U.repr u s2 = U.repr u pc
                  · calc
                      U.repr (U.union u pc s1) s2 = U.repr u s1 :=
                        tunnel_u_repr_union_2 u pc s1 s2 hs
                      _ = U.repr u s2 := heq
                  · exact tunnel_u_repr_union_1 u pc s1 s2 hs
                rw [hpc1, hpc2, hpc3]
                cases htest : peqNode (U.repr u s1) pc with
                | left hsame => exact Or.inl hsame
                | right hdiff =>
                    right
                    have hs2pc : U.repr u s2 ≠ pc := by
                      intro hs
                      apply hdiff
                      exact heq.trans hs
                    refine ⟨PTree.grs_proof (A := bblock) pc c, rfl, heq, ?_, ?_⟩
                    · unfold measure_cond
                      cases hpc' : peqNode (U.repr u pc) pc with
                      | left _ =>
                          simp [htest, hpc']
                          calc
                            f s1 ≤ Nat.max (f s1) (f s2) := Nat.le_max_left _ _
                            _ < f pc + Nat.max (f s1) (f s2) + 1 := by omega
                      | right hnepc => exact False.elim (hnepc PC)
                    · unfold measure_cond
                      cases hpc' : peqNode (U.repr u pc) pc with
                      | left _ =>
                          cases hs2' : peqNode (U.repr u s2) pc with
                          | left heq2 => exact False.elim (hs2pc heq2)
                          | right _ =>
                              simp [htest, hpc', hs2']
                              calc
                                f s2 ≤ Nat.max (f s1) (f s2) := Nat.le_max_right _ _
                                _ < f pc + Nat.max (f s1) (f s2) + 1 := by omega
                      | right hnepc => exact False.elim (hnepc PC)
              · have hpreserve : U.repr u p = p → U.repr (U.union u pc s1) p = p := by
                  intro hp
                  exact (tunnel_u_repr_union_1 u pc s1 p (by
                    intro h
                    exact hpc (hp.symm.trans (h.trans PC)))).trans hp
                have hpB := BMC p
                cases hpget : PTree.get p fn.fn_code with
                | none =>
                    simp [hpget] at hpB ⊢
                    exact hpreserve hpB
                | some block =>
                    cases block with
                    | nil =>
                        simp [hpget] at hpB ⊢
                        exact hpreserve hpB
                    | cons pinstr ptail =>
                        cases pinstr with
                        | Lbranch ps =>
                            simp only [hpget] at hpB
                            simp only [branch_map_correct_2] at hpB ⊢
                            cases hpB with
                            | inl hp => exact Or.inl (hpreserve hp)
                            | inr hp =>
                                right
                                refine ⟨tunnel_u_sameclass_union_2 u pc s1 p ps hp.1, ?_⟩
                                exact hmeasure ps p hp.1.symm hp.2
                        | Lop op args' res => simp [hpget] at hpB ⊢; exact hpreserve hpB
                        | Lload chunk addr args' dst => simp [hpget] at hpB ⊢; exact hpreserve hpB
                        | Lgetstack sl ofs ty dst => simp [hpget] at hpB ⊢; exact hpreserve hpB
                        | Lsetstack src sl ofs ty => simp [hpget] at hpB ⊢; exact hpreserve hpB
                        | Lstore chunk addr args' src => simp [hpget] at hpB ⊢; exact hpreserve hpB
                        | Lcall sig ros => simp [hpget] at hpB ⊢; exact hpreserve hpB
                        | Ltailcall sig ros => simp [hpget] at hpB ⊢; exact hpreserve hpB
                        | Lbuiltin ef args' res => simp [hpget] at hpB ⊢; exact hpreserve hpB
                        | Lcond cond' args' s1' s2' =>
                            simp only [hpget] at hpB
                            simp only [branch_map_correct_2] at hpB ⊢
                            cases hpB with
                            | inl hp => exact Or.inl (hpreserve hp)
                            | inr hp =>
                                right
                                refine ⟨?_, tunnel_u_sameclass_union_2 u pc s1 p s1' hp.2.1, ?_, ?_, ?_⟩
                                · have hremove := PTree.gro_proof c hpc
                                  rw [hremove]
                                  exact hp.1
                                · exact tunnel_u_sameclass_union_2 u pc s1 p s2' hp.2.2.1
                                · exact hmeasure s1' p hp.2.1.symm hp.2.2.2.1
                                · exact hmeasure s2' p hp.2.2.1.symm hp.2.2.2.2
                        | Ljumptable arg tbl => simp [hpget] at hpB ⊢; exact hpreserve hpB
                        | Lreturn => simp [hpget] at hpB ⊢; exact hpreserve hpB
      | Lop op args res => simpa [record_cond_measure, record_cond] using BMC
      | Lload chunk addr args dst => simpa [record_cond_measure, record_cond] using BMC
      | Lgetstack sl ofs ty dst => simpa [record_cond_measure, record_cond] using BMC
      | Lsetstack src sl ofs ty => simpa [record_cond_measure, record_cond] using BMC
      | Lstore chunk addr args src => simpa [record_cond_measure, record_cond] using BMC
      | Lcall sig ros => simpa [record_cond_measure, record_cond] using BMC
      | Ltailcall sig ros => simpa [record_cond_measure, record_cond] using BMC
      | Lbuiltin ef args' res => simpa [record_cond_measure, record_cond] using BMC
      | Lbranch succ => simpa [record_cond_measure, record_cond] using BMC
      | Ljumptable arg tbl => simpa [record_cond_measure, record_cond] using BMC
      | Lreturn => simpa [record_cond_measure, record_cond] using BMC

end CompCert4Lean.Backend.Tunnelingproof

namespace CompCert4Lean.Backend.Tunnelingproof

open CompCert4Lean.Backend.Tunneling
open CompCert4Lean.Backend.LTL
open CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Maps

private theorem gotos_fold_projection {A B C : Type}
    (step : B → PTree.elt → A → B) (step' : C → PTree.elt → A → C)
    (project : B → C)
    (H : ∀ st pc b, project (step st pc b) = step' (project st) pc b)
    (m : PTree.t A) (init : B) :
    project (PTree.fold step m init) = PTree.fold step' m (project init) := by
  erw [PTree.fold_spec_proof, PTree.fold_spec_proof]
  have aux : ∀ (l : List (PTree.elt × A)) (st : B),
      project (l.foldl (fun a p => step a p.1 p.2) st) =
        l.foldl (fun a p => step' a p.1 p.2) (project st) := by
    intro l
    induction l with
    | nil => intro st; rfl
    | cons p l IH =>
        intro st
        simp only [List.foldl_cons]
        rw [IH, H]
  exact aux _ _

private theorem gotos_branch_step_fst (st : U.t × (node → Nat))
    (pc : node) (b : bblock) :
    (record_branch_measure st pc b).1 = record_branch st.1 pc b := by
  cases b with
  | nil => rfl
  | cons instr tail => cases instr <;> rfl

private theorem gotos_branches_measure_fst (fn : function) :
    (record_branches_measure fn).1 = record_branches fn := by
  exact gotos_fold_projection record_branch_measure record_branch Prod.fst
    gotos_branch_step_fst fn.fn_code (U.empty, fun _ => 0)

private theorem gotos_branches_measure_correct (fn : function) :
    branch_map_correct_1 fn.fn_code (record_branches_measure fn).1
      (record_branches_measure fn).2 := by
  let P : code → (U.t × (node → Nat)) → Prop := fun c st =>
    branch_map_correct_1 c st.1 st.2
  apply PTree_Properties.fold_rec_proof (P := P)
  · intro c c' st EXT IH pc
    rw [← EXT pc]
    exact IH pc
  · intro pc
    change U.repr U.empty pc = pc
    exact U.repr_empty_proof pc
  · intro c st pc b NONE GET IH
    rcases st with ⟨u, f⟩
    apply gotos_measure_branch_step
    · intro p
      rw [PTree.getRemove_equation]
      by_cases EQ : p = pc
      · subst p
        have H := IH pc
        simp only [P, branch_map_correct_1, NONE] at H
        simpa using H
      · rw [PTree.getSet_equation]
        simp only [EQ, ↓reduceDIte]
        exact IH p
    · simp [PTree.getSet_equation]

private theorem gotos_cond_step_fst
    (st : (((code × U.t) × Bool) × (node → Nat))) (pc : node) (b : bblock) :
    (record_cond_measure st pc b).1 = record_cond st.1 pc b := by
  cases b with
  | nil => rfl
  | cons instr tail =>
      cases instr <;> try rfl
      next cond args s1 s2 =>
        cases H : peqNode (U.repr st.1.1.2 s1) (U.repr st.1.1.2 s2) <;>
          simp [record_cond_measure, H]

private theorem gotos_conds_fold_fst (cu : code × U.t) (f : node → Nat) :
    (PTree.fold record_cond_measure cu.1 ((cu, false), f)).1 =
      record_conds_1 cu := by
  exact gotos_fold_projection record_cond_measure record_cond Prod.fst
    gotos_cond_step_fst cu.1 ((cu, false), f)

private theorem gotos_conds_measure_fold (cu : code × U.t) (f : node → Nat) :
    record_conds_1_measure cu f =
      PTree.fold record_cond_measure cu.1 ((cu, false), f) := by
  apply Prod.ext
  · exact (gotos_conds_fold_fst cu f).symm
  · rfl

private theorem gotos_conds_1_measure_correct
    (fn : function) (c0 : code) (u0 : U.t) (f0 : node → Nat)
    (BMC0 : branch_map_correct_2 fn c0 u0 f0) (COMPAT0 : code_compat fn c0) :
    code_compat fn (record_conds_1_measure (c0, u0) f0).1.1.1 ∧
      branch_map_correct_2 fn (record_conds_1_measure (c0, u0) f0).1.1.1
        (record_conds_1_measure (c0, u0) f0).1.1.2
        (record_conds_1_measure (c0, u0) f0).2 := by
  let P : code → (((code × U.t) × Bool) × (node → Nat)) → Type := fun cd st =>
    PLift (code_compat fn st.1.1.1 ∧ code_invariant cd st.1.1.1 c0 ∧
      branch_map_correct_2 fn st.1.1.1 st.1.1.2 st.2)
  have REC : P c0 (PTree.fold record_cond_measure c0 (((c0, u0), false), f0)) := by
    apply PTree_Properties.fold_ind_proof (P := P)
    · intro cd EMPTY
      exact ⟨COMPAT0, (fun _ _ => rfl), BMC0⟩
    · intro cd st pc b GET1 GET2 IH
      rcases st with ⟨⟨⟨c, u⟩, changed⟩, f⟩
      rcases IH with ⟨COMPAT, INV, BMC⟩
      have GET3 : PTree.get pc c = some b :=
        (INV pc (PTree.grs_proof pc cd)).trans GET2
      have CODES := record_conds_fold_code_cases c u changed pc b
      refine ⟨?_, ?_, ?_⟩
      · change code_compat fn (record_cond_measure (((c, u), changed), f) pc b).1.1.1
        erw [gotos_cond_step_fst]
        rcases CODES with SAME | REMOVED
        · rw [SAME]
          exact COMPAT
        · rw [REMOVED]
          intro p block GET
          by_cases EQ : p = pc
          · subst p
            rw [PTree.grs_proof (A := bblock) pc c] at GET
            cases GET
          · rw [PTree.gro_proof c EQ] at GET
            exact COMPAT p block GET
      · change code_invariant cd (record_cond_measure (((c, u), changed), f) pc b).1.1.1 c0
        erw [gotos_cond_step_fst]
        intro p GET
        have NE : p ≠ pc := by
          intro EQ
          subst p
          rw [GET1] at GET
          cases GET
        have OLD : PTree.get p c = PTree.get p c0 :=
          INV p (by rw [PTree.gro_proof cd NE]; exact GET)
        rcases CODES with SAME | REMOVED
        · rw [SAME]
          exact OLD
        · rw [REMOVED, PTree.gro_proof c NE]
          exact OLD
      · exact gotos_measure_cond_step fn c u changed f pc b BMC
          (COMPAT pc b GET3) (by rw [GET3]; simp)
  rw [gotos_conds_measure_fold]
  exact ⟨REC.down.1, REC.down.2.2⟩

end CompCert4Lean.Backend.Tunnelingproof

namespace CompCert4Lean.Backend.Tunnelingproof

open CompCert4Lean.Backend.Tunneling
open CompCert4Lean.Backend.LTL
open CompCert4Lean.Common.AST
open CompCert4Lean.Lib.Maps

private theorem gotos_measure_wf_equation (cu : code × U.t) (f : node → Nat) :
    record_conds_measure_wf (cu, f) =
      if (record_conds_1 cu).2 then
        record_conds_measure_wf ((record_conds_1 cu).1, record_conds_1_witness cu f)
      else (cu.2, f) := by
  rw [record_conds_measure_wf, WellFounded.fix_eq]
  simp only [record_conds_1_measure]
  split <;> rename_i H <;> simp [H, record_conds_measure_wf] <;> rfl

private theorem gotos_conds_measure_correct (fn : function) (cu : code × U.t)
    (f : node → Nat) (BMC : branch_map_correct_2 fn cu.1 cu.2 f)
    (COMPAT : code_compat fn cu.1) :
    branch_map_correct fn (record_conds cu) (record_conds_measure_wf (cu, f)).2 := by
  let P : code × U.t → U.t → Type := fun cu u => PLift
    (∀ f : node → Nat, branch_map_correct_2 fn cu.1 cu.2 f →
      code_compat fn cu.1 →
      branch_map_correct fn u (record_conds_measure_wf (cu, f)).2)
  have REC : ∀ cu, P cu (record_conds cu) := by
    apply record_conds_rec (P := P)
    · intro cu cu' changed RESULT CHANGED IH
      refine ⟨?_⟩
      intro f BMC COMPAT
      have NEXT := gotos_conds_1_measure_correct fn cu.1 cu.2 f BMC COMPAT
      have COMPAT' : code_compat fn cu'.1 := by
        simpa [record_conds_1_measure, RESULT] using NEXT.1
      have BMC' : branch_map_correct_2 fn cu'.1 cu'.2
          (record_conds_1_witness cu f) := by
        simpa [record_conds_1_measure, RESULT] using NEXT.2
      have H := IH.down (record_conds_1_witness cu f) BMC' COMPAT'
      rw [gotos_measure_wf_equation, RESULT, CHANGED]
      exact H
    · intro cu cu' changed RESULT UNCHANGED
      refine ⟨?_⟩
      intro f BMC COMPAT
      rw [gotos_measure_wf_equation, RESULT, UNCHANGED]
      intro pc
      have H := BMC pc
      cases GET : PTree.get pc fn.fn_code with
      | none => simpa [branch_map_correct, GET] using H
      | some b =>
          cases b with
          | nil => simpa [branch_map_correct, GET] using H
          | cons instr tail =>
              cases instr with
              | Lcond cond args s1 s2 =>
                  simp only [GET] at H
                  rcases H with H | ⟨_, H⟩
                  · exact Or.inl H
                  · exact Or.inr H
              | _ => simpa [branch_map_correct, GET] using H
  exact (REC cu).down f BMC COMPAT

theorem record_gotos_correct : record_gotos_correctStatement := by
  intro fn
  have BR := gotos_branches_measure_correct fn
  have BMC : branch_map_correct_2 fn fn.fn_code (record_branches_measure fn).1
      (record_branches_measure fn).2 := by
    intro pc
    have H := BR pc
    cases GET : PTree.get pc fn.fn_code with
    | none => simpa [branch_map_correct_2, GET] using H
    | some b =>
        cases b with
        | nil => simpa [branch_map_correct_2, GET] using H
        | cons instr tail =>
            cases instr with
            | Lcond cond args s1 s2 =>
                left
                simpa [GET] using H
            | _ => simpa [branch_map_correct_2, GET] using H
  have H := gotos_conds_measure_correct fn
    (fn.fn_code, (record_branches_measure fn).1) (record_branches_measure fn).2
    BMC (fun _ _ GET => GET)
  change branch_map_correct fn (record_gotos fn)
    (record_gotos_correct_1_projection fn)
  change branch_map_correct fn (record_conds (fn.fn_code, record_branches fn))
    (record_conds_measure_wf
      ((fn.fn_code, (record_branches_measure fn).1), (record_branches_measure fn).2)).2
  rw [gotos_branches_measure_fst] at H ⊢
  exact H

end CompCert4Lean.Backend.Tunnelingproof

namespace CompCert4Lean.Backend.Tunnelingproof

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Common.AST
open CompCert4Lean.Common.Values
open CompCert4Lean.Common.Memory
open CompCert4Lean.Common.Memdata
open CompCert4Lean.Common.Memtype
open CompCert4Lean.Common.Events
open CompCert4Lean.Common.ExternalCalls
open CompCert4Lean.Common.Globalenvs
open CompCert4Lean.Backend.LTL
open CompCert4Lean.Backend.Locations
open CompCert4Lean.Backend.Tunneling
open CompCert4Lean.X86.Machregs
open CompCert4Lean.X86.Op
open CompCert4Lean.Lib.Coqlib
open CompCert4Lean.Lib.Maps
open CompCert4Lean.Lib.Integers
open CompCert4Lean.Flocq.IEEE754.Binary (BinaryNormalizeCertificate)

private theorem pgts_add_zero (x : Z) : zOfInt (intOfZ x + 0) = x := by
  simp [zOfInt_intOfZ]

private theorem pgts_id_no_overlap (m : mem) :
    Mem.meminj_no_overlap inject_id m := by
  intro b1 b1' d1 b2 b2' d2 ofs1 ofs2 hne h1 h2 _ _
  have h1' : (b1, (.Z0 : Z)) = (b1', d1) := Option.some.inj h1
  have h2' : (b2, (.Z0 : Z)) = (b2', d2) := Option.some.inj h2
  cases h1'
  cases h2'
  exact Or.inl hne

private theorem pgts_store_extends : Mem.store_within_extendsStatement := by
  intro chunk m1 m2 b ofs v1 n1 v2 hext hs hv
  obtain ⟨n2, hs2, hi⟩ := Mem.store_mapped_inj inject_id chunk m1 b ofs v1 n1
    m2 b .Z0 v2 hext.mext_inj hs (pgts_id_no_overlap m1) rfl
    ((val_inject_id v1 v2).mpr hv)
  change Mem.store chunk m2 b (zOfInt (intOfZ ofs + 0)) v2 = some n2 at hs2
  rw [pgts_add_zero] at hs2
  refine ⟨n2, hs2, ?_⟩
  constructor
  · rw [Mem.nextblock_store _ _ _ _ _ _ hs, Mem.nextblock_store _ _ _ _ _ _ hs2]
    exact hext.mext_next
  · exact hi
  · intro b' ofs' k p hp
    obtain hp | hn := hext.mext_perm_inv b' ofs' k p
      (Mem.perm_store_2 _ _ _ _ _ _ hs2 _ _ _ _ hp)
    · exact Or.inl (Mem.perm_store_1 _ _ _ _ _ _ hs _ _ _ _ hp)
    · exact Or.inr (fun h => hn (Mem.perm_store_2 _ _ _ _ _ _ hs _ _ _ _ h))

private theorem pgts_storebytes_extends : Mem.storebytes_within_extendsStatement := by
  intro m1 m2 b ofs bytes1 n1 bytes2 hext hs hv
  obtain ⟨n2, hs2, hi⟩ := Mem.storebytes_mapped_inj inject_id m1 b ofs bytes1 n1
    m2 b .Z0 bytes2 hext.mext_inj hs (pgts_id_no_overlap m1) rfl hv
  change Mem.storebytes m2 b (zOfInt (intOfZ ofs + 0)) bytes2 = some n2 at hs2
  rw [pgts_add_zero] at hs2
  refine ⟨n2, hs2, ?_⟩
  constructor
  · rw [Mem.nextblock_storebytes _ _ _ _ _ hs, Mem.nextblock_storebytes _ _ _ _ _ hs2]
    exact hext.mext_next
  · exact hi
  · intro b' ofs' k p hp
    obtain hp | hn := hext.mext_perm_inv b' ofs' k p
      (Mem.perm_storebytes_2 _ _ _ _ _ hs2 _ _ _ _ hp)
    · exact Or.inl (Mem.perm_storebytes_1 _ _ _ _ _ hs _ _ _ _ hp)
    · exact Or.inr (fun h => hn (Mem.perm_storebytes_2 _ _ _ _ _ hs _ _ _ _ h))

private theorem pgts_free_extends : Mem.free_parallel_extendsStatement := by
  intro m1 m2 b lo hi n1 hext hf
  have hr := Mem.range_perm_inj inject_id m1 m2 b lo hi Cur Freeable b .Z0
    hext.mext_inj (Mem.free_range_perm _ _ _ _ _ hf) rfl
  change Mem.range_perm m2 b (zOfInt (intOfZ lo + 0))
    (zOfInt (intOfZ hi + 0)) Cur Freeable at hr
  rw [pgts_add_zero, pgts_add_zero] at hr
  obtain ⟨n2, hf2⟩ := Mem.range_perm_free m2 b lo hi hr
  refine ⟨n2, hf2, ?_⟩
  constructor
  · rw [Mem.nextblock_free _ _ _ _ _ hf, Mem.nextblock_free _ _ _ _ _ hf2]
    exact hext.mext_next
  · apply Mem.free_right_inj inject_id n1 m2 b lo hi n2
      (Mem.free_left_inj inject_id m1 m2 b lo hi n1 hext.mext_inj hf) hf2
    intro b' delta ofs k p hmap hp hb
    have heq : (b', (.Z0 : Z)) = (b, delta) := Option.some.inj hmap
    cases heq
    change intOfZ lo ≤ intOfZ (zOfInt (intOfZ ofs + 0)) ∧
      intOfZ (zOfInt (intOfZ ofs + 0)) < intOfZ hi at hb
    rw [pgts_add_zero] at hb
    exact Mem.perm_free_2 _ _ _ _ _ hf _ _ _ hb hp
  · intro b' ofs k p hp
    obtain hp1 | hn := hext.mext_perm_inv b' ofs k p
      (Mem.perm_free_3 _ _ _ _ _ hf2 _ _ _ _ hp)
    · obtain ⟨hb, hlo, hhi⟩ | hp1' := Mem.perm_free_inv _ _ _ _ _ hf _ _ _ _ hp1
      · subst b'
        exact False.elim (Mem.perm_free_2 _ _ _ _ _ hf2 _ _ _ ⟨hlo, hhi⟩ hp)
      · exact Or.inl hp1'
    · exact Or.inr (fun h => hn (Mem.perm_free_3 _ _ _ _ _ hf _ _ _ _ h))

private theorem pgts_alloc_extends
    (m1 m2 : mem) (lo hi : Z) (n1 : mem) (b : block)
    (hext : Mem.extends m1 m2) (ha : Mem.alloc m1 lo hi = (n1, b)) :
    ∃ n2, Mem.alloc m2 lo hi = (n2, b) ∧ Mem.extends n1 n2 := by
  cases ha2 : Mem.alloc m2 lo hi with
  | mk n2 b2 =>
    have hb : b2 = b := by
      rw [Mem.alloc_result _ _ _ _ _ ha2, Mem.alloc_result _ _ _ _ _ ha]
      exact hext.mext_next.symm
    subst b2
    have hperm : ∀ ofs k p, intOfZ lo ≤ intOfZ ofs ∧ intOfZ ofs < intOfZ hi → Mem.perm n2 b ofs k p := by
      intro ofs k p hr
      exact Mem.perm_implies _ _ _ _ _ _
        (Mem.perm_alloc_2 _ _ _ _ _ ha2 _ _ hr) (perm_F_any p)
    refine ⟨n2, rfl, ?_⟩
    constructor
    · rw [Mem.nextblock_alloc _ _ _ _ _ ha, Mem.nextblock_alloc _ _ _ _ _ ha2,
        hext.mext_next]
    · apply Mem.alloc_left_mapped_inj inject_id m1 n2 lo hi n1 b b .Z0
        (Mem.alloc_right_inj inject_id m1 m2 lo hi b n2 hext.mext_inj ha2) ha
        (Mem.valid_new_block _ _ _ _ _ ha2)
      · intro chunk _
        refine ⟨.Z0, ?_⟩
        apply intOfZ_injective
        change 0 = intOfZ (zOfInt (intOfZ (align_chunk chunk) * 0))
        rw [intOfZ_zOfInt]
        simp
      · intro ofs k p hr
        change Mem.perm n2 b (zOfInt (intOfZ ofs + 0)) k p
        rw [pgts_add_zero]
        exact hperm ofs k p hr
      · rfl
    · intro b' ofs k p hp
      by_cases hb : b' = b
      · subst b'
        apply Or.inl
        exact Mem.perm_implies _ _ _ _ _ _
          (Mem.perm_alloc_2 _ _ _ _ _ ha _ _
            (Mem.perm_alloc_3 _ _ _ _ _ ha2 _ _ _ hp)) (perm_F_any p)
      · obtain hp1 | hn := hext.mext_perm_inv b' ofs k p
          (Mem.perm_alloc_4 _ _ _ _ _ ha2 _ _ _ _ hp hb)
        · exact Or.inl (Mem.perm_alloc_1 _ _ _ _ _ ha _ _ _ _ hp1)
        · exact Or.inr (fun h => hn (Mem.perm_alloc_4 _ _ _ _ _ ha _ _ _ _ h hb))


private theorem pgts_lessdef_one {v : val} {vs : List val}
    (h : Val.lessdef_list [v] vs) :
    ∃ v', vs = [v'] ∧ Val.lessdef v v' := by
  cases h with
  | lessdef_list_cons v1 v2 vl1 vl2 hv ht =>
    cases ht
    exact ⟨v2, rfl, hv⟩

private theorem pgts_lessdef_two {v w : val} {vs : List val}
    (h : Val.lessdef_list [v, w] vs) :
    ∃ v' w', vs = [v', w'] ∧ Val.lessdef v v' ∧ Val.lessdef w w' := by
  cases h with
  | lessdef_list_cons v1 v2 vl1 vl2 hv ht =>
    obtain ⟨w', hw, hl⟩ := pgts_lessdef_one ht
    subst vl2
    exact ⟨v2, w', rfl, hv, hl⟩

private theorem pgts_call_extends
    [binary64_certificate : BinaryNormalizeCertificate (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
    (xi : ExternalCalls) (ef : external_function) (ge : Senv.t)
    (vargs : List val) (m1 : mem) (t : trace) (vres : val) (m2 m1' : mem)
    (vargs' : List val)
    (hc : external_call xi ef ge vargs m1 t vres m2)
    (hext : Mem.extends m1 m1') (hargs : Val.lessdef_list vargs vargs') :
    ∃ vres' m2', external_call xi ef ge vargs' m1' t vres' m2' ∧
      Val.lessdef vres vres' ∧ Mem.extends m2 m2' := by
  cases ef with
  | EF_external name sg =>
    obtain ⟨v', m', hcall, hval, hmem, _⟩ :=
      (external_functions_properties xi name sg).ec_mem_extends
        ge vargs m1 t vres m2 m1' vargs' hc hext hargs
    exact ⟨v', m', hcall, hval, hmem⟩
  | EF_inline_asm text sg clobbers =>
    obtain ⟨v', m', hcall, hval, hmem, _⟩ :=
      (inline_assembly_properties xi text sg).ec_mem_extends
        ge vargs m1 t vres m2 m1' vargs' hc hext hargs
    exact ⟨v', m', hcall, hval, hmem⟩
  | EF_builtin name sg | EF_runtime name sg =>
    change builtin_or_external_sem xi name sg ge vargs m1 t vres m2 at hc
    change ∃ vres' m2', builtin_or_external_sem xi name sg ge vargs' m1' t vres' m2' ∧
      Val.lessdef vres vres' ∧ Mem.extends m2 m2'
    unfold builtin_or_external_sem at hc ⊢
    cases hlookup : CompCert4Lean.Common.Builtins.lookup_builtin_function name sg with
    | some bf =>
      rw [hlookup] at hc
      obtain ⟨v', hcall, hval⟩ := known_builtin_sem_lessdef bf ge vargs m1 t vres m2
        ge vargs' m1' hc hargs
      cases hc
      exact ⟨v', m1', hcall, hval, hext⟩
    | none =>
      rw [hlookup] at hc
      obtain ⟨v', m', hcall, hval, hmem, _⟩ :=
        (external_functions_properties xi name sg).ec_mem_extends
          ge vargs m1 t vres m2 m1' vargs' hc hext hargs
      exact ⟨v', m', hcall, hval, hmem⟩
  | EF_vload chunk =>
    cases hc with
    | volatile_load_sem_intro b ofs m t v hl =>
      obtain ⟨vptr, rfl, hp⟩ := pgts_lessdef_one hargs
      cases hp
      obtain ⟨v', hload, hval⟩ := volatile_load_extends ge chunk m1 b ofs t vres m1' hl hext
      exact ⟨v', m1', volatile_load_sem_intro b ofs m1' t v' hload, hval, hext⟩
  | EF_vstore chunk =>
    cases hc with
    | volatile_store_sem_intro b ofs m v t n hs =>
      obtain ⟨vptr, v', rfl, hp, hv⟩ := pgts_lessdef_two hargs
      cases hp
      cases hs with
      | volatile_store_vol id ev v hvol hfind hmatch =>
        refine ⟨Vundef, m1', volatile_store_sem_intro b ofs m1' v' _ m1' ?_,
          Val.lessdef_refl _, hext⟩
        exact volatile_store_vol chunk m1' b ofs id ev v' hvol hfind
          (eventval_match_lessdef ge ev (type_of_chunk chunk) _ _ hmatch
            (Val.load_result_lessdef chunk v v' hv))
      | volatile_store_nonvol =>
        rename_i hvol hstore
        obtain ⟨n', hstore', hext'⟩ := pgts_store_extends chunk m1 m1' b
          (Ptrofs.unsigned ofs) v m2 v' hext hstore hv
        exact ⟨Vundef, n', volatile_store_sem_intro b ofs m1' v' _ n'
          (volatile_store_nonvol chunk m1' b ofs v' n' hvol hstore'),
          Val.lessdef_refl _, hext'⟩
  | EF_malloc =>
    cases hc with
    | extcall_malloc_sem_intro sz m n b n' ha hs =>
      obtain ⟨v', rfl, hv⟩ := pgts_lessdef_one hargs
      change Val.lessdef (.Vlong _) v' at hv
      cases hv
      obtain ⟨n2, ha2, hext2⟩ := pgts_alloc_extends m1 m1' _ _ n b hext ha
      obtain ⟨n2', hs2, hext2'⟩ := pgts_store_extends _ n n2 b _ _ m2 _
        hext2 hs (Val.lessdef_refl _)
      exact ⟨Vptr b Ptrofs.zero, n2', extcall_malloc_sem_intro sz m1' n2 b n2' ha2 hs2,
        Val.lessdef_refl _, hext2'⟩
  | EF_free =>
    cases hc with
    | extcall_free_sem_ptr b lo sz m n hl hf =>
      obtain ⟨v', rfl, hv⟩ := pgts_lessdef_one hargs
      cases hv
      obtain ⟨sz', hl', hsz⟩ := Mem.load_extends _ m1 m1' b _ _ hext hl
      change Val.lessdef (.Vlong _) sz' at hsz
      cases hsz
      obtain ⟨n', hf', hext'⟩ := pgts_free_extends m1 m1' b _ _ m2 hext hf
      exact ⟨Vundef, n', extcall_free_sem_ptr b lo sz m1' n' hl' hf',
        Val.lessdef_refl _, hext'⟩
    | extcall_free_sem_null m =>
      obtain ⟨v', rfl, hv⟩ := pgts_lessdef_one hargs
      change Val.lessdef (.Vlong _) v' at hv
      cases hv
      exact ⟨Vundef, m1', extcall_free_sem_null m1', Val.lessdef_refl _, hext⟩
  | EF_memcpy sz al =>
    cases hc with
    | extcall_memcpy_sem_intro bd od bs os m bytes n hal hsz hsa hsrc hdst hno hl hs =>
      obtain ⟨v1, v2, rfl, hv1, hv2⟩ := pgts_lessdef_two hargs
      cases hv1
      cases hv2
      obtain ⟨bytes', hl', hbytes⟩ := Mem.loadbytes_inj inject_id m1 m1' sz bs
        (Ptrofs.unsigned os) bs .Z0 bytes hext.mext_inj hl rfl
      change Mem.loadbytes m1' bs (zOfInt (intOfZ (Ptrofs.unsigned os) + 0)) sz =
        some bytes' at hl'
      rw [pgts_add_zero] at hl'
      obtain ⟨n', hs', hext'⟩ := pgts_storebytes_extends m1 m1' bd
        (Ptrofs.unsigned od) bytes m2 bytes' hext hs hbytes
      exact ⟨Vundef, n', extcall_memcpy_sem_intro bd od bs os m1' bytes' n'
        hal hsz hsa hsrc hdst hno hl' hs', Val.lessdef_refl _, hext'⟩
  | EF_annot kind text targs =>
    cases hc with
    | extcall_annot_sem_intro evs hm =>
      exact ⟨Vundef, m1', extcall_annot_sem_intro vargs' m1' evs
        (eventval_list_match_lessdef ge evs targs vargs hm vargs' hargs),
        Val.lessdef_refl _, hext⟩
  | EF_annot_val kind text targ =>
    cases hc with
    | extcall_annot_val_sem_intro v m ev hm =>
      obtain ⟨v', rfl, hv⟩ := pgts_lessdef_one hargs
      exact ⟨v', m1', extcall_annot_val_sem_intro v' m1' ev
        (eventval_match_lessdef ge ev targ vres v' hm hv), hv, hext⟩
  | EF_debug kind text targs =>
    cases hc
    exact ⟨Vundef, m1', extcall_debug_sem_intro vargs' m1', Val.lessdef_refl _, hext⟩


private theorem pgts_unary_total_aux (f : val → val)
    (hundef : f .Vundef = .Vundef) {a b : val} (h : Val.lessdef a b) :
    Val.lessdef (f a) (f b) := by
  cases h with
  | lessdef_refl => exact Val.lessdef_refl _
  | lessdef_undef => rw [hundef]; exact Val.lessdef_undef _

private theorem pgts_binary_total_aux (f : val → val → val)
    (hleft : ∀ v, f .Vundef v = .Vundef)
    (hright : ∀ v, f v .Vundef = .Vundef)
    {a a' b b' : val} (ha : Val.lessdef a a') (hb : Val.lessdef b b') :
    Val.lessdef (f a b) (f a' b') := by
  cases ha with
  | lessdef_undef => rw [hleft]; exact Val.lessdef_undef _
  | lessdef_refl =>
      cases hb with
      | lessdef_undef => rw [hright]; exact Val.lessdef_undef _
      | lessdef_refl => exact Val.lessdef_refl _

private theorem pgts_unary_partial_aux {α : Type} (f : val → Option α)
    (hundef : f .Vundef = none) {a b : val} {v : α}
    (h : Val.lessdef a b) (heval : f a = some v) : f b = some v := by
  cases h with
  | lessdef_refl => exact heval
  | lessdef_undef => rw [hundef] at heval; contradiction

private theorem pgts_binary_partial_aux {α : Type} (f : val → val → Option α)
    (hleft : ∀ v, f .Vundef v = none)
    (hright : ∀ v, f v .Vundef = none)
    {a a' b b' : val} {v : α}
    (ha : Val.lessdef a a') (hb : Val.lessdef b b')
    (heval : f a b = some v) : f a' b' = some v := by
  cases ha with
  | lessdef_undef => rw [hleft] at heval; contradiction
  | lessdef_refl =>
      cases hb with
      | lessdef_undef => rw [hright] at heval; contradiction
      | lessdef_refl => exact heval


private theorem pgts_condition_aux (cond : condition) (vl1 vl2 : List val)
    (b : Bool) (m1 m2 : mem) (hl : Val.lessdef_list vl1 vl2)
    (hext : Mem.extends m1 m2) (heval : eval_condition cond vl1 m1 = some b) :
    eval_condition cond vl2 m2 = some b :=
  eval_condition_lessdef cond vl1 vl2 b m1 m2 hl hext heval

private theorem pgts_addressing32_aux {F V : Type} (ge : Genv.t F V)
    (sp : val) (addr : addressing) (vl1 vl2 : List val) (v : val)
    (hl : Val.lessdef_list vl1 vl2) (heval : eval_addressing32 ge sp addr vl1 = some v) :
    ∃ v', eval_addressing32 ge sp addr vl2 = some v' ∧ Val.lessdef v v' := by
  obtain ⟨v', hev, hi⟩ := eval_addressing32_inj F F V V ge ge inject_id addr
    sp vl1 sp vl2 v
    (fun _ _ _ => (val_inject_id _ _).mpr (Val.lessdef_refl _))
    ((val_inject_id _ _).mpr (Val.lessdef_refl _))
    ((val_inject_list_lessdef _ _).mp hl) heval
  exact ⟨v', hev, (val_inject_id _ _).mp hi⟩

private theorem pgts_addressing64_aux {F V : Type} (ge : Genv.t F V)
    (sp : val) (addr : addressing) (vl1 vl2 : List val) (v : val)
    (hl : Val.lessdef_list vl1 vl2) (heval : eval_addressing64 ge sp addr vl1 = some v) :
    ∃ v', eval_addressing64 ge sp addr vl2 = some v' ∧ Val.lessdef v v' := by
  obtain ⟨v', hev, hi⟩ := eval_addressing64_inj F F V V ge ge inject_id addr
    sp vl1 sp vl2 v
    (fun _ _ _ => (val_inject_id _ _).mpr (Val.lessdef_refl _))
    ((val_inject_id _ _).mpr (Val.lessdef_refl _))
    ((val_inject_list_lessdef _ _).mp hl) heval
  exact ⟨v', hev, (val_inject_id _ _).mp hi⟩

set_option maxHeartbeats 2000000 in
private theorem pgts_operation_aux
    [binary64_certificate : BinaryNormalizeCertificate (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
    {F V : Type} (ge : Genv.t F V) (sp : val) (op : operation)
    (vl1 vl2 : List val) (v : val) (m1 m2 : mem)
    (hl : Val.lessdef_list vl1 vl2) (hext : Mem.extends m1 m2)
    (heval : eval_operation ge sp op vl1 m1 = some v) :
    ∃ v', eval_operation ge sp op vl2 m2 = some v' ∧ Val.lessdef v v' := by
  cases op with
  | Omove =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : v1 = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => v1) rfl h1
  | Ointconst n =>
      cases hl with
      | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_nil =>
          have hv : (.Vint n) = v := Option.some.inj heval
          subst v
          exact ⟨_, rfl, Val.lessdef_refl _⟩
  | Olongconst n =>
      cases hl with
      | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_nil =>
          have hv : (.Vlong n) = v := Option.some.inj heval
          subst v
          exact ⟨_, rfl, Val.lessdef_refl _⟩
  | Ofloatconst n =>
      cases hl with
      | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_nil =>
          have hv : (.Vfloat n) = v := Option.some.inj heval
          subst v
          exact ⟨_, rfl, Val.lessdef_refl _⟩
  | Osingleconst n =>
      cases hl with
      | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_nil =>
          have hv : (.Vsingle n) = v := Option.some.inj heval
          subst v
          exact ⟨_, rfl, Val.lessdef_refl _⟩
  | Oindirectsymbol id =>
      cases hl with
      | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_nil =>
          have hv : (Genv.symbol_address ge id Ptrofs.zero) = v := Option.some.inj heval
          subst v
          exact ⟨_, rfl, Val.lessdef_refl _⟩
  | Ocast8signed =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.sign_ext (ZArith.BinInt.Z.of_nat 8) v1) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.sign_ext (ZArith.BinInt.Z.of_nat 8) v1)) rfl h1
  | Ocast8unsigned =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.zero_ext (ZArith.BinInt.Z.of_nat 8) v1) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.zero_ext (ZArith.BinInt.Z.of_nat 8) v1)) rfl h1
  | Ocast16signed =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.sign_ext (ZArith.BinInt.Z.of_nat 16) v1) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.sign_ext (ZArith.BinInt.Z.of_nat 16) v1)) rfl h1
  | Ocast16unsigned =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.zero_ext (ZArith.BinInt.Z.of_nat 16) v1) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.zero_ext (ZArith.BinInt.Z.of_nat 16) v1)) rfl h1
  | Oneg =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.neg v1) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.neg v1)) rfl h1
  | Osub =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (Val.sub v1 v2) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (Val.sub v1 v2))
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2
  | Omul =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (Val.mul v1 v2) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (Val.mul v1 v2))
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2
  | Omulimm n =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.mul v1 (.Vint n)) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.mul v1 (.Vint n))) rfl h1
  | Omulhs =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (Val.mulhs v1 v2) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (Val.mulhs v1 v2))
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2
  | Omulhu =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (Val.mulhu v1 v2) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (Val.mulhu v1 v2))
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2
  | Odiv =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  refine ⟨v, ?_, Val.lessdef_refl _⟩
                  exact pgts_binary_partial_aux (fun v1 v2 => Val.divs v1 v2)
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2 heval
  | Odivu =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  refine ⟨v, ?_, Val.lessdef_refl _⟩
                  exact pgts_binary_partial_aux (fun v1 v2 => Val.divu v1 v2)
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2 heval
  | Omod =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  refine ⟨v, ?_, Val.lessdef_refl _⟩
                  exact pgts_binary_partial_aux (fun v1 v2 => Val.mods v1 v2)
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2 heval
  | Omodu =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  refine ⟨v, ?_, Val.lessdef_refl _⟩
                  exact pgts_binary_partial_aux (fun v1 v2 => Val.modu v1 v2)
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2 heval
  | Oand =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (Val.and v1 v2) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (Val.and v1 v2))
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2
  | Oandimm n =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.and v1 (.Vint n)) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.and v1 (.Vint n))) rfl h1
  | Oor =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (Val.or v1 v2) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (Val.or v1 v2))
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2
  | Oorimm n =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.or v1 (.Vint n)) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.or v1 (.Vint n))) rfl h1
  | Oxor =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (Val.xor v1 v2) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (Val.xor v1 v2))
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2
  | Oxorimm n =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.xor v1 (.Vint n)) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.xor v1 (.Vint n))) rfl h1
  | Onot =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.notint v1) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.notint v1)) rfl h1
  | Oshl =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (Val.shl v1 v2) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (Val.shl v1 v2))
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2
  | Oshlimm n =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.shl v1 (.Vint n)) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.shl v1 (.Vint n))) rfl h1
  | Oshr =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (Val.shr v1 v2) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (Val.shr v1 v2))
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2
  | Oshrimm n =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.shr v1 (.Vint n)) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.shr v1 (.Vint n))) rfl h1
  | Oshrximm n =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              refine ⟨v, ?_, Val.lessdef_refl _⟩
              exact pgts_unary_partial_aux (fun v1 => Val.shrx v1 (.Vint n)) rfl h1 heval
  | Oshru =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (Val.shru v1 v2) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (Val.shru v1 v2))
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2
  | Oshruimm n =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.shru v1 (.Vint n)) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.shru v1 (.Vint n))) rfl h1
  | Ororimm n =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.ror v1 (.Vint n)) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.ror v1 (.Vint n))) rfl h1
  | Oshldimm n =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (Val.or (Val.shl v1 (.Vint n)) (Val.shru v2 (.Vint (CompCert4Lean.Lib.Integers.Int.sub CompCert4Lean.Lib.Integers.Int.iwordsize n)))) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (Val.or (Val.shl v1 (.Vint n)) (Val.shru v2 (.Vint (CompCert4Lean.Lib.Integers.Int.sub CompCert4Lean.Lib.Integers.Int.iwordsize n)))))
                    (by intro x; cases x <;> rfl)
                    (by intro x; cases x <;> simp [Val.shl, Val.shru, Val.or] <;> split <;> rfl) h1 h2
  | Olea addr =>
      exact pgts_addressing32_aux ge sp addr vl1 vl2 v hl heval
  | Omakelong =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (Val.longofwords v1 v2) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (Val.longofwords v1 v2))
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2
  | Olowlong =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.loword v1) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.loword v1)) rfl h1
  | Ohighlong =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.hiword v1) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.hiword v1)) rfl h1
  | Ocast32signed =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.longofint v1) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.longofint v1)) rfl h1
  | Ocast32unsigned =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.longofintu v1) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.longofintu v1)) rfl h1
  | Onegl =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.negl v1) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.negl v1)) rfl h1
  | Oaddlimm n =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.addl v1 (.Vlong n)) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.addl v1 (.Vlong n))) rfl h1
  | Osubl =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (Val.subl v1 v2) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (Val.subl v1 v2))
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2
  | Omull =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (Val.mull v1 v2) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (Val.mull v1 v2))
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2
  | Omullimm n =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.mull v1 (.Vlong n)) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.mull v1 (.Vlong n))) rfl h1
  | Omullhs =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (Val.mullhs v1 v2) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (Val.mullhs v1 v2))
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2
  | Omullhu =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (Val.mullhu v1 v2) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (Val.mullhu v1 v2))
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2
  | Odivl =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  refine ⟨v, ?_, Val.lessdef_refl _⟩
                  exact pgts_binary_partial_aux (fun v1 v2 => Val.divls v1 v2)
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2 heval
  | Odivlu =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  refine ⟨v, ?_, Val.lessdef_refl _⟩
                  exact pgts_binary_partial_aux (fun v1 v2 => Val.divlu v1 v2)
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2 heval
  | Omodl =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  refine ⟨v, ?_, Val.lessdef_refl _⟩
                  exact pgts_binary_partial_aux (fun v1 v2 => Val.modls v1 v2)
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2 heval
  | Omodlu =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  refine ⟨v, ?_, Val.lessdef_refl _⟩
                  exact pgts_binary_partial_aux (fun v1 v2 => Val.modlu v1 v2)
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2 heval
  | Oandl =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (Val.andl v1 v2) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (Val.andl v1 v2))
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2
  | Oandlimm n =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.andl v1 (.Vlong n)) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.andl v1 (.Vlong n))) rfl h1
  | Oorl =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (Val.orl v1 v2) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (Val.orl v1 v2))
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2
  | Oorlimm n =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.orl v1 (.Vlong n)) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.orl v1 (.Vlong n))) rfl h1
  | Oxorl =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (Val.xorl v1 v2) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (Val.xorl v1 v2))
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2
  | Oxorlimm n =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.xorl v1 (.Vlong n)) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.xorl v1 (.Vlong n))) rfl h1
  | Onotl =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.notl v1) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.notl v1)) rfl h1
  | Oshll =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (Val.shll v1 v2) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (Val.shll v1 v2))
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2
  | Oshllimm n =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.shll v1 (.Vint n)) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.shll v1 (.Vint n))) rfl h1
  | Oshrl =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (Val.shrl v1 v2) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (Val.shrl v1 v2))
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2
  | Oshrlimm n =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.shrl v1 (.Vint n)) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.shrl v1 (.Vint n))) rfl h1
  | Oshrxlimm n =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              refine ⟨v, ?_, Val.lessdef_refl _⟩
              exact pgts_unary_partial_aux (fun v1 => Val.shrxl v1 (.Vint n)) rfl h1 heval
  | Oshrlu =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (Val.shrlu v1 v2) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (Val.shrlu v1 v2))
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2
  | Oshrluimm n =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.shrlu v1 (.Vint n)) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.shrlu v1 (.Vint n))) rfl h1
  | Ororlimm n =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.rorl v1 (.Vint n)) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.rorl v1 (.Vint n))) rfl h1
  | Oleal addr =>
      exact pgts_addressing64_aux ge sp addr vl1 vl2 v hl heval
  | Onegf =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.negf v1) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.negf v1)) rfl h1
  | Oabsf =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.absf v1) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.absf v1)) rfl h1
  | Oaddf =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (Val.addf v1 v2) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (Val.addf v1 v2))
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2
  | Osubf =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (Val.subf v1 v2) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (Val.subf v1 v2))
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2
  | Omulf =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (Val.mulf v1 v2) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (Val.mulf v1 v2))
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2
  | Odivf =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (Val.divf v1 v2) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (Val.divf v1 v2))
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2
  | Omaxf =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (maxf v1 v2) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (maxf v1 v2))
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2
  | Ominf =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (minf v1 v2) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (minf v1 v2))
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2
  | Onegfs =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.negfs v1) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.negfs v1)) rfl h1
  | Oabsfs =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.absfs v1) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.absfs v1)) rfl h1
  | Oaddfs =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (Val.addfs v1 v2) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (Val.addfs v1 v2))
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2
  | Osubfs =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (Val.subfs v1 v2) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (Val.subfs v1 v2))
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2
  | Omulfs =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (Val.mulfs v1 v2) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (Val.mulfs v1 v2))
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2
  | Odivfs =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              cases ht2 with
              | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
              | lessdef_list_nil =>
                  have hv : (Val.divfs v1 v2) = v := Option.some.inj heval
                  subst v
                  refine ⟨_, rfl, ?_⟩
                  exact pgts_binary_total_aux (fun v1 v2 => (Val.divfs v1 v2))
                    (by intro x; cases x <;> rfl) (by intro x; cases x <;> rfl) h1 h2
  | Osingleoffloat =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.singleoffloat v1) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.singleoffloat v1)) rfl h1
  | Ofloatofsingle =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              have hv : (Val.floatofsingle v1) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              exact pgts_unary_total_aux (fun v1 => (Val.floatofsingle v1)) rfl h1
  | Ointoffloat =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              refine ⟨v, ?_, Val.lessdef_refl _⟩
              exact pgts_unary_partial_aux (fun v1 => Val.intoffloat v1) rfl h1 heval
  | Ofloatofint =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              refine ⟨v, ?_, Val.lessdef_refl _⟩
              exact pgts_unary_partial_aux (fun v1 => Val.floatofint (binary64_certificate := binary64_certificate) v1) rfl h1 heval
  | Ointofsingle =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              refine ⟨v, ?_, Val.lessdef_refl _⟩
              exact pgts_unary_partial_aux (fun v1 => Val.intofsingle v1) rfl h1 heval
  | Osingleofint =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              refine ⟨v, ?_, Val.lessdef_refl _⟩
              exact pgts_unary_partial_aux (fun v1 => Val.singleofint (binary32_certificate := binary32_certificate) v1) rfl h1 heval
  | Olongoffloat =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              refine ⟨v, ?_, Val.lessdef_refl _⟩
              exact pgts_unary_partial_aux (fun v1 => Val.longoffloat v1) rfl h1 heval
  | Ofloatoflong =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              refine ⟨v, ?_, Val.lessdef_refl _⟩
              exact pgts_unary_partial_aux (fun v1 => Val.floatoflong (binary64_certificate := binary64_certificate) v1) rfl h1 heval
  | Olongofsingle =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              refine ⟨v, ?_, Val.lessdef_refl _⟩
              exact pgts_unary_partial_aux (fun v1 => Val.longofsingle v1) rfl h1 heval
  | Osingleoflong =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_cons => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_nil =>
              refine ⟨v, ?_, Val.lessdef_refl _⟩
              exact pgts_unary_partial_aux (fun v1 => Val.singleoflong (binary32_certificate := binary32_certificate) v1) rfl h1 heval
  | Ocmp c =>
      have hv : (Val.of_optbool (eval_condition c vl1 m1)) = v := Option.some.inj heval
      subst v
      refine ⟨_, rfl, ?_⟩
      exact Val.of_optbool_lessdef _ _ (fun b hb =>
        pgts_condition_aux c vl1 vl2 b m1 m2 hl hext hb)
  | Osel c ty =>
      cases hl with
      | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
      | lessdef_list_cons v1 v1' l1 l1' h1 ht1 =>
          cases ht1 with
          | lessdef_list_nil => have hn : (none : Option val) = some v := heval; cases hn
          | lessdef_list_cons v2 v2' l2 l2' h2 ht2 =>
              have hv : (Val.select (eval_condition c l2 m1) v1 v2 ty) = v := Option.some.inj heval
              subst v
              refine ⟨_, rfl, ?_⟩
              cases hc : eval_condition c l2 m1 with
              | none => simp only [Val.select, hc]; exact Val.lessdef_undef _
              | some b =>
                  have hc' := pgts_condition_aux c l2 l2' b m1 m2 ht2 hext hc
                  simp only [Val.select, hc, hc']
                  apply Val.normalize_lessdef
                  cases b
                  · exact h2
                  · exact h1

private theorem pgts_loadv_extends : Mem.loadv_extendsStatement := by
  intro chunk m1 m2 addr1 addr2 v hext hl ha
  cases ha with
  | lessdef_undef => cases hl
  | lessdef_refl =>
      cases addr1 <;> try cases hl
      exact Mem.load_extends _ _ _ _ _ _ hext hl

private theorem pgts_storev_extends : Mem.storev_extendsStatement := by
  intro chunk m1 m2 addr1 v1 n1 addr2 v2 hext hs ha hv
  cases ha with
  | lessdef_undef => cases hs
  | lessdef_refl =>
      cases addr1 <;> try cases hs
      exact pgts_store_extends _ _ _ _ _ _ _ _ hext hs hv

private theorem pgts_eval_builtin_arg : eval_builtin_arg_lessdefStatement := by
  intro A ge e1 e2 sp m1 m2 he hext a v h
  induction h with
  | eval_BA x => exact ⟨e2 x, eval_BA x, he x⟩
  | eval_BA_int n => exact ⟨Vint n, eval_BA_int n, Val.lessdef_refl _⟩
  | eval_BA_long n => exact ⟨Vlong n, eval_BA_long n, Val.lessdef_refl _⟩
  | eval_BA_float n => exact ⟨Vfloat n, eval_BA_float n, Val.lessdef_refl _⟩
  | eval_BA_single n => exact ⟨Vsingle n, eval_BA_single n, Val.lessdef_refl _⟩
  | eval_BA_loadstack chunk ofs v hl =>
      obtain ⟨v', hl', hv⟩ := pgts_loadv_extends _ _ _ _ _ _ hext hl (Val.lessdef_refl _)
      exact ⟨v', eval_BA_loadstack _ _ _ hl', hv⟩
  | eval_BA_addrstack ofs => exact ⟨_, eval_BA_addrstack _, Val.lessdef_refl _⟩
  | eval_BA_loadglobal chunk id ofs v hl =>
      obtain ⟨v', hl', hv⟩ := pgts_loadv_extends _ _ _ _ _ _ hext hl (Val.lessdef_refl _)
      exact ⟨v', eval_BA_loadglobal _ _ _ _ hl', hv⟩
  | eval_BA_addrglobal id ofs => exact ⟨_, eval_BA_addrglobal _ _, Val.lessdef_refl _⟩
  | eval_BA_splitlong hi lo vhi vlo hhi hlo ihi ihlo =>
      obtain ⟨vhi', hhi', hdhi⟩ := ihi
      obtain ⟨vlo', hlo', hdlo⟩ := ihlo
      exact ⟨_, eval_BA_splitlong _ _ _ _ hhi' hlo',
        Val.longofwords_lessdef _ _ _ _ hdhi hdlo⟩
  | eval_BA_addptr a1 a2 v1 v2 h1 h2 ih1 ih2 =>
      obtain ⟨v1', h1', hd1⟩ := ih1
      obtain ⟨v2', h2', hd2⟩ := ih2
      exact ⟨_, eval_BA_addptr _ _ _ _ h1' h2', Val.addl_lessdef _ _ _ _ hd1 hd2⟩

private theorem pgts_eval_builtin_args : eval_builtin_args_lessdefStatement := by
  intro A ge e1 e2 sp m1 m2 he hext al vl h
  induction h with
  | nil => exact ⟨[], .nil _, Val.lessdef_list_nil⟩
  | cons a v hhead htail ih =>
      obtain ⟨v', hv', hd⟩ := pgts_eval_builtin_arg A ge e1 e2 sp m1 m2 he hext a v hhead
      obtain ⟨vl', hvl', hdl⟩ := ih
      exact ⟨v' :: vl', .cons _ _ hv' hvl', Val.lessdef_list_cons _ _ _ _ hd hdl⟩

private theorem pgts_call_symbols
    [binary64_certificate : BinaryNormalizeCertificate (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
    (xi : ExternalCalls) (ef : external_function) : external_call_symbols_preserved xi ef := by
  intro ge1 ge2 args m t v n heq hc
  cases ef with
  | EF_external name sg =>
      exact (external_functions_properties xi name sg).ec_symbols_preserved _ _ _ _ _ _ _ heq hc
  | EF_inline_asm text sg clobbers =>
      exact (inline_assembly_properties xi text sg).ec_symbols_preserved _ _ _ _ _ _ _ heq hc
  | EF_builtin name sg | EF_runtime name sg =>
      change builtin_or_external_sem xi name sg ge1 args m t v n at hc
      change builtin_or_external_sem xi name sg ge2 args m t v n
      unfold builtin_or_external_sem at hc ⊢
      cases hl : CompCert4Lean.Common.Builtins.lookup_builtin_function name sg with
      | none =>
          rw [hl] at hc
          exact (external_functions_properties xi name sg).ec_symbols_preserved _ _ _ _ _ _ _ heq hc
      | some bf =>
          rw [hl] at hc
          cases hc
          constructor
          assumption
  | EF_vload chunk =>
      cases hc with
      | volatile_load_sem_intro b ofs m t v hl =>
          exact volatile_load_sem_intro _ _ _ _ _
            (volatile_load_preserved _ _ _ _ _ _ _ _ heq hl)
  | EF_vstore chunk =>
      cases hc with
      | volatile_store_sem_intro b ofs m v t n hs =>
          exact volatile_store_sem_intro _ _ _ _ _ _
            (volatile_store_preserved _ _ _ _ _ _ _ _ _ heq hs)
  | EF_malloc => cases hc; constructor <;> assumption
  | EF_free => cases hc <;> constructor <;> assumption
  | EF_memcpy sz al => cases hc; constructor <;> assumption
  | EF_annot kind text targs =>
      cases hc with
      | extcall_annot_sem_intro evs hm =>
          exact extcall_annot_sem_intro _ _ _
            (eventval_list_match_preserved _ _ heq.2.1 heq.1 _ _ _ hm)
  | EF_annot_val kind text targ =>
      cases hc with
      | extcall_annot_val_sem_intro v m ev hm =>
          exact extcall_annot_val_sem_intro _ _ _
            (eventval_match_preserved _ _ heq.2.1 heq.1 _ _ _ hm)
  | EF_debug kind text targs => cases hc; constructor

set_option maxHeartbeats 1000000 in
theorem tunnel_step_correct
    [binary64_certificate : BinaryNormalizeCertificate (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)] :
    tunnel_step_correctStatement := by
  intro cfg xi prog tprog TRANSL st1 t st2 STEP st1' MS
  cases STEP with
  | exec_start_block s f sp pc rs m bb CODE =>
      cases MS with
      | intro _ _ _ _ _ _ ts tls tm STK LS MEM =>
          have DEFAULT : branch_target f pc = pc →
              ∃ st2', step cfg xi (Genv.globalenv tprog)
                (State ts (tunnel_function f) sp (branch_target f pc) tls tm) E0 st2' ∧
                match_states (Block s f sp bb rs m) st2' := by
            intro SAME
            refine ⟨_, ?_, match_states.block s f sp bb rs m ts tls tm STK LS MEM⟩
            apply step.exec_start_block
            change PTree.get (branch_target f pc)
              (PTree.map1 (tunnel_block (record_gotos f)) f.fn_code) = _
            rw [SAME]
            exact (PTree.gmap1 (tunnel_block (record_gotos f)) pc f.fn_code).trans
              (by rw [CODE]; rfl)
          have G := record_gotos_correct f pc
          rw [CODE] at G
          cases bb with
          | nil => exact Or.inl (DEFAULT G)
          | cons i bb =>
              cases i with
              | Lbranch succ =>
                  rcases G with SAME | ⟨TARGET, LT⟩
                  · exact Or.inl (DEFAULT SAME)
                  · apply Or.inr
                    refine ⟨?_, rfl, ?_⟩
                    · change count_gotos f succ * 2 + 1 < count_gotos f pc * 2
                      omega
                    · rw [TARGET]
                      exact match_states.interm_branch s f sp succ bb rs m ts tls tm STK LS MEM
              | Lcond cond args pc1 pc2 =>
                  rcases G with SAME | ⟨T1, T2, LT1, LT2⟩
                  · exact Or.inl (DEFAULT SAME)
                  · apply Or.inr
                    refine ⟨?_, rfl, ?_⟩
                    · change Nat.max (count_gotos f pc1) (count_gotos f pc2) * 2 + 1 <
                        count_gotos f pc * 2
                      simp only [Nat.max_def]
                      split <;> omega
                    · rw [T1]
                      exact match_states.interm_cond s f sp cond args pc1 pc2 bb rs m
                        ts tls tm STK LS MEM (T1.symm.trans T2)
              | _ => exact Or.inl (DEFAULT G)
  | exec_Lgetstack s f sp sl ofs ty dst bb rs m rs' RS =>
      subst rs'
      cases MS with
      | block _ _ _ _ _ _ ts tls tm STK LS MEM =>
          exact Or.inl ⟨_, step.exec_Lgetstack ts (tunnel_function f) sp sl ofs ty dst
            (tunneled_block f bb) tls tm _ rfl,
            match_states.block _ _ _ _ _ _ _ _ _ STK
              (locmap_set_lessdef _ _ _ _ _
                (locmap_undef_regs_lessdef _ _ _ LS) (LS _)) MEM⟩
  | exec_Lsetstack s f sp src sl ofs ty bb rs m rs' RS =>
      subst rs'
      cases MS with
      | block _ _ _ _ _ _ ts tls tm STK LS MEM =>
          exact Or.inl ⟨_, step.exec_Lsetstack ts (tunnel_function f) sp src sl ofs ty
            (tunneled_block f bb) tls tm _ rfl,
            match_states.block _ _ _ _ _ _ _ _ _ STK
              (locmap_set_lessdef _ _ _ _ _
                (locmap_undef_regs_lessdef _ _ _ LS) (LS _)) MEM⟩
  | exec_Lop s f sp op args res bb rs m v rs' EV RS =>
      subst rs'
      cases MS with
      | block _ _ _ _ _ _ ts tls tm STK LS MEM =>
          obtain ⟨tv, TEV, LD⟩ := pgts_operation_aux (Genv.globalenv prog) sp op
            (reglist rs args) (reglist tls args) v m tm (reglist_lessdef _ _ _ LS) MEM EV
          have TEV' : eval_operation (Genv.globalenv tprog) sp op (reglist tls args) tm = some tv := by
            rw [eval_operation_preserved _ _ _ _ (Genv.globalenv prog) (Genv.globalenv tprog)
              (symbols_preserved prog tprog TRANSL)]
            exact TEV
          exact Or.inl ⟨_, step.exec_Lop ts (tunnel_function f) sp op args res
            (tunneled_block f bb) tls tm tv _ TEV' rfl,
            match_states.block _ _ _ _ _ _ _ _ _ STK
              (locmap_set_lessdef _ _ _ _ _ (locmap_undef_regs_lessdef _ _ _ LS) LD) MEM⟩
  | exec_Lload s f sp chunk addr args dst bb rs m a v rs' EA LOAD RS =>
      subst rs'
      cases MS with
      | block _ _ _ _ _ _ ts tls tm STK LS MEM =>
          obtain ⟨ta, TEA, LDA⟩ := eval_addressing_lessdef _ _ (Genv.globalenv prog)
            sp addr _ _ a (reglist_lessdef _ _ _ LS) EA
          obtain ⟨tv, TLOAD, LDV⟩ := pgts_loadv_extends _ _ _ _ _ _ MEM LOAD LDA
          have TEA' : eval_addressing (Genv.globalenv tprog) sp addr (reglist tls args) = some ta := by
            rw [eval_addressing_preserved _ _ _ _ (Genv.globalenv prog) (Genv.globalenv tprog)
              (symbols_preserved prog tprog TRANSL)]
            exact TEA
          exact Or.inl ⟨_, step.exec_Lload ts (tunnel_function f) sp chunk addr args dst
            (tunneled_block f bb) tls tm ta tv _ TEA' TLOAD rfl,
            match_states.block _ _ _ _ _ _ _ _ _ STK
              (locmap_set_lessdef _ _ _ _ _ (locmap_undef_regs_lessdef _ _ _ LS) LDV) MEM⟩
  | exec_Lstore s f sp chunk addr args src bb rs m a rs' m' EA STORE RS =>
      subst rs'
      cases MS with
      | block _ _ _ _ _ _ ts tls tm STK LS MEM =>
          obtain ⟨ta, TEA, LDA⟩ := eval_addressing_lessdef _ _ (Genv.globalenv prog)
            sp addr _ _ a (reglist_lessdef _ _ _ LS) EA
          obtain ⟨tm', TSTORE, MEM'⟩ := pgts_storev_extends _ _ _ _ _ _ _ _ MEM STORE LDA (LS _)
          have TEA' : eval_addressing (Genv.globalenv tprog) sp addr (reglist tls args) = some ta := by
            rw [eval_addressing_preserved _ _ _ _ (Genv.globalenv prog) (Genv.globalenv tprog)
              (symbols_preserved prog tprog TRANSL)]
            exact TEA
          exact Or.inl ⟨_, step.exec_Lstore ts (tunnel_function f) sp chunk addr args src
            (tunneled_block f bb) tls tm ta _ tm' TEA' TSTORE rfl,
            match_states.block _ _ _ _ _ _ _ _ _ STK
              (locmap_undef_regs_lessdef _ _ _ LS) MEM'⟩
  | exec_Lcall s f sp sg ros bb rs m fd FIND SIG =>
      cases MS with
      | block _ _ _ _ _ _ ts tls tm STK LS MEM =>
          exact Or.inl ⟨_, step.exec_Lcall ts (tunnel_function f) sp sg ros
            (tunneled_block f bb) tls tm (tunnel_fundef fd)
            (find_function_translated prog tprog TRANSL ros rs tls fd LS FIND)
            ((sig_preserved fd).trans SIG),
            match_states.call _ _ _ _ _ _ _
              (.cons _ _ (match_stackframes.intro f sp rs bb tls LS) STK) LS MEM⟩
  | exec_Ltailcall s f stk sg ros bb rs m fd rs' m' RS FIND SIG FREE =>
      subst rs'
      cases MS with
      | block _ _ _ _ _ _ ts tls tm STK LS MEM =>
          obtain ⟨tm', TFREE, MEM'⟩ := pgts_free_extends _ _ _ _ _ _ MEM FREE
          have LSR := return_regs_lessdef cfg _ _ _ _ (match_parent_locset _ _ STK) LS
          exact Or.inl ⟨_, step.exec_Ltailcall ts (tunnel_function f) stk sg ros
            (tunneled_block f bb) tls tm (tunnel_fundef fd) _ tm' rfl
            (find_function_translated prog tprog TRANSL ros _ _ fd LSR FIND)
            ((sig_preserved fd).trans SIG) TFREE,
            match_states.call _ _ _ _ _ _ _ STK LSR MEM'⟩
  | exec_Lbuiltin s f sp ef args res bb rs m vargs t vres rs' m' ARGS CALL RS =>
      subst rs'
      cases MS with
      | block _ _ _ _ _ _ ts tls tm STK LS MEM =>
          obtain ⟨tvargs, TARGS, LDA⟩ := pgts_eval_builtin_args _ _ _ _ _ _ _ LS MEM _ _ ARGS
          obtain ⟨tvres, tm', TCALL, LDV, MEM'⟩ :=
            pgts_call_extends xi ef _ _ _ _ _ _ _ _ CALL MEM LDA
          have TARGS' := eval_builtin_args_preserved _ _ _ _ _ (Genv.globalenv prog)
            (Genv.globalenv tprog) tls sp tm (symbols_preserved prog tprog TRANSL) _ _ TARGS
          have TCALL' := pgts_call_symbols xi ef _ _ _ _ _ _ _
            (senv_preserved prog tprog TRANSL) TCALL
          exact Or.inl ⟨_, step.exec_Lbuiltin ts (tunnel_function f) sp ef args res
            (tunneled_block f bb) tls tm tvargs t tvres _ tm' TARGS' TCALL' rfl,
            match_states.block _ _ _ _ _ _ _ _ _ STK
              (locmap_setres_lessdef _ _ _ _ _ (locmap_undef_regs_lessdef _ _ _ LS) LDV) MEM'⟩
  | exec_Lbranch s f sp pc bb rs m =>
      cases MS with
      | block _ _ _ _ _ _ ts tls tm STK LS MEM =>
          exact Or.inl ⟨_, step.exec_Lbranch ts (tunnel_function f) sp (branch_target f pc)
            (tunneled_block f bb) tls tm,
            match_states.intro _ _ _ _ _ _ _ _ _ STK LS MEM⟩
      | interm_branch _ _ _ _ _ _ _ ts tls tm STK LS MEM =>
          exact Or.inr ⟨by simp only [measure]; omega, rfl,
            match_states.intro _ _ _ _ _ _ _ _ _ STK LS MEM⟩
  | exec_Lcond s f sp cond args pc1 pc2 bb rs b pc rs' m EV PC RS =>
      subst pc rs'
      cases MS with
      | block _ _ _ _ _ _ ts tls tm STK LS MEM =>
          have TB : tunneled_block f (Lcond cond args pc1 pc2 :: bb) =
              (match peq (branch_target f pc1) (branch_target f pc2) with
                | .left _ => Lbranch (branch_target f pc1)
                | .right _ => Lcond cond args (branch_target f pc1) (branch_target f pc2)) ::
              tunneled_block f bb := by
            simp [tunneled_block, tunnel_block, List.map, tunnel_instr, branch_target]
            cases h : peq (U.repr (record_gotos f) pc1) (U.repr (record_gotos f) pc2) <;> rfl
          rw [TB]
          cases EQ : peq (branch_target f pc1) (branch_target f pc2) with
          | left SAME =>
              apply Or.inl
              refine ⟨_, step.exec_Lbranch ts (tunnel_function f) sp (branch_target f pc1)
                (tunneled_block f bb) tls tm, ?_⟩
              have TARGET : branch_target f pc1 = branch_target f (if b then pc1 else pc2) := by
                cases b <;> simp [SAME]
              rw [TARGET]
              exact match_states.intro _ _ _ _ _ _ _ _ _ STK
                (locmap_undef_regs_lessdef_1 _ _ _ LS) MEM
          | right DIFF =>
              have TEV := eval_condition_lessdef cond _ _ b m tm
                (reglist_lessdef _ _ _ LS) MEM EV
              apply Or.inl
              refine ⟨_, step.exec_Lcond ts (tunnel_function f) sp cond args
                (branch_target f pc1) (branch_target f pc2) (tunneled_block f bb) tls b
                (if b then branch_target f pc1 else branch_target f pc2) _ tm TEV rfl rfl, ?_⟩
              cases b <;> exact match_states.intro _ _ _ _ _ _ _ _ _ STK
                (locmap_undef_regs_lessdef _ _ _ LS) MEM
      | interm_cond _ _ _ _ _ _ _ _ _ _ ts tls tm STK LS MEM SAME =>
          apply Or.inr
          refine ⟨?_, rfl, ?_⟩
          · change count_gotos f (if b then pc1 else pc2) * 2 <
              _root_.Nat.max (count_gotos f pc1) (count_gotos f pc2) * 2 + 1
            have LE1 := _root_.Nat.le_max_left (count_gotos f pc1) (count_gotos f pc2)
            have LE2 := _root_.Nat.le_max_right (count_gotos f pc1) (count_gotos f pc2)
            cases b with
            | false =>
                have h := Nat.le_max_right (count_gotos f pc1) (count_gotos f pc2)
                have h2 := Nat.mul_le_mul_right 2 h
                exact Nat.lt_succ_of_le h2
            | true =>
                have h := Nat.le_max_left (count_gotos f pc1) (count_gotos f pc2)
                have h2 := Nat.mul_le_mul_right 2 h
                exact Nat.lt_succ_of_le h2
          · have TARGET : branch_target f pc1 = branch_target f (if b then pc1 else pc2) := by
              cases b <;> simp [SAME]
            rw [TARGET]
            exact match_states.intro _ _ _ _ _ _ _ _ _ STK
              (locmap_undef_regs_lessdef_1 _ _ _ LS) MEM
  | exec_Ljumptable s f sp arg tbl bb rs m n pc rs' ARG NTH RS =>
      subst rs'
      cases MS with
      | block _ _ _ _ _ _ ts tls tm STK LS MEM =>
          have TARG : tls (R arg) = Vint n := by
            have LD := LS (R arg)
            rw [ARG] at LD
            generalize TV : tls (R arg) = v at LD
            cases LD
            rfl
          have TNTH : list_nth_z (tbl.map (branch_target f)) (Int.unsigned n) = some (branch_target f pc) := by
            rw [list_nth_z_map, NTH]
            rfl
          exact Or.inl ⟨_, step.exec_Ljumptable ts (tunnel_function f) sp arg
            (tbl.map (branch_target f)) (tunneled_block f bb) tls tm n
            (branch_target f pc) _ TARG TNTH rfl,
            match_states.intro _ _ _ _ _ _ _ _ _ STK (locmap_undef_regs_lessdef _ _ _ LS) MEM⟩
  | exec_Lreturn s f stk bb rs m m' FREE =>
      cases MS with
      | block _ _ _ _ _ _ ts tls tm STK LS MEM =>
          obtain ⟨tm', TFREE, MEM'⟩ := pgts_free_extends _ _ _ _ _ _ MEM FREE
          exact Or.inl ⟨_, step.exec_Lreturn ts (tunnel_function f) stk (tunneled_block f bb)
            tls tm tm' TFREE,
            match_states.return _ _ _ _ _ _ STK
              (return_regs_lessdef cfg _ _ _ _ (match_parent_locset _ _ STK) LS) MEM'⟩
  | exec_function_internal s f rs m m' stk rs' ALLOC RS =>
      subst rs'
      cases MS with
      | call _ _ _ _ ts tls tm STK LS MEM =>
          obtain ⟨tm', TALLOC, MEM'⟩ := pgts_alloc_extends m tm _ _ m' stk MEM ALLOC
          exact Or.inl ⟨_, step.exec_function_internal ts (tunnel_function f) tls tm tm' stk _ TALLOC rfl,
            match_states.intro _ _ _ _ _ _ _ _ _ STK
              (locmap_undef_regs_lessdef _ _ _ (call_regs_lessdef _ _ LS)) MEM'⟩
  | exec_function_external s ef t args res rs m rs' m' ARGS CALL RS =>
      subst args rs'
      cases MS with
      | call _ _ _ _ ts tls tm STK LS MEM =>
          obtain ⟨tvres, tm', TCALL, LDV, MEM'⟩ :=
            pgts_call_extends xi ef _ _ _ _ _ _ _ _ CALL MEM
              (locmap_getpairs_lessdef _ _ _ LS)
          have TCALL' := pgts_call_symbols xi ef _ _ _ _ _ _ _
            (senv_preserved prog tprog TRANSL) TCALL
          exact Or.inl ⟨_, step.exec_function_external ts ef t _ tvres tls tm _ tm' rfl TCALL' rfl,
            match_states.return _ _ _ _ _ _ STK
              (locmap_setpair_lessdef _ _ _ _ _ (locmap_undef_caller_save_regs_lessdef _ _ _ LS) LDV) MEM'⟩
  | exec_return f sp rs1 bb s rs m =>
      cases MS with
      | «return» _ _ _ ts tls tm STK LS MEM =>
          cases STK with
          | cons sf tsf HSF STK =>
              cases HSF with
              | intro _ _ _ _ tls1 LS1 =>
                  exact Or.inl ⟨_, step.exec_return (tunnel_function f) sp tls1
                    (tunneled_block f bb) _ tls tm,
                    match_states.block _ _ _ _ _ _ _ _ _ STK LS MEM⟩

end CompCert4Lean.Backend.Tunnelingproof

namespace CompCert4Lean.Backend.Tunnelingproof

open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Flocq.IEEE754.Binary (BinaryNormalizeCertificate)
open CompCert4Lean.Backend.Tunneling
open CompCert4Lean.Backend.LTL
open CompCert4Lean.Common.Smallstep

theorem transf_program_correct
    [binary64_certificate : BinaryNormalizeCertificate
      (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
    [binary32_certificate : BinaryNormalizeCertificate
      (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)] :
    transf_program_correctStatement := by
  intro cfg xi prog tprog TRANSL
  refine CompCert4Lean.Common.Smallstep.forward_simulation_opt
    (L1 := semantics (binary64_certificate := binary64_certificate)
      (binary32_certificate := binary32_certificate) cfg xi prog)
    (L2 := semantics (binary64_certificate := binary64_certificate)
      (binary32_certificate := binary32_certificate) cfg xi tprog)
    ?_ match_states ?_ ?_ measure ?_
  · intro id
    exact (senv_preserved prog tprog TRANSL).2.1 id
  · intro s1 hinit
    exact transf_initial_states prog tprog TRANSL s1 hinit
  · intro s1 s2 r hmatch hfinal
    exact transf_final_states s1 s2 r hmatch hfinal
  · exact tunnel_step_correct cfg xi prog tprog TRANSL

end CompCert4Lean.Backend.Tunnelingproof
