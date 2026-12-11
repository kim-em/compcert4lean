import CompCert4Lean.Driver.Compiler

/-!
# Clight-to-Asm semantic preservation

The driver theorem `transf_c_program_correct` relates the Csem semantics of a
CompCert C program to its compiled Asm.  This module states the same guarantee
for the Clight program produced by `SimplLocals` (the `semantics2` view of
Clight).  `transf_clight2_program` (in `Driver.Compiler`) is the pipeline from
Cshmgen onward, and `transf_c_program_clight_correct` gives a backward
simulation from `Clight.semantics2` of the `SimplLocals` output to the Asm
produced by `transf_c_program`.

Unlike `transf_c_program_correct`, these statements need no linking
certificates.  The backward simulation comes from the forward simulation
`match_clight2_prog_forward`, the receptiveness of `Clight.semantics2`
(`Clight.semantics2_receptive`) and the determinacy of Asm, as in CompCert's
`c_semantic_preservation`.
-/

namespace CompCert4Lean.Driver.Compiler

open CompCert4Lean.Common.Smallstep
open CompCert4Lean.Foundation.Numbers.Rocq.Coq
open CompCert4Lean.Cfrontend
open CompCert4Lean.Backend
open CompCert4Lean.X86

/-- The pipeline from Cshmgen onward is a forward simulation from
`Clight.semantics2` to Asm. -/
theorem transf_clight2_program_forward
    [binary64_certificate :
      CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
        (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
    [binary32_certificate :
      CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
        (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
    [binary64_inverse_certificate :
      CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate
        (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
    [binary32_inverse_certificate :
      CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate
        (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
    (cfg : CompCert4Lean.Config.CompilerConfig)
    (selectionOracle : Selection.SelectionOracle)
    (inlineCfg : Inlining.InliningConfig)
    (regallocOracle : Allocation.RegallocOracle)
    (enumerationService : Linearize.EnumerationService)
    (xi : CompCert4Lean.Common.ExternalCalls.ExternalCalls)
    (p : Clight.program) (tp : Asm.program)
    (compiled : transf_clight2_program cfg selectionOracle inlineCfg regallocOracle
      enumerationService p = .OK tp) :
    forward_simulation (Clight.semantics2 xi p) (Asm.semantics cfg xi tp) :=
  match_clight2_prog_forward cfg selectionOracle inlineCfg regallocOracle enumerationService
    xi p tp
    (transf_clight2_program_match cfg selectionOracle inlineCfg regallocOracle
      enumerationService p tp compiled)

/-- The pipeline from Cshmgen onward is a backward simulation from
`Clight.semantics2` to Asm. -/
theorem transf_clight2_program_correct
    [binary64_certificate :
      CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
        (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
    [binary32_certificate :
      CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
        (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
    [binary64_inverse_certificate :
      CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate
        (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
    [binary32_inverse_certificate :
      CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate
        (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
    (cfg : CompCert4Lean.Config.CompilerConfig)
    (selectionOracle : Selection.SelectionOracle)
    (inlineCfg : Inlining.InliningConfig)
    (regallocOracle : Allocation.RegallocOracle)
    (enumerationService : Linearize.EnumerationService)
    (xi : CompCert4Lean.Common.ExternalCalls.ExternalCalls)
    (p : Clight.program) (tp : Asm.program)
    (compiled : transf_clight2_program cfg selectionOracle inlineCfg regallocOracle
      enumerationService p = .OK tp) :
    backward_simulation (Clight.semantics2 xi p) (Asm.semantics cfg xi tp) :=
  forward_to_backward_simulation _ _
    (transf_clight2_program_forward cfg selectionOracle inlineCfg regallocOracle
      enumerationService xi p tp compiled)
    (Clight.semantics2_receptive xi p)
    (Asm.semantics_determinate_proof cfg xi tp)

/-- Semantic preservation from the Clight program produced by `SimplLocals`
to the Asm program produced by `transf_c_program`. -/
theorem transf_c_program_clight_correct
    [binary64_certificate :
      CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
        (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
    [binary32_certificate :
      CompCert4Lean.Flocq.IEEE754.Binary.BinaryNormalizeCertificate
        (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
    [binary64_inverse_certificate :
      CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate
        (ZArith.BinInt.Z.of_nat 53) (ZArith.BinInt.Z.of_nat 1024)]
    [binary32_inverse_certificate :
      CompCert4Lean.Lib.IEEE754_extra.Bexact_inverse_certificate
        (ZArith.BinInt.Z.of_nat 24) (ZArith.BinInt.Z.of_nat 128)]
    (cfg : CompCert4Lean.Config.CompilerConfig)
    (selectionOracle : Selection.SelectionOracle)
    (inlineCfg : Inlining.InliningConfig)
    (regallocOracle : Allocation.RegallocOracle)
    (enumerationService : Linearize.EnumerationService)
    (ctx : SimplExpr.FreshIdentContext)
    (xi : CompCert4Lean.Common.ExternalCalls.ExternalCalls)
    (p : Csyntax.program) (c1 c2 : Clight.program) (tp : Asm.program)
    (compiled : transf_c_program cfg selectionOracle inlineCfg regallocOracle
      enumerationService ctx p = .OK tp)
    (h1 : SimplExpr.transl_program
      (binary64_certificate := binary64_certificate)
      (binary32_certificate := binary32_certificate) ctx p = .OK c1)
    (h2 : SimplLocals.transf_program cfg c1 = .OK c2) :
    backward_simulation (Clight.semantics2 xi c2) (Asm.semantics cfg xi tp) := by
  rw [transf_c_program_eq_clight2 cfg selectionOracle inlineCfg regallocOracle
    enumerationService ctx p c1 c2 h1 h2] at compiled
  exact transf_clight2_program_correct cfg selectionOracle inlineCfg regallocOracle
    enumerationService xi c2 tp compiled

end CompCert4Lean.Driver.Compiler
