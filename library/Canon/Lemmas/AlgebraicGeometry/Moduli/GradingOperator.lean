/-
Gradings by complex numbers and diagonalisable operators.
-/
import Canon.AlgebraicGeometry.Moduli.UnitalCohFT
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The operator of a grading by complex numbers

The operators of the gradings of a vector space by complex numbers are the diagonalisable operators,
and the grading of such an operator is its decomposition into eigenspaces.

## Main results

* `UnitalCohFT.isGradingOperator_iff`: this statement.
-/

namespace UnitalCohFT

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- **An operator is that of a grading by complex numbers exactly if the parts of the grading are
its eigenspaces and these span the space.** -/
theorem isGradingOperator_iff {grading : ℂ → Submodule ℂ W} {μ : Module.End ℂ W} :
    IsGradingOperator grading μ ↔
      (∀ q, grading q = μ.eigenspace q) ∧ ⨆ q, μ.eigenspace q = ⊤ := by
  have hi := μ.eigenspaces_iSupIndep
  refine ⟨fun h => ?_, fun h => ⟨?_, fun q v hv => ?_⟩⟩
  · have hle (q : ℂ) : grading q ≤ μ.eigenspace q := fun v hv =>
      Module.End.mem_eigenspace_iff.2 (h.2 q v hv)
    have ht := h.1.submodule_iSup_eq_top
    refine ⟨fun q => ?_, top_le_iff.1 (ht.symm.trans_le (iSup_mono hle))⟩
    have hq : grading q ⊔ ⨆ p ≠ q, grading p = ⊤ := by
      rw [← ht]
      exact (iSup_split_single _ q).symm
    rw [← top_inf_eq (μ.eigenspace q), ← hq, sup_inf_assoc_of_le _ (hle q), eq_comm, sup_eq_left]
    exact ((inf_le_inf_right _ (iSup₂_mono fun p _ => hle p)).trans
      (inf_comm _ _).le).trans ((hi q).le_bot.trans bot_le)
  · obtain rfl : grading = μ.eigenspace := funext h.1
    exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨hi, h.2⟩
  · exact Module.End.mem_eigenspace_iff.1 ((h.1 q).le hv)

end UnitalCohFT
