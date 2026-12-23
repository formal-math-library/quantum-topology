/-
Definitions and first lemmas: bounds for flattened functions.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Basic

/-!
# Bounds for flattened functions: definitions and first lemmas
-/

open Filter Set
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Flat

section Fibre

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative in the second variable. -/
def fibreDeriv (G : ℝ × ℂ → F) (p : ℝ × ℂ) : ℂ →L[ℝ] F :=
  fderiv ℝ (fun w => G (p.1, w)) p.2

end Fibre

variable {T : ℝ} {H : ℝ × ℂ → ℝ}

/-- The cut-off of the flattened functions. -/
def cutoff (δ : ℝ) (z : ℂ) : ℝ := Real.smoothTransition ((‖z‖ ^ 2 / δ ^ 2 - 1) / 3)

/-- The cut-off is one for `‖z‖ ≥ 2 δ`. -/
theorem cutoff_eq_one {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : 2 * δ ≤ ‖z‖) : cutoff δ z = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by norm_num), le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  calc _ = (2 * δ) ^ 2 := by ring
    _ ≤ _ := by gcongr

end EmbeddedContact.Flat

end
