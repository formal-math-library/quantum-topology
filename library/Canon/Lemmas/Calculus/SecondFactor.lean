/-
Bounds for the derivatives of a function of the second factor of a product.
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Functions of the second factor

The derivatives of a smooth function on an open set are bounded on compact subsets, and so are those
of the same function on a product with another space, over all points of that space.
-/

open scoped ContDiff
open Set

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The derivatives of a function of the second factor are bounded over compact sets. -/
theorem IsCompact.exists_norm_iteratedFDeriv_comp_snd_le {U C : Set E} (hC : IsCompact C)
    (hU : IsOpen U) (hCU : C ⊆ U) {f : E → F} (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) :
    ∃ c : ℝ, ∀ p ∈ (univ : Set G) ×ˢ C,
      ‖iteratedFDeriv ℝ j (fun q : G × E => f q.2) p‖ ≤ c := by
  have hj : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  obtain ⟨c, hc⟩ := hC.exists_bound_of_continuousOn
    ((hf.continuousOn_iteratedFDerivWithin hj hU.uniqueDiffOn).mono hCU)
  refine ⟨c, fun p hp => ?_⟩
  let L := ContinuousLinearMap.snd ℝ G E
  have hL : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have h := L.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn hL.uniqueDiffOn (hCU hp.2) hj
  rw [iteratedFDerivWithin_of_isOpen _ hL (hCU hp.2)] at h
  refine (congrArg norm h).trans_le
    ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_)
  exact (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
    fun _ _ => ContinuousLinearMap.norm_snd_le ℝ G E)).trans (hc _ hp.2)
