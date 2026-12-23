/-
Cut-off functions of the unit ball with bounded derivatives.
-/
import Canon.Lemmas.Port.Analysis.SmoothTransitionSlope
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Cut-off functions of the unit ball

For each radius `r < 1` there is a smooth function on an inner product space which is one on the
ball of radius `r` and has its support in the unit ball, with a derivative of at most `4 / (1 - r)`.

## Main result

* `BallCutoff.exists_cutoff`.
-/

open scoped ContDiff
open Set Metric

namespace BallCutoff

/-- **A cut-off function** of the unit ball. -/
theorem exists_cutoff (Y : Type*) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < 1) :
    ∃ η : Y → ℝ, ContDiff ℝ ∞ η ∧ tsupport η ⊆ closedBall 0 1 ∧ (∀ y, η y ∈ Icc 0 1) ∧
      (∀ y, ‖y‖ ≤ r → η y = 1) ∧ ∀ y, ‖fderiv ℝ η y‖ * (1 - r) ≤ 4 := by
  set d := 1 - r ^ 2
  have hd : 0 < d := by simp only [d]; nlinarith
  have hdr : 1 - r ≤ d := by simp only [d]; nlinarith
  let g (y : Y) : ℝ := d⁻¹ * (1 - ‖y‖ ^ 2)
  have hη : ContDiff ℝ ∞ fun y => Real.smoothTransition (g y) :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ)))
  have h0 (y : Y) (hy : 1 ≤ ‖y‖) : Real.smoothTransition (g y) = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hd.le) (by nlinarith))
  have hs : tsupport (fun y => Real.smoothTransition (g y)) ⊆ closedBall 0 1 :=
    closure_minimal (fun y hy => mem_closedBall_zero_iff.2 (le_of_not_ge fun h => hy (h0 y h)))
      isClosed_closedBall
  refine ⟨_, hη, hs, fun y => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun y hy => Real.smoothTransition.one_of_one_le ?_, fun y => ?_⟩
  · refine (one_le_inv_mul₀ hd).2 (sub_le_sub_left ?_ 1)
    exact pow_le_pow_left₀ (norm_nonneg y) hy 2
  · by_cases hy : ‖y‖ ≤ 1
    · have h1 := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_sub 1).const_mul d⁻¹
      have h2 := ((Real.smoothTransition.contDiffAt (n := 1)).differentiableAt
        one_ne_zero).hasDerivAt.comp_hasFDerivAt y h1
      have h3 := Port.deriv_smoothTransition_le_two (g y)
      have h4 : 0 ≤ deriv Real.smoothTransition (g y) :=
        Real.smoothTransition.monotone.deriv_nonneg
      have h5 : ‖(2 : ℕ) • innerSL ℝ y‖ ≤ 2 := by
        rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, innerSL_apply_norm]
        norm_num
        linarith
      rw [show fderiv ℝ (fun y => Real.smoothTransition (g y)) y = _ from h2.fderiv, norm_smul,
        norm_smul, norm_neg, Real.norm_of_nonneg h4, Real.norm_of_nonneg (inv_nonneg.2 hd.le)]
      have h6 : d⁻¹ * (1 - r) ≤ 1 := (inv_mul_le_one₀ hd).2 hdr
      calc _ = deriv Real.smoothTransition (g y) * ‖(2 : ℕ) • innerSL ℝ y‖ * (d⁻¹ * (1 - r)) := by
            ring
        _ ≤ 2 * 2 * 1 := by gcongr
        _ = 4 := by norm_num
    · rw [image_eq_zero_of_notMem_tsupport fun h => hy (mem_closedBall_zero_iff.1 (hs
        (tsupport_fderiv_subset ℝ h))), norm_zero, zero_mul]
      norm_num

end BallCutoff
