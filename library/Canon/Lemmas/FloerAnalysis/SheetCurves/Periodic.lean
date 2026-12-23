/-
Holomorphic functions on a half plane with an imaginary period.
-/
import Mathlib.Analysis.Complex.Periodic

/-!
# Periodic functions on a half plane

A holomorphic function `f` on the right half plane with the period `I` is a function of
`exp (-2π Z)` on the disc without its centre. If it grows less than `exp (2π re Z)`, this function
is holomorphic at the centre.

## Main result

* `FloerAnalysis.exists_differentiableOn_of_periodic`
-/

open Complex Filter Function Metric Set Topology
open scoped Real

noncomputable section

namespace FloerAnalysis

/-- **Periodic functions of small growth** on a half plane are functions of `exp (-2π Z)`. -/
theorem exists_differentiableOn_of_periodic {f : ℂ → ℂ} {θ C : ℝ} (hθ : θ < 2 * π)
    (hf : DifferentiableOn ℂ f {Z | 0 < Z.re}) (hp : ∀ Z, 0 < Z.re → f (Z + I) = f Z)
    (hb : ∀ Z, 0 < Z.re → ‖f Z‖ ≤ C * Real.exp (θ * Z.re)) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
      ∀ Z, 0 < Z.re → f Z = g (exp (-(2 * π * Z))) := by
  let φ : ℂ → ℂ := fun w => if 0 < w.im then f (-(I * w)) * Periodic.qParam 1 w else 0
  have hφ : Periodic φ (1 : ℝ) := fun w => by
    by_cases hw : 0 < w.im
    · have h1 : 0 < (w + (1 : ℝ)).im := by simpa using hw
      have h2 := hp (-(I * (w + (1 : ℝ)))) (by simpa using hw)
      have h3 : exp (2 * π * I * (w + (1 : ℝ)) / (1 : ℝ)) = exp (2 * π * I * w / (1 : ℝ)) := by
        rw [← exp_periodic (2 * π * I * w / (1 : ℝ))]
        congr 1
        push_cast
        ring
      simp only [φ, if_pos hw, if_pos h1, Periodic.qParam, h3, ← h2]
      congr 2
      push_cast
      ring
    · have h1 : ¬0 < (w + (1 : ℝ)).im := by simpa using hw
      simp only [φ, if_neg hw, if_neg h1]
  have hd {w : ℂ} (hw : 0 < w.im) : DifferentiableAt ℂ φ w := by
    have h1 : DifferentiableAt ℂ f (-(I * w)) :=
      (hf _ (by simpa using hw)).differentiableAt
        ((isOpen_lt continuous_const continuous_re).mem_nhds (by simpa using hw))
    have h2 : DifferentiableAt ℂ (fun w => f (-(I * w)) * Periodic.qParam 1 w) w :=
      (h1.comp w (by fun_prop)).mul (by fun_prop)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hw] with z hz
    exact if_pos hz
  have hd' : ∀ᶠ w in comap im atTop, DifferentiableAt ℂ φ w :=
    (tendsto_comap.eventually (eventually_gt_atTop 0)).mono fun w hw => hd hw
  have h0 : ZeroAtFilter (comap im atTop) φ := by
    have h1 : Tendsto (fun t : ℝ => C * Real.exp ((θ - 2 * π) * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (sub_neg.2 hθ))).const_mul C
    refine squeeze_zero_norm' ?_ (h1.comp tendsto_comap)
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop 0)] with w hw
    have h2 := hb (-(I * w)) (by simpa using hw)
    simp only [φ, if_pos hw, norm_mul, Periodic.norm_qParam, comp_apply]
    refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    simp
    ring
  have h1 := Periodic.cuspFunction_zero_of_zero_at_inf one_pos h0
  refine ⟨dslope (Periodic.cuspFunction 1 φ) 0, (differentiableOn_dslope
    (ball_mem_nhds 0 one_pos)).2 fun q hq => DifferentiableAt.differentiableWithinAt ?_,
      fun Z hZ => ?_⟩
  · obtain rfl | h2 := eq_or_ne q 0
    · exact Periodic.differentiableAt_cuspFunction_zero one_pos hφ hd' h0.boundedAtFilter
    · rw [← Periodic.qParam_right_inv one_ne_zero h2]
      refine Periodic.differentiableAt_cuspFunction one_ne_zero hφ (hd ?_)
      rw [Periodic.im_invQParam]
      exact mul_pos_of_neg_of_neg (by simp [div_neg_iff, Real.pi_pos])
        (Real.log_neg (norm_pos_iff.2 h2) (by simpa using hq))
  · have h2 : Periodic.qParam 1 (I * Z) = exp (-(2 * π * Z)) := by
      rw [Periodic.qParam]
      congr 1
      push_cast
      linear_combination 2 * π * Z * I_sq
    have h3 : 0 < (I * Z).im := by simpa using hZ
    rw [← h2, dslope_of_ne _ (Periodic.qParam_ne_zero _), slope_def_field, h1, sub_zero, sub_zero,
      Periodic.eq_cuspFunction one_ne_zero hφ]
    simp only [φ, if_pos h3, mul_div_cancel_right₀ _ (Periodic.qParam_ne_zero _)]
    congr 1
    linear_combination Z * I_sq

end FloerAnalysis
