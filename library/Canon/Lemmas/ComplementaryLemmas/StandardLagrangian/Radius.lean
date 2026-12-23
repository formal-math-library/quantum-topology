/-
The derivative of the radial profile of the rescaled geodesic flow.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The radial profile `∫₀ʳ (-1 + √(1 + 4s²κ))/(2s) ds`
-/

noncomputable section

namespace ComplementaryLemmas

/-- The integrand without the quotient by `s`. -/
theorem neg_one_add_sqrt_div_eq {κ : ℝ} (hκ : 0 ≤ κ) (s : ℝ) :
    (-1 + √(1 + 4 * s ^ 2 * κ)) / (2 * s) = 2 * s * κ / (1 + √(1 + 4 * s ^ 2 * κ)) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · have h1 : √(1 + 4 * s ^ 2 * κ) ^ 2 = 1 + 4 * s ^ 2 * κ := Real.sq_sqrt (by positivity)
    have h2 : 1 + √(1 + 4 * s ^ 2 * κ) ≠ 0 := by positivity
    rw [div_eq_div_iff (by positivity) h2]
    linear_combination h1

/-- The radial profile is differentiable, and its derivative is the integrand. -/
theorem hasDerivAt_integral_neg_one_add_sqrt_div {κ : ℝ} (hκ : 0 ≤ κ) (r : ℝ) :
    HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, (-1 + √(1 + 4 * s ^ 2 * κ)) / (2 * s))
      ((-1 + √(1 + 4 * r ^ 2 * κ)) / (2 * r)) r := by
  have h1 : Continuous fun s : ℝ => 2 * s * κ / (1 + √(1 + 4 * s ^ 2 * κ)) :=
    Continuous.div (by fun_prop) (by fun_prop) fun s => by positivity
  simp only [neg_one_add_sqrt_div_eq hκ]
  exact intervalIntegral.integral_hasDerivAt_right (h1.intervalIntegrable _ _)
    (h1.stronglyMeasurableAtFilter _ _) h1.continuousAt

/-- The speed of the flow, solved for the covector: the vector `y` moves the origin to `x` when
`|x| < √κ` and `y = x / (κ - |x|²)`. -/
theorem eq_radius_smul_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : ℝ} (hκ : 0 < κ)
    {x y : E} : x = ((-1 + √(1 + 4 * ‖y‖ ^ 2 * κ)) / (2 * ‖y‖) / ‖y‖) • y ↔
      ‖x‖ ^ 2 < κ ∧ y = (κ - ‖x‖ ^ 2)⁻¹ • x := by
  set R := √(1 + 4 * ‖y‖ ^ 2 * κ) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = 1 + 4 * ‖y‖ ^ 2 * κ := Real.sq_sqrt (by positivity)
  have h1 : ((-1 + R) / (2 * ‖y‖) / ‖y‖) • y = (2 * κ / (1 + R)) • y := by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
      congr 1
      field_simp
      linear_combination hR2
  rw [h1]
  constructor
  · intro h
    have h2 : ‖x‖ ^ 2 = (2 * κ / (1 + R)) ^ 2 * ‖y‖ ^ 2 := by
      rw [h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h3 : κ - ‖x‖ ^ 2 = 2 * κ / (1 + R) := by
      rw [h2]
      field_simp
      linear_combination hR2
    have h4 : 0 < 2 * κ / (1 + R) := by positivity
    refine ⟨by linarith, ?_⟩
    rw [h3, h, smul_smul, inv_mul_cancel₀ h4.ne', one_smul]
  · rintro ⟨h2, h3⟩
    have h4 : 0 < κ - ‖x‖ ^ 2 := by linarith
    have h5 : ‖y‖ ^ 2 = ‖x‖ ^ 2 / (κ - ‖x‖ ^ 2) ^ 2 := by
      rw [h3, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, mul_comm, div_eq_mul_inv]
    have h6 : R = (κ + ‖x‖ ^ 2) / (κ - ‖x‖ ^ 2) := by
      rw [hR, h5, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      field_simp
      ring
    have h7 : 2 * κ / (1 + R) = κ - ‖x‖ ^ 2 := by
      rw [h6]
      field_simp
      ring
    rw [h7, h3, smul_smul, mul_inv_cancel₀ h4.ne', one_smul]

end ComplementaryLemmas
