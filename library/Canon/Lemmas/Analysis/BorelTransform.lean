import Canon.Analysis.BorelSummation
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Properties of the Borel transform

## Main statements

* `PowerSeries.eq_borelTransform_iff`: the Borel transform is the series whose terms have the terms
  of the given series as Laplace transforms.
* `PowerSeries.isGevreyOne_iff_eventually_hasSum`: the series whose Borel transform is holomorphic
  near the origin are the Gevrey series of order one.
-/

open Filter MeasureTheory Set

open scoped Nat Topology

namespace PowerSeries

/-- The moments of the exponential density are the factorials. -/
theorem integral_exp_neg_mul_pow (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-t) * (t : ℂ) ^ n = n ! := by
  have h := Real.Gamma_eq_integral (s := n + 1) (by positivity)
  rw [Real.Gamma_nat_eq_factorial] at h
  rw [← Complex.ofReal_natCast, h, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp

/-- **The Borel transform inverts the Laplace transform term by term**: `g` is the Borel transform
of `∑ aₙ τⁿ` if and only if the integral of `exp (-ζ) gₙ (ζ τ)ⁿ` over the positive half-line is
`aₙ τⁿ`, for the coefficients `gₙ` of `g`. -/
theorem eq_borelTransform_iff {f g : PowerSeries ℂ} :
    g = borelTransform f ↔ ∀ (n : ℕ) (τ : ℂ),
      ∫ t in Ioi (0 : ℝ), Complex.exp (-t) * (coeff n g * (t * τ) ^ n) = coeff n f * τ ^ n := by
  have h (n : ℕ) (τ : ℂ) : ∫ t in Ioi (0 : ℝ), Complex.exp (-t) * (coeff n g * (t * τ) ^ n) =
      n ! * (coeff n g * τ ^ n) := by
    rw [← integral_exp_neg_mul_pow, ← integral_mul_const]
    exact integral_congr_ae (.of_forall fun t => by ring)
  have h' (n : ℕ) : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  simp only [h]
  constructor
  · rintro rfl n τ
    rw [borelTransform, coeff_mk]
    field_simp [h' n]
  · intro hg
    ext n
    have := hg n 1
    rw [borelTransform, coeff_mk, eq_div_iff (h' n)]
    linear_combination this

/-- **Gevrey series of order one** are the series whose Borel transform converges near the origin to
a holomorphic function. -/
theorem isGevreyOne_iff_eventually_hasSum {f : PowerSeries ℂ} :
    IsGevreyOne f ↔ ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ ζ in 𝓝 0, HasSum (fun n => coeff n (borelTransform f) * ζ ^ n) (g ζ) := by
  have hn (n : ℕ) : ‖borelSeries f n‖ * n ! = ‖coeff n f‖ := by
    rw [borelSeries, FormalMultilinearSeries.ofScalars_norm, borelTransform, coeff_mk, norm_div,
      Complex.norm_natCast, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 n.factorial_ne_zero)]
  have hg (g : ℂ → ℂ) : (∀ᶠ ζ in 𝓝 0, HasSum (fun n => coeff n (borelTransform f) * ζ ^ n) (g ζ)) ↔
      HasFPowerSeriesAt g (borelSeries f) 0 := by
    simp [hasFPowerSeriesAt_iff, borelSeries, mul_comm]
  simp only [hg]
  constructor
  · rintro ⟨C, hC⟩
    have hC' : 0 < |C| + 1 := by positivity
    have hr : 0 < (borelSeries f).radius := by
      refine (ENNReal.coe_pos.2 (Real.toNNReal_pos.2 (inv_pos.2 hC'))).trans_le
        ((borelSeries f).le_radius_of_bound (|C| + 1) fun n => ?_)
      rw [Real.coe_toNNReal _ (inv_pos.2 hC').le, inv_pow, ← div_eq_mul_inv,
        div_le_iff₀ (by positivity), ← pow_succ']
      refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.2 n.factorial_pos : (0 : ℝ) < n !)
      rw [hn]
      refine (hC n).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
      exact (le_abs_self _).trans (by rw [abs_pow]; gcongr; linarith)
    have h := (borelSeries f).hasFPowerSeriesOnBall hr
    exact ⟨_, h.analyticAt, h.hasFPowerSeriesAt⟩
  · rintro ⟨g, -, h⟩
    obtain ⟨C, r, hC, hr, hCr⟩ := (borelSeries f).le_mul_pow_of_radius_pos h.radius_pos
    refine ⟨max C r, fun n => ?_⟩
    rw [← hn, pow_succ']
    refine mul_le_mul_of_nonneg_right ((hCr n).trans ?_) (Nat.cast_nonneg _)
    gcongr
    exacts [le_max_left _ _, le_max_right _ _]

end PowerSeries
