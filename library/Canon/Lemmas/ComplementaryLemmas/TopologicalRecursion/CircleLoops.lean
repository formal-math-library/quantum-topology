/-
Loops over a circle on the spectral curve of the Gaussian matrix model.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Loops over a circle on the curve `y ^ 2 = x ^ 2 / 4 - q`

On the curve `y ^ 2 = x ^ 2 / 4 - q` of the Gaussian matrix model, let `x` run once, clockwise,
round the circle of radius `r` about `0`, on the sheet where `y` is nearer to `x / 2` than to
`-x / 2`.

## Main results

* `ComplementaryLemmas.CircleLoops.integral_eq`: the integral of `y dx` along this loop is `2 π i q`, so
  that `q` is the filling fraction of the curve.
* `ComplementaryLemmas.CircleLoops.exists_joukowsky_loop`: for `r > 2` the loop lifts to the coordinate
  `z` with `x = z + 1 / z` and `|z| > 1`.
-/

noncomputable section

open Complex Set
open scoped ContDiff

namespace ComplementaryLemmas.CircleLoops

/-- A number nearer to `1` than to `-1` has a positive real part. -/
theorem re_pos_iff {a : ℂ} : 0 < a.re ↔ ‖a - 1‖ < ‖a + 1‖ := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
    normSq_apply, normSq_apply]
  simp only [sub_re, one_re, sub_im, one_im, add_re, add_im, sub_zero, add_zero]
  constructor <;> intro h <;> nlinarith

/-- A square of a number with positive real part is not a negative real number. -/
theorem sq_mem_slitPlane {a : ℂ} (h : 0 < a.re) : a ^ 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff, sq, mul_re, mul_im]
  by_cases hi : a.im = 0
  · left
    nlinarith
  · right
    have := mul_ne_zero h.ne' hi
    intro h0
    exact this (by linarith)

/-- The derivative of a square root. -/
theorem hasDerivAt_sqrt {s : ℝ → ℂ} {s' : ℂ} {t : ℝ} (h : HasDerivAt s s' t)
    (hs : s t ∈ slitPlane) :
    HasDerivAt (fun t => s t ^ (2⁻¹ : ℂ)) (s' / (2 * s t ^ (2⁻¹ : ℂ))) t := by
  have h0 : s t ≠ 0 := slitPlane_ne_zero hs
  have h1 := (hasStrictDerivAt_cpow_const (c := (2⁻¹ : ℂ)) hs).hasDerivAt.comp t h
  refine h1.congr_deriv ?_
  have h2 : s t ^ ((2⁻¹ : ℂ) - 1) = (s t ^ (2⁻¹ : ℂ))⁻¹ := by
    rw [← cpow_neg]
    norm_num
  rw [h2, div_eq_mul_inv, mul_inv]
  ring

variable {r : ℝ} {q : ℂ} {x y : ℝ → ℂ}

theorem hasDerivAt_circle (hx : ∀ t, x t = r * exp (-(2 * Real.pi * I * t))) (t : ℝ) :
    HasDerivAt x (-(2 * Real.pi * I) * x t) t := by
  have h : HasDerivAt (fun t : ℝ => -(2 * Real.pi * I * (t : ℂ))) (-(2 * Real.pi * I)) t := by
    have := ((hasDerivAt_id t).ofReal_comp.const_mul (-(2 * Real.pi * I) : ℂ))
    simpa using this
  have h' := h.cexp.const_mul (r : ℂ)
  rw [show x = fun t : ℝ => r * exp (-(2 * Real.pi * I * t)) from funext hx]
  refine h'.congr_deriv ?_
  ring

theorem circle_ne_zero (hr : 0 < r) (hx : ∀ t, x t = r * exp (-(2 * Real.pi * I * t))) (t : ℝ) :
    x t ≠ 0 := by
  rw [hx]
  exact mul_ne_zero (ofReal_ne_zero.2 hr.ne') (exp_ne_zero _)

theorem integral_eq_aux (hr : 0 < r) (hx : ∀ t, x t = r * exp (-(2 * Real.pi * I * t)))
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, y t ^ 2 = x t ^ 2 / 4 - q)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ‖y t - x t / 2‖ < ‖y t + x t / 2‖) :
    (2 * Real.pi * I)⁻¹ * ∫ t in (0 : ℝ)..1, y t * deriv x t = q := by
  set s : ℝ → ℂ := fun t => 1 - 4 * q / x t ^ 2 with hsdef
  set A : ℝ → ℂ := fun t => s t ^ (2⁻¹ : ℂ) with hAdef
  have hx0 := circle_ne_zero hr hx
  have hre : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (2 * y t / x t).re := fun t ht => by
    have h := hs t ht
    have h2 : 0 < ‖x t / 2‖ := norm_pos_iff.2 (div_ne_zero (hx0 t) two_ne_zero)
    rw [re_pos_iff, ← mul_lt_mul_iff_left₀ h2, ← norm_mul, ← norm_mul]
    have e1 : (2 * y t / x t - 1) * (x t / 2) = y t - x t / 2 := by
      field_simp [hx0 t]
    have e2 : (2 * y t / x t + 1) * (x t / 2) = y t + x t / 2 := by
      field_simp [hx0 t]
    rwa [e1, e2]
  have hsq : ∀ t ∈ Icc (0 : ℝ) 1, (2 * y t / x t) ^ 2 = s t := fun t ht => by
    rw [div_pow, mul_pow, hy t ht, hsdef]
    field_simp [hx0 t]
    ring
  have hA : ∀ t ∈ Icc (0 : ℝ) 1, A t = 2 * y t / x t := fun t ht => by
    rw [hAdef]
    dsimp only
    rw [← hsq t ht, sq_cpow_two_inv (hre t ht)]
  have hslit : ∀ t ∈ Icc (0 : ℝ) 1, s t ∈ slitPlane := fun t ht => by
    rw [← hsq t ht]
    exact sq_mem_slitPlane (hre t ht)
  have hAre : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (A t).re := fun t ht => by
    rw [hA t ht]
    exact hre t ht
  have hA0 : ∀ t ∈ Icc (0 : ℝ) 1, A t ≠ 0 := fun t ht h0 => by
    have := hAre t ht
    rw [h0, zero_re] at this
    exact this.false
  have hA2 : ∀ t ∈ Icc (0 : ℝ) 1, A t ^ 2 = 1 - 4 * q / x t ^ 2 := fun t ht => by
    rw [hA t ht, hsq t ht]
  have h1A : ∀ t ∈ Icc (0 : ℝ) 1, 1 + A t ∈ slitPlane := fun t ht => by
    rw [mem_slitPlane_iff]
    left
    rw [add_re, one_re]
    linarith [hAre t ht]
  have hsd : ∀ t, HasDerivAt s (-(2 * Real.pi * I) * (8 * q / x t ^ 2)) t := fun t => by
    have h := (((hasDerivAt_circle hx t).pow 2).inv (pow_ne_zero 2 (hx0 t))).const_mul (-(4 * q))
    have h' := h.const_add 1
    have e : s = fun t => 1 + -(4 * q) * (x ^ 2)⁻¹ t := by
      funext t
      simp only [hsdef, Pi.inv_apply, Pi.pow_apply, div_eq_mul_inv]
      ring
    rw [e]
    refine h'.congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp [hx0 t]
    ring
  have hAd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt A (-(2 * Real.pi * I) * (8 * q / x t ^ 2) / (2 * A t)) t :=
    fun t ht => hasDerivAt_sqrt (hsd t) (hslit t ht)
  have hF : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ => x t ^ 2 * A t / 4 + 2 * Real.pi * I * q * t - q * log (1 + A t))
      (-(Real.pi * I) * x t ^ 2 * A t) t := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    have d1 := (((hasDerivAt_circle hx t).pow 2).mul (hAd t ht)).div_const 4
    have d2 := (hasDerivAt_id t).ofReal_comp.const_mul (2 * Real.pi * I * q : ℂ)
    have d3 := (((hAd t ht).const_add 1).clog_real (h1A t ht)).const_mul q
    refine ((d1.add d2).sub d3).congr_deriv ?_
    have h1 : 1 + A t ≠ 0 := slitPlane_ne_zero (h1A t ht)
    have hq : q = x t ^ 2 * (1 - A t ^ 2) / 4 := by
      rw [hA2 t ht]
      field_simp [hx0 t]
      ring
    have h0 := hx0 t
    have h2 := hA0 t ht
    simp only [Pi.pow_apply, ofReal_one]
    generalize A t = a at *
    generalize x t = X at *
    rw [hq]
    field_simp
    ring
  have hint : IntervalIntegrable (fun t => -(Real.pi * I) * x t ^ 2 * A t) MeasureTheory.volume
      0 1 := by
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    exact ((((hasDerivAt_circle hx t).continuousAt.pow 2).const_mul _).mul
      (hAd t ht).continuousAt).continuousWithinAt
  have hcongr : ∫ t in (0 : ℝ)..1, y t * deriv x t =
      ∫ t in (0 : ℝ)..1, -(Real.pi * I) * x t ^ 2 * A t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [(hasDerivAt_circle hx t).deriv, hA t ht]
    field_simp [hx0 t]
  have hx1 : x 1 = x 0 := by
    rw [hx, hx, ofReal_one, ofReal_zero, mul_one, mul_zero, neg_zero, exp_neg, exp_two_pi_mul_I,
      exp_zero, inv_one]
  have hA1 : A 1 = A 0 := by
    simp only [hAdef, hsdef, hx1]
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint, hx1, hA1]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [ofReal_one, ofReal_zero]
  field_simp [I_ne_zero]
  ring

/-- The integral of `y dx` along the loop over a circle on the curve `y ^ 2 = x ^ 2 / 4 - q`. -/
theorem integral_eq (hr : 0 < r)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, x t = r * exp (-(2 * Real.pi * I * t)))
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, y t ^ 2 = x t ^ 2 / 4 - q)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ‖y t - x t / 2‖ < ‖y t + x t / 2‖) :
    (2 * Real.pi * I)⁻¹ * ∫ t in (0 : ℝ)..1, y t * deriv x t = q := by
  have h : ∫ t in (0 : ℝ)..1, y t * deriv x t =
      ∫ t in (0 : ℝ)..1, y t * deriv (fun t : ℝ => r * exp (-(2 * Real.pi * I * t))) t := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have he : x =ᶠ[nhds t] fun t : ℝ => r * exp (-(2 * Real.pi * I * t)) := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu using hx u hu
    rw [he.deriv_eq]
  rw [h]
  refine integral_eq_aux hr (fun _ => rfl) (fun t ht => ?_) fun t ht => ?_
  · rw [hy t ht, hx t ht]
  · rw [← hx t ht]
    exact hs t ht

/-- The loop over the circle of radius `r > 2` in the coordinate `z` with `x = z + 1 / z`. -/
theorem exists_joukowsky_loop (hr : 2 < r) :
    ∃ z : ℝ → ℂ, ContDiff ℝ ∞ z ∧ (∀ t, 1 < ‖z t‖) ∧
      (∀ t, z t + (z t)⁻¹ = r * exp (-(2 * Real.pi * I * t))) ∧ ∀ t, z (t + 1) = z t := by
  set x : ℝ → ℂ := fun t => r * exp (-(2 * Real.pi * I * t)) with hx
  have hr0 : 0 < r := by linarith
  have hx0 : ∀ t, x t ≠ 0 := circle_ne_zero hr0 fun _ => rfl
  have hnorm : ∀ t, ‖x t‖ = r := fun t => by
    rw [hx]
    dsimp only
    rw [norm_mul, norm_real, Real.norm_of_nonneg hr0.le,
      show -(2 * Real.pi * I * t : ℂ) = ((-(2 * Real.pi * t) : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I, mul_one]
  have hre : ∀ t, 0 < (1 - 4 / x t ^ 2).re := fun t => by
    have h1 : ‖4 / x t ^ 2‖ < 1 := by
      rw [norm_div, norm_pow, hnorm, div_lt_one (by positivity)]
      norm_num
      nlinarith
    have h2 := (re_le_norm (4 / x t ^ 2)).trans_lt h1
    rw [sub_re, one_re]
    linarith
  have hslit : ∀ t, 1 - 4 / x t ^ 2 ∈ slitPlane := fun t => Or.inl (hre t)
  set a : ℝ → ℂ := fun t => exp (log (1 - 4 / x t ^ 2) / 2) with ha
  have ha2 : ∀ t, a t ^ 2 = 1 - 4 / x t ^ 2 := fun t => by
    rw [ha]
    dsimp only
    rw [← exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
      exp_log (slitPlane_ne_zero (hslit t))]
  have hare : ∀ t, 0 < (a t).re := fun t => by
    rw [ha]
    dsimp only
    rw [exp_re, show (log (1 - 4 / x t ^ 2) / 2).im = (1 - 4 / x t ^ 2).arg / 2 by
      rw [← log_im]
      exact div_ofNat_im _ 2]
    have h1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl (hre t)))
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩) <;>
      linarith [Real.pi_pos, h1.1, h1.2]
  have hinv : ∀ t, (x t * (1 + a t) / 2) * (x t * (1 - a t) / 2) = 1 := fun t => by
    have h := ha2 t
    have h0 := hx0 t
    calc _ = x t ^ 2 * (1 - a t ^ 2) / 4 := by ring
      _ = 1 := by
        rw [h]
        field_simp
        ring
  have hper : ∀ t, x (t + 1) = x t := fun t => by
    rw [hx]
    dsimp only
    rw [show -(2 * Real.pi * I * ((t + 1 : ℝ) : ℂ)) = -(2 * Real.pi * I * t) - 2 * Real.pi * I by
      push_cast; ring, exp_sub, exp_two_pi_mul_I, div_one]
  have hxs : ContDiff ℝ ∞ x := by
    rw [hx]
    exact contDiff_const.mul ((contDiff_const.mul ofRealCLM.contDiff).neg.cexp)
  have has : ContDiff ℝ ∞ a := by
    refine contDiff_iff_contDiffAt.2 fun t => ?_
    have h1 : ContDiffAt ℝ ∞ (fun t => 1 - 4 / x t ^ 2) t := by
      simp only [div_eq_mul_inv]
      exact contDiffAt_const.sub (contDiffAt_const.mul
        ((hxs.contDiffAt.pow 2).inv (pow_ne_zero 2 (hx0 t))))
    exact ((((contDiffAt_log (hslit t)).restrict_scalars ℝ).comp t h1).div_const 2).cexp
  refine ⟨fun t => x t * (1 + a t) / 2, ((hxs.mul (contDiff_const.add has)).div_const 2),
    fun t => ?_, fun t => ?_, fun t => ?_⟩
  · have h1 := re_pos_iff.1 (hare t)
    have h2 : ‖x t * (1 - a t) / 2‖ < ‖x t * (1 + a t) / 2‖ := by
      have h0 := norm_pos_iff.2 (hx0 t)
      rw [norm_div, norm_div, norm_mul (x t), norm_mul (x t), norm_sub_rev, add_comm 1 (a t)]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h1 h0) (by norm_num)
    have h3 := congrArg norm (hinv t)
    rw [norm_mul, norm_one] at h3
    by_contra h4
    push Not at h4
    nlinarith [norm_nonneg (x t * (1 - a t) / 2), norm_nonneg (x t * (1 + a t) / 2)]
  · dsimp only
    rw [inv_eq_of_mul_eq_one_right (hinv t)]
    ring
  · simp only [ha, hper]

end ComplementaryLemmas.CircleLoops
