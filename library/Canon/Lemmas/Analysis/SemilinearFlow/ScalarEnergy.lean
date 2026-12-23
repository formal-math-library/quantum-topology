/-
The size of the solutions of scalar equations on the line.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue

/-!
# The size of the solutions of scalar equations

Functions `ν` with compact support are bounded in mean square by `ν' + l ν`, if `l` is positive or
negative up to the derivative of a bounded function.  If `l` is negative early and positive late
then the product of `ν` with one function is needed in addition.

## Main results

* `SemilinearFlow.integral_sq_le_of_le_mul_add_deriv`: where `l` has a sign.
* `SemilinearFlow.exists_integral_sq_le`: where `l` becomes positive.
-/

open MeasureTheory Set

namespace SemilinearFlow

/-- **The size of the solutions** of `ν' + l ν = g` on an interval where `l + A'` is positive. -/
theorem integral_sq_le_of_le_add_deriv {ν l A : ℝ → ℝ} (hν : ContDiff ℝ 1 ν) (hl : Continuous l)
    (hA : ContDiff ℝ 1 A) {a b ε M : ℝ} (hab : a ≤ b) (hε : 0 < ε) (hM : ∀ t, |A t| ≤ M)
    (h : ∀ t ∈ Icc a b, ε ≤ l t + deriv A t) : ∫ t in a..b, ν t ^ 2 ≤
      Real.exp (4 * M) / ε * (ν a ^ 2 + ε⁻¹ * ∫ t in a..b, (deriv ν t + l t * ν t) ^ 2) := by
  have hν' := hν.continuous_deriv_one
  have hA' := hA.continuous_deriv_one
  have h1 (t : ℝ) : HasDerivAt (fun t => Real.exp (-(2 * A t)) * ν t ^ 2)
      (Real.exp (-(2 * A t)) * (2 * ν t * deriv ν t - 2 * deriv A t * ν t ^ 2)) t := by
    have h1 := (hν.differentiable one_ne_zero t).hasDerivAt
    have h2 := (hA.differentiable one_ne_zero t).hasDerivAt
    refine ((h2.const_mul 2).neg.exp.mul (h1.pow 2)).congr_deriv ?_
    simp
    ring
  have hx (t : ℝ) : Real.exp (-(2 * M)) ≤ Real.exp (-(2 * A t)) ∧
      Real.exp (-(2 * A t)) ≤ Real.exp (2 * M) := by
    have h2 := abs_le.1 (hM t)
    exact ⟨Real.exp_le_exp.2 (by linarith), Real.exp_le_exp.2 (by linarith)⟩
  have h2 (t : ℝ) (ht : t ∈ Icc a b) :
      Real.exp (-(2 * A t)) * (2 * ν t * deriv ν t - 2 * deriv A t * ν t ^ 2) ≤
        Real.exp (2 * M) * ε⁻¹ * (deriv ν t + l t * ν t) ^ 2 -
          Real.exp (-(2 * M)) * ε * ν t ^ 2 := by
    have h3 : 2 * ν t * deriv ν t - 2 * deriv A t * ν t ^ 2 ≤
        ε⁻¹ * (deriv ν t + l t * ν t) ^ 2 - ε * ν t ^ 2 := by
      have h4 := mul_le_mul_of_nonneg_right (h t ht) (sq_nonneg (ν t))
      have h5 : 0 ≤ ε⁻¹ * (deriv ν t + l t * ν t - ε * ν t) ^ 2 := by positivity
      have h6 : ε⁻¹ * (deriv ν t + l t * ν t - ε * ν t) ^ 2 = ε⁻¹ * (deriv ν t + l t * ν t) ^ 2 -
          2 * (deriv ν t + l t * ν t) * ν t + ε * ν t ^ 2 := by
        field_simp
        ring
      linarith
    refine (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans ?_
    rw [mul_sub, ← mul_assoc, ← mul_assoc]
    refine sub_le_sub ?_ ?_
    · have := (hx t).2
      gcongr
    · have := (hx t).1
      gcongr
  have hνc := hν.continuous
  have hAc := hA.continuous
  have i1 : Continuous fun t => (deriv ν t + l t * ν t) ^ 2 := by fun_prop
  have i2 : Continuous fun t => ν t ^ 2 := by fun_prop
  have i3 : Continuous fun t => Real.exp (-(2 * A t)) *
      (2 * ν t * deriv ν t - 2 * deriv A t * ν t ^ 2) := by fun_prop
  have h3 := intervalIntegral.integral_mono_on hab (i3.intervalIntegrable (μ := volume) a b)
    (Continuous.intervalIntegrable (by fun_prop) a b) h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h1 t) (i3.intervalIntegrable a b),
    intervalIntegral.integral_sub ((i1.const_mul _).intervalIntegrable a b)
      ((i2.const_mul _).intervalIntegrable a b), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h3
  have h4 := mul_le_mul_of_nonneg_right (hx a).2 (sq_nonneg (ν a))
  have h5 : 0 ≤ Real.exp (-(2 * A b)) * ν b ^ 2 := by positivity
  set G := ∫ t in a..b, (deriv ν t + l t * ν t) ^ 2
  set N := ∫ t in a..b, ν t ^ 2
  have h6 : Real.exp (-(2 * M)) * ε * N ≤ Real.exp (2 * M) * (ν a ^ 2 + ε⁻¹ * G) := by linarith
  have h7 : Real.exp (2 * M) * Real.exp (-(2 * M)) = 1 := by rw [← Real.exp_add]; simp
  have h8 : Real.exp (4 * M) = Real.exp (2 * M) * Real.exp (2 * M) := by
    rw [← Real.exp_add]
    ring_nf
  calc N = Real.exp (2 * M) / ε * (Real.exp (-(2 * M)) * ε * N) := by
        field_simp
        linear_combination -N * h7
    _ ≤ Real.exp (2 * M) / ε * (Real.exp (2 * M) * (ν a ^ 2 + ε⁻¹ * G)) := by gcongr
    _ = _ := by
        rw [h8]
        ring

/-- The size of the solutions in terms of the value at the end of the interval. -/
theorem integral_sq_le_of_add_deriv_le {ν l A : ℝ → ℝ} (hν : ContDiff ℝ 1 ν) (hl : Continuous l)
    (hA : ContDiff ℝ 1 A) {a b ε M : ℝ} (hab : a ≤ b) (hε : 0 < ε) (hM : ∀ t, |A t| ≤ M)
    (h : ∀ t ∈ Icc a b, l t + deriv A t ≤ -ε) : ∫ t in a..b, ν t ^ 2 ≤
      Real.exp (4 * M) / ε * (ν b ^ 2 + ε⁻¹ * ∫ t in a..b, (deriv ν t + l t * ν t) ^ 2) := by
  have h1 := integral_sq_le_of_le_add_deriv (ν := fun t => ν (-t)) (l := fun t => -l (-t))
    (A := fun t => A (-t)) (hν.comp contDiff_neg) (hl.comp continuous_neg).neg
    (hA.comp contDiff_neg) (neg_le_neg hab) hε (fun t => hM (-t)) fun t ht => by
      rw [deriv_comp_neg]
      linarith [h (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
  have h2 (t : ℝ) : (deriv (fun t => ν (-t)) t + -l (-t) * ν (-t)) ^ 2 =
      (deriv ν (-t) + l (-t) * ν (-t)) ^ 2 := by
    rw [deriv_comp_neg]
    ring
  simp only [h2, neg_neg] at h1
  rwa [intervalIntegral.integral_comp_neg fun t => ν t ^ 2,
    intervalIntegral.integral_comp_neg fun t => (deriv ν t + l t * ν t) ^ 2, neg_neg, neg_neg] at h1

/-- The integrals of functions with compact support over a large interval. -/
private theorem exists_intervalIntegral_eq {ν : ℝ → ℝ} (hν : HasCompactSupport ν) (l : ℝ → ℝ)
    (T : ℝ) : ∃ R, T < R ∧ ν (-R) = 0 ∧ ν R = 0 ∧ ∫ t in (-R)..R, ν t ^ 2 = ∫ t, ν t ^ 2 ∧
      ∫ t in (-R)..R, (deriv ν t + l t * ν t) ^ 2 = ∫ t, (deriv ν t + l t * ν t) ^ 2 := by
  obtain ⟨R, hR⟩ := hν.isCompact.isBounded.subset_ball 0
  set R' := max |R| (T + 1)
  have h0 (t : ℝ) (ht : R' ≤ |t|) : ν t = 0 ∧ deriv ν t = 0 := by
    have h1 : t ∉ tsupport ν := fun h => by
      have h2 := mem_ball_zero_iff.1 (hR h)
      rw [Real.norm_eq_abs] at h2
      exact h2.not_ge ((le_abs_self R).trans ((le_max_left _ _).trans ht))
    exact ⟨image_eq_zero_of_notMem_tsupport h1, deriv_of_notMem_tsupport h1⟩
  have h1 {f : ℝ → ℝ} (h : ∀ t, R' ≤ |t| → f t = 0) : ∫ t in (-R')..R', f t = ∫ t, f t := by
    refine intervalIntegral.integral_eq_integral_of_support_subset fun t ht => ?_
    have h1 := abs_lt.1 (not_le.1 (mt (h t) ht))
    exact ⟨h1.1, h1.2.le⟩
  refine ⟨R', by simp [R'], (h0 _ ?_).1, (h0 _ (le_abs_self _)).1, h1 fun t ht => ?_,
    h1 fun t ht => ?_⟩
  · rw [abs_neg]
    exact le_abs_self _
  · simp [h0 t ht]
  · simp [h0 t ht]

/-- **The size of the solutions** of `ν' + l ν = g` on the line where `l` has a sign in the mean. -/
theorem integral_sq_le_of_le_mul_add_deriv {ν l A : ℝ → ℝ} (hν : ContDiff ℝ 1 ν)
    (hνc : HasCompactSupport ν) (hl : Continuous l) (hA : ContDiff ℝ 1 A) {s ε M : ℝ}
    (hs : s * s = 1) (hε : 0 < ε) (hM : ∀ t, |A t| ≤ M) (h : ∀ t, ε ≤ s * (l t + deriv A t)) :
    ∫ t, ν t ^ 2 ≤ (Real.exp (2 * M) / ε) ^ 2 * ∫ t, (deriv ν t + l t * ν t) ^ 2 := by
  obtain ⟨R, hR, h0, h1, h2, h3⟩ := exists_intervalIntegral_eq hνc l 0
  have h4 : ∫ t in (-R)..R, ν t ^ 2 ≤
      Real.exp (4 * M) / ε * (0 ^ 2 + ε⁻¹ * ∫ t in (-R)..R, (deriv ν t + l t * ν t) ^ 2) := by
    obtain rfl | rfl := mul_self_eq_one_iff.1 hs
    · exact h0 ▸ integral_sq_le_of_le_add_deriv hν hl hA (by linarith) hε hM fun t _ => by
        linarith [h t]
    · exact h1 ▸ integral_sq_le_of_add_deriv_le hν hl hA (by linarith) hε hM fun t _ => by
        linarith [h t]
  rw [h2, h3] at h4
  refine h4.trans_eq ?_
  rw [show 4 * M = 2 * M + 2 * M by ring, Real.exp_add]
  ring

/-- **The size of the solutions** of `ν' + l ν = g` where `l` becomes positive, in terms of `g` and
of the product with one function. -/
theorem exists_integral_sq_le {χ : ℝ → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hχ0 : ∀ t, 0 ≤ χ t) (hχ1 : χ ≠ 0) {ε : ℝ} (hε : 0 < ε) (M T : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ {l ν : ℝ → ℝ}, Continuous l → (∀ t, |l t| ≤ M) → (∀ t, T ≤ t → ε ≤ l t) →
      (∀ t, t ≤ -T → l t ≤ -ε) → ContDiff ℝ 1 ν → HasCompactSupport ν →
        ∫ t, ν t ^ 2 ≤ K * ((∫ t, ν t * χ t) ^ 2 + ∫ t, (deriv ν t + l t * ν t) ^ 2) := by
  obtain ⟨t₀, ht₀⟩ := Function.ne_iff.1 hχ1
  have hc : 0 < ∫ t, χ t := hχ.integral_pos_of_hasCompactSupport_nonneg_nonzero hχc hχ0 ht₀
  obtain ⟨R₀, hR₀⟩ := hχc.isCompact.isBounded.subset_ball 0
  have h0 (t : ℝ) (ht : R₀ ≤ |t|) : χ t = 0 := image_eq_zero_of_notMem_tsupport fun h => by
    have h2 := mem_ball_zero_iff.1 (hR₀ h)
    rw [Real.norm_eq_abs] at h2
    exact h2.not_ge ht
  have hR₀' : 0 < R₀ := (abs_nonneg t₀).trans_lt (not_le.1 fun h => ht₀ (h0 t₀ h))
  have hI {f : ℝ → ℝ} (hf : ∀ t, χ t = 0 → f t = 0) : ∫ t in (-R₀)..R₀, f t = ∫ t, f t := by
    refine intervalIntegral.integral_eq_integral_of_support_subset fun t ht => ?_
    have h1 := abs_lt.1 (not_le.1 fun h => ht (hf t (h0 t h)))
    exact ⟨h1.1, h1.2.le⟩
  set c := ∫ t, χ t
  -- the weight
  set T' := max T R₀
  set κ := (|M| + ε) * (1 + T' ^ 2)
  have hκ0 : 0 < κ := by positivity
  have hκ {t : ℝ} (ht : |t| ≤ T') : |M| + ε ≤ κ / (1 + t ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith [sq_le_sq' (abs_le.1 ht).1 (abs_le.1 ht).2])
      (by positivity)
  have hA (σ : ℝ) : ContDiff ℝ 1 fun t => σ * Real.arctan t :=
    contDiff_const.mul Real.contDiff_arctan
  have hA' (σ t : ℝ) : deriv (fun t => σ * Real.arctan t) t = σ / (1 + t ^ 2) := by
    rw [deriv_const_mul _ (Real.differentiableAt_arctan t), Real.deriv_arctan, mul_one_div]
  have hM' {σ : ℝ} (hσ : |σ| = κ) (t : ℝ) : |σ * Real.arctan t| ≤ κ * (Real.pi / 2) := by
    rw [abs_mul, hσ]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan t).le,
      (Real.arctan_lt_pi_div_two t).le⟩) hκ0.le
  set C := Real.exp (4 * (κ * (Real.pi / 2))) / ε
  refine ⟨C * (2 / c ^ 2 + ε⁻¹), by positivity, fun {l ν} hl hlM hl₁ hl₂ hν hνc => ?_⟩
  obtain ⟨R, hR, h1, h2, h3, h4⟩ := exists_intervalIntegral_eq hνc l R₀
  obtain ⟨s, hs, h5⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg (μ := volume) (a := -R₀)
    (b := R₀) hν.continuous.continuousOn (hχ.intervalIntegrable _ _) fun t _ => hχ0 t
  rw [uIcc_of_le (by linarith)] at hs
  rw [hI fun t ht => by rw [ht, mul_zero], hI fun t ht => ht] at h5
  have h6 (t : ℝ) : -|M| ≤ l t ∧ l t ≤ |M| := abs_le.1 ((hlM t).trans (le_abs_self M))
  have h7 := integral_sq_le_of_le_add_deriv hν hl (hA κ) (a := s) (b := R) (by linarith [hs.2]) hε
    (hM' (abs_of_pos hκ0)) fun t ht => by
      rw [hA']
      obtain h | h := le_total T t
      · have : 0 ≤ κ / (1 + t ^ 2) := by positivity
        linarith [hl₁ t h]
      · linarith [h6 t, hκ (abs_le.2 ⟨by linarith [ht.1, hs.1, le_max_right T R₀],
          h.trans (le_max_left T R₀)⟩)]
  have h8 := integral_sq_le_of_add_deriv_le hν hl (hA (-κ)) (a := -R) (b := s)
    (by linarith [hs.1]) hε (hM' (by rw [abs_neg, abs_of_pos hκ0])) fun t ht => by
      rw [hA', neg_div]
      obtain h | h := le_total t (-T)
      · have : 0 ≤ κ / (1 + t ^ 2) := by positivity
        linarith [hl₂ t h]
      · linarith [h6 t, hκ (abs_le.2 ⟨by linarith [le_max_left T R₀],
          by linarith [ht.2, hs.2, le_max_right T R₀]⟩)]
  have i1 : Continuous fun t => ν t ^ 2 := hν.continuous.pow 2
  have i2 : Continuous fun t => (deriv ν t + l t * ν t) ^ 2 :=
    (hν.continuous_deriv_one.add (hl.mul hν.continuous)).pow 2
  rw [← h3, ← h4, h5, ← intervalIntegral.integral_add_adjacent_intervals
    (i1.intervalIntegrable (-R) s) (i1.intervalIntegrable s R),
    ← intervalIntegral.integral_add_adjacent_intervals (i2.intervalIntegrable (-R) s)
      (i2.intervalIntegrable s R)]
  have h9 : 0 ≤ ∫ t in (-R)..s, (deriv ν t + l t * ν t) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith [hs.1]) fun t _ => sq_nonneg _
  have h10 : 0 ≤ ∫ t in s..R, (deriv ν t + l t * ν t) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith [hs.2]) fun t _ => sq_nonneg _
  set G := ∫ t in (-R)..s, (deriv ν t + l t * ν t) ^ 2
  set G' := ∫ t in s..R, (deriv ν t + l t * ν t) ^ 2
  have hC : 0 < C := by positivity
  calc _ ≤ C * (ν s ^ 2 + ε⁻¹ * G) + C * (ν s ^ 2 + ε⁻¹ * G') := add_le_add h8 h7
    _ = C * (2 / c ^ 2 * (ν s * c) ^ 2 + ε⁻¹ * (G + G')) := by
        field_simp
        ring
    _ ≤ C * ((2 / c ^ 2 + ε⁻¹) * (ν s * c) ^ 2 + (2 / c ^ 2 + ε⁻¹) * (G + G')) := by
        gcongr
        · exact le_add_of_nonneg_right (by positivity)
        · exact le_add_of_nonneg_left (by positivity)
    _ = _ := by ring

end SemilinearFlow
