import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Sums over integers as integrals of holomorphic functions

The sum of the values of a holomorphic function at consecutive integers is an integral over a
rectangle around them, against the kernel `1 / (exp (2πiw) - 1)`.  So it is close to the integral
along the upper side of the rectangle.

## Main definitions

* `ComplementaryLemmas.latticeKernel`: the kernel.

## Main results

* `ComplementaryLemmas.sum_eq_integral_latticeKernel`: the sum as an integral.
* `ComplementaryLemmas.norm_sum_sub_integral_le`: the distance from the integral along the upper side.
-/

noncomputable section

open Complex Filter Topology Set intervalIntegral
open scoped Real Interval

namespace ComplementaryLemmas

/-- The function `1 / (exp (2πiw) - 1)`, with a simple pole at each integer. -/
def latticeKernel (w : ℂ) : ℂ := (exp (2 * π * I * w) - 1)⁻¹

theorem norm_exp_two_pi (x y : ℝ) : ‖exp (2 * π * I * (x + y * I))‖ = Real.exp (-(2 * π * y)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [mul_re, mul_im]

theorem exp_two_pi_add_one (w : ℂ) : exp (2 * π * I * (w + 1)) = exp (2 * π * I * w) := by
  rw [mul_add, mul_one, exp_add, exp_two_pi_mul_I, mul_one]

theorem exp_two_pi_sub_one_ne_zero {x y : ℝ} (hy : y ≠ 0) :
    exp (2 * π * I * (x + y * I)) - 1 ≠ 0 := fun h => by
  have h1 := norm_exp_two_pi x y
  rw [sub_eq_zero.1 h, norm_one, eq_comm, Real.exp_eq_one_iff, neg_eq_zero] at h1
  exact hy ((mul_eq_zero.1 h1).resolve_left (by positivity))

theorem continuous_latticeKernel_line {y : ℝ} (hy : y ≠ 0) :
    Continuous fun x : ℝ => latticeKernel (x + y * I) :=
  Continuous.inv₀ (by fun_prop) fun _ => exp_two_pi_sub_one_ne_zero hy

theorem hasDerivAt_exp_two_pi (c : ℂ) (y x : ℝ) : HasDerivAt (fun x : ℝ => exp (c * (x + y * I)))
    (exp (c * (x + y * I)) * c) x := by
  have h : HasDerivAt (fun x : ℂ => exp (c * (x + y * I))) (exp (c * (x + y * I)) * c) (x : ℂ) := by
    simpa using (((hasDerivAt_id (x : ℂ)).add_const (y * I)).const_mul c).cexp
  exact h.comp_ofReal

/-- The integral of the kernel over a period above the real axis. -/
theorem integral_latticeKernel_of_pos {y : ℝ} (hy : 0 < y) (a : ℝ) :
    ∫ x in a..a + 1, latticeKernel (x + y * I) = -1 := by
  have hc : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  have hm : ∀ x : ℝ, 1 - exp (2 * π * I * (x + y * I)) ∈ slitPlane := fun x => Or.inl (by
    have h1 := norm_exp_two_pi x y
    have h2 : Real.exp (-(2 * π * y)) < 1 := Real.exp_lt_one_iff.2 (by
      have := Real.pi_pos
      nlinarith [mul_pos this hy])
    have h3 := re_le_norm (exp (2 * π * I * (x + y * I)))
    rw [sub_re, one_re]
    linarith)
  have hd : ∀ x ∈ uIcc a (a + 1), HasDerivAt (fun x : ℝ => -(x : ℂ) +
      log (1 - exp (2 * π * I * (x + y * I))) / (2 * π * I)) (latticeKernel (x + y * I)) x :=
    fun x _ => by
      refine ((hasDerivAt_id (x : ℂ)).comp_ofReal.neg.add
        ((((hasDerivAt_exp_two_pi _ y x).const_sub 1).clog_real (hm x)).div_const _)).congr_deriv ?_
      have h1 := slitPlane_ne_zero (hm x)
      have h2 : exp (2 * π * I * (x + y * I)) - 1 ≠ 0 := exp_two_pi_sub_one_ne_zero hy.ne'
      rw [latticeKernel]
      generalize exp (2 * π * I * (x + y * I)) = e at h1 h2 ⊢
      field_simp
      ring
  rw [integral_eq_sub_of_hasDerivAt hd
    ((continuous_latticeKernel_line hy.ne').intervalIntegrable _ _)]
  have h4 : exp (2 * π * I * ((a + 1 : ℝ) + y * I)) = exp (2 * π * I * (a + y * I)) := by
    rw [← exp_two_pi_add_one (a + y * I)]
    push_cast
    ring_nf
  rw [h4]
  push_cast
  ring

theorem latticeKernel_neg {x y : ℝ} (hy : y ≠ 0) :
    latticeKernel ((-x : ℝ) + (-y : ℝ) * I) = -1 - latticeKernel (x + y * I) := by
  have h3 : exp (2 * π * I * ((-x : ℝ) + (-y : ℝ) * I)) = (exp (2 * π * I * (x + y * I)))⁻¹ := by
    rw [← exp_neg]
    push_cast
    ring_nf
  have h4 : exp (2 * π * I * (x + y * I)) - 1 ≠ 0 := exp_two_pi_sub_one_ne_zero hy
  have h5 := exp_ne_zero (2 * π * I * (x + y * I))
  rw [latticeKernel, latticeKernel, h3]
  generalize exp (2 * π * I * (x + y * I)) = e at h4 h5 ⊢
  have h6 : e⁻¹ - 1 ≠ 0 := fun h => h4 (by rw [inv_eq_one.1 (sub_eq_zero.1 h), sub_self])
  have h7 : 1 - e ≠ 0 := fun h => h4 (by rw [← neg_sub, h, neg_zero])
  field_simp
  ring

/-- The integral of the kernel over a period below the real axis. -/
theorem integral_latticeKernel_of_neg {y : ℝ} (hy : y < 0) (a : ℝ) :
    ∫ x in a..a + 1, latticeKernel (x + y * I) = 0 := by
  have h1 := integral_latticeKernel_of_pos (neg_pos.2 hy) (-a - 1)
  have h2 : ∀ x : ℝ, latticeKernel (x + y * I) = -1 - latticeKernel ((-x : ℝ) + (-y : ℝ) * I) :=
    fun x => by rw [latticeKernel_neg hy.ne, sub_sub_cancel]
  have hi : IntervalIntegrable (fun x : ℝ => latticeKernel ((-x : ℝ) + (-y : ℝ) * I))
      MeasureTheory.volume a (a + 1) :=
    ((continuous_latticeKernel_line (neg_ne_zero.2 hy.ne)).comp
      continuous_neg).intervalIntegrable _ _
  rw [integral_congr fun x _ => h2 x, integral_sub intervalIntegrable_const hi,
    integral_comp_neg fun x : ℝ => latticeKernel (x + (-y : ℝ) * I), neg_add',
    ← sub_add_cancel (-a) 1, add_sub_cancel_right, h1]
  simp

/-- The difference quotient of `exp (2πiw)` at an integer has no zero near it. -/
theorem dslope_exp_two_pi_ne_zero (k : ℤ) {w : ℂ} (hw : |w.re - k| < 1) :
    dslope (fun w => exp (2 * π * I * w)) k w ≠ 0 := by
  have hk : exp (2 * π * I * k) = 1 := exp_eq_one_iff.2 ⟨k, by ring⟩
  have hc : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  rcases eq_or_ne w k with rfl | h
  · have h1 : HasDerivAt (fun w => exp (2 * π * I * w)) (exp (2 * π * I * k) * (2 * π * I))
        (k : ℂ) := by
      simpa using ((hasDerivAt_id (k : ℂ)).const_mul (2 * π * I)).cexp
    rw [dslope_same, h1.deriv, hk, one_mul]
    exact hc
  · rw [dslope_of_ne _ h, slope_def_field, hk]
    refine div_ne_zero (fun h1 => ?_) (sub_ne_zero.2 h)
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (sub_eq_zero.1 h1)
    have h2 : w = n := by
      rw [mul_comm (n : ℂ)] at hn
      exact mul_left_cancel₀ hc hn
    rw [h2, intCast_re, ← Int.cast_sub, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt,
      Int.abs_lt_one_iff, sub_eq_zero] at hw
    exact h (by rw [h2, hw])

/-- The kernel on the vertical lines halfway between the integers. -/
theorem latticeKernel_half {s : ℝ} {k : ℤ} (hs : s = k - 1 / 2) (y : ℝ) :
    latticeKernel (s + y * I) = ((-(1 + Real.exp (-(2 * π * y)))⁻¹ : ℝ) : ℂ) := by
  have h : exp (2 * π * I * (s + y * I)) = -exp (-(2 * π * y)) := by
    have h1 : 2 * π * I * ((k - 1 / 2 : ℝ) + y * I) =
        k * (2 * π * I) + -(π * I) + -(2 * π * y) := by
      push_cast
      linear_combination 2 * π * y * I_sq
    rw [hs, h1, exp_add, exp_add, exp_int_mul_two_pi_mul_I, exp_neg (π * I), exp_pi_mul_I, one_mul,
      inv_neg, inv_one, neg_one_mul]
  rw [latticeKernel, h]
  push_cast
  rw [← inv_neg]
  ring_nf

theorem continuous_latticeKernel_half {s : ℝ} {k : ℤ} (hs : s = k - 1 / 2) :
    Continuous fun y : ℝ => latticeKernel (s + y * I) := by
  simp only [latticeKernel_half hs]
  exact continuous_ofReal.comp
    (Continuous.inv₀ (by fun_prop) fun y => (by positivity : 1 + Real.exp (-(2 * π * y)) ≠ 0)).neg

/-- **The value of a holomorphic function at an integer as an integral around it.** -/
theorem eq_integral_latticeKernel {H : ℂ → ℂ} {k : ℤ} {s y₁ y₂ : ℝ} (hs : s = k - 1 / 2)
    (h1 : y₁ < 0) (h2 : 0 < y₂) (hH : DifferentiableOn ℂ H ([[s, s + 1]] ×ℂ [[y₁, y₂]])) :
    H k = (∫ x in s..s + 1, H (x + y₁ * I) * latticeKernel (x + y₁ * I)) -
      (∫ x in s..s + 1, H (x + y₂ * I) * latticeKernel (x + y₂ * I)) +
      I * (∫ y in y₁..y₂, H ((s + 1 : ℝ) + y * I) * latticeKernel ((s + 1 : ℝ) + y * I)) -
      I * ∫ y in y₁..y₂, H (s + y * I) * latticeKernel (s + y * I) := by
  have hs' : s + 1 = (k + 1 : ℤ) - 1 / 2 := by
    push_cast
    linarith
  set R := [[s, s + 1]] ×ℂ [[y₁, y₂]] with hR
  have hRe : ∀ w ∈ R, |w.re - k| < 1 := fun w hw => by
    have h3 : w.re ∈ [[s, s + 1]] := hw.1
    rw [uIcc_of_le (by linarith)] at h3
    exact abs_lt.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hRk : R ∈ 𝓝 (k : ℂ) := by
    rw [hR, uIcc_of_le (by linarith : s ≤ s + 1), uIcc_of_le (by linarith : y₁ ≤ y₂)]
    exact inter_mem
      (continuous_re.continuousAt (Icc_mem_nhds (by simp [hs])
        (by simp only [hs, intCast_re]; linarith)))
      (continuous_im.continuousAt (Icc_mem_nhds (by simpa) (by simpa)))
  have hd : DifferentiableOn ℂ
      (fun w => dslope H k w / dslope (fun w => exp (2 * π * I * w)) k w) R :=
    ((differentiableOn_dslope hRk).2 hH).div ((differentiableOn_dslope hRk).2 (by fun_prop))
      fun w hw => dslope_exp_two_pi_ne_zero k (hRe w hw)
  have hg : ∀ w : ℂ, w ≠ k → dslope H k w / dslope (fun w => exp (2 * π * I * w)) k w =
      H w * latticeKernel w - H k * latticeKernel w := fun w hw => by
    have hk : exp (2 * π * I * k) = 1 := exp_eq_one_iff.2 ⟨k, by ring⟩
    rw [dslope_of_ne _ hw, dslope_of_ne _ hw, slope_def_field, slope_def_field, hk,
      div_div_div_cancel_right₀ (sub_ne_zero.2 hw), latticeKernel, div_eq_mul_inv, sub_mul]
  have h := integral_boundary_rect_eq_zero_of_differentiableOn _ ⟨s, y₁⟩ ⟨s + 1, y₂⟩ hd
  dsimp only at h
  have split : ∀ (c : ℝ → ℂ) (a b : ℝ), ContinuousOn (fun t => H (c t)) [[a, b]] →
      Continuous (fun t => latticeKernel (c t)) → (∀ t, c t ≠ k) →
      ∫ t in a..b, dslope H k (c t) / dslope (fun w => exp (2 * π * I * w)) k (c t) =
        (∫ t in a..b, H (c t) * latticeKernel (c t)) - H k * ∫ t in a..b, latticeKernel (c t) :=
    fun c a b c1 c2 hc => by
      rw [← integral_const_mul, ← integral_sub (c1.fun_mul c2.continuousOn).intervalIntegrable
        ((c2.const_mul _).intervalIntegrable _ _)]
      exact integral_congr fun t _ => hg _ (hc t)
  have hor : ∀ y ∈ [[y₁, y₂]], y ≠ 0 → _ := fun y hy hy0 => split (fun x => x + y * I) s (s + 1)
    (hH.continuousOn.comp (by fun_prop) fun x hx => ⟨by simpa using hx, by simpa using hy⟩)
    (continuous_latticeKernel_line hy0) fun x hx => hy0 (by simpa using congrArg im hx)
  have ver : ∀ x ∈ [[s, s + 1]], ∀ m : ℤ, x = m - 1 / 2 → _ := fun x hx m hm =>
    split (fun y => x + y * I) y₁ y₂
      (hH.continuousOn.comp (by fun_prop) fun y hy => ⟨by simpa using hx, by simpa using hy⟩)
      (continuous_latticeKernel_half hm) fun y hy => by
        have h3 : x = k := by simpa using congrArg re hy
        rw [hm] at h3
        have h4 : (2 * m - 1 : ℤ) = 2 * k := by
          have h5 : (2 * m - 1 : ℝ) = 2 * k := by linarith
          exact_mod_cast h5
        omega
  rw [hor y₁ left_mem_uIcc h1.ne, hor y₂ right_mem_uIcc h2.ne', ver s left_mem_uIcc k hs,
    ver (s + 1) right_mem_uIcc (k + 1) hs', integral_latticeKernel_of_pos h2,
    integral_latticeKernel_of_neg h1] at h
  simp only [latticeKernel_half hs, latticeKernel_half hs', smul_eq_mul] at h ⊢
  linear_combination -h

/-- **A sum over integers as an integral around them.** -/
theorem sum_eq_integral_latticeKernel {H : ℂ → ℂ} {a b : ℕ} (hab : a ≤ b) {y₁ y₂ : ℝ} (h1 : y₁ < 0)
    (h2 : 0 < y₂) (hH : DifferentiableOn ℂ H (Icc (a - 1 / 2 : ℝ) (b - 1 / 2) ×ℂ Icc y₁ y₂)) :
    ∑ k ∈ Finset.Ico a b, H k =
      (∫ x in (a - 1 / 2 : ℝ)..b - 1 / 2, H (x + y₁ * I) * latticeKernel (x + y₁ * I)) -
      (∫ x in (a - 1 / 2 : ℝ)..b - 1 / 2, H (x + y₂ * I) * latticeKernel (x + y₂ * I)) +
      I * (∫ y in y₁..y₂, H ((b - 1 / 2 : ℝ) + y * I) * latticeKernel ((b - 1 / 2 : ℝ) + y * I)) -
      I * ∫ y in y₁..y₂, H ((a - 1 / 2 : ℝ) + y * I) * latticeKernel ((a - 1 / 2 : ℝ) + y * I) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hb : (a : ℝ) ≤ b := Nat.cast_le.2 hab
    have e : ((b + 1 : ℕ) : ℝ) - 1 / 2 = b - 1 / 2 + 1 := by
      push_cast
      ring
    rw [e] at hH ⊢
    have hi : ∀ y ∈ Icc y₁ y₂, y ≠ 0 → ∀ c d : ℝ, a - 1 / 2 ≤ c → c ≤ d → d ≤ b - 1 / 2 + 1 →
        IntervalIntegrable (fun x : ℝ => H (x + y * I) * latticeKernel (x + y * I))
          MeasureTheory.volume c d := fun y hy hy0 c d hc hcd hd =>
      ((hH.continuousOn.comp (by fun_prop) fun x hx => ⟨by
        rw [uIcc_of_le hcd] at hx
        rw [mem_preimage, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
        exact ⟨hc.trans hx.1, hx.2.trans hd⟩, by simpa using hy⟩).mul
          (continuous_latticeKernel_line hy0).continuousOn).intervalIntegrable
    have h3 := eq_integral_latticeKernel (H := H) (k := b) (s := b - 1 / 2) (by push_cast; rfl) h1
      h2 (hH.mono fun w hw => by
        rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)] at hw
        exact ⟨⟨by linarith [hw.1.1], hw.1.2⟩, hw.2⟩)
    rw [Finset.sum_Ico_succ_top hab, ih (hH.mono fun w hw =>
      ⟨⟨hw.1.1, by linarith [hw.1.2]⟩, hw.2⟩), ← integral_add_adjacent_intervals
        (hi y₁ ⟨le_rfl, by linarith⟩ h1.ne (a - 1 / 2) (b - 1 / 2) le_rfl (by linarith)
          (by linarith))
        (hi y₁ ⟨le_rfl, by linarith⟩ h1.ne (b - 1 / 2) (b - 1 / 2 + 1) (by linarith) (by linarith)
          le_rfl),
      ← integral_add_adjacent_intervals
        (hi y₂ ⟨by linarith, le_rfl⟩ h2.ne' (a - 1 / 2) (b - 1 / 2) le_rfl (by linarith)
          (by linarith))
        (hi y₂ ⟨by linarith, le_rfl⟩ h2.ne' (b - 1 / 2) (b - 1 / 2 + 1) (by linarith) (by linarith)
          le_rfl)]
    push_cast at h3 ⊢
    linear_combination h3

theorem norm_latticeKernel_le_of_neg {x y : ℝ} (hy : y < 0) :
    ‖latticeKernel (x + y * I)‖ ≤ (Real.exp (-(2 * π * y)) - 1)⁻¹ := by
  have h0 : 0 < -(2 * π * y) := by
    have := mul_neg_of_pos_of_neg Real.two_pi_pos hy
    linarith
  have h1 := norm_sub_norm_le (exp (2 * π * I * (x + y * I))) 1
  rw [norm_exp_two_pi, norm_one] at h1
  rw [latticeKernel, norm_inv]
  exact inv_anti₀ (by linarith [Real.add_one_lt_exp h0.ne']) h1

theorem norm_latticeKernel_add_one_le {x y : ℝ} (hy : 0 < y) :
    ‖latticeKernel (x + y * I) + 1‖ ≤ (Real.exp (2 * π * y) - 1)⁻¹ := by
  have h0 : 0 < 2 * π * y := mul_pos Real.two_pi_pos hy
  have h1 : latticeKernel (x + y * I) + 1 = -latticeKernel ((-x : ℝ) + (-y : ℝ) * I) := by
    rw [latticeKernel_neg hy.ne']
    ring
  rw [h1, norm_neg]
  exact (norm_latticeKernel_le_of_neg (neg_neg_of_pos hy)).trans_eq (by ring_nf)

theorem norm_latticeKernel_half_le {s : ℝ} {k : ℤ} (hs : s = k - 1 / 2) (y : ℝ) :
    ‖latticeKernel (s + y * I)‖ ≤ 1 := by
  rw [latticeKernel_half hs, norm_real, norm_neg, norm_inv, Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (-(2 * π * y))])

/-- **A sum over integers against an integral.** -/
theorem norm_sum_sub_integral_le {H : ℂ → ℂ} {a b : ℕ} (hab : a ≤ b) {y₁ y₂ M₁ M₂ M₃ : ℝ}
    (h1 : y₁ < 0) (h2 : 0 < y₂)
    (hH : DifferentiableOn ℂ H (Icc (a - 1 / 2 : ℝ) (b - 1 / 2) ×ℂ Icc y₁ y₂))
    (hM₁ : ∀ x ∈ Icc (a - 1 / 2 : ℝ) (b - 1 / 2), ‖H (x + y₁ * I)‖ ≤ M₁)
    (hM₂ : ∀ x ∈ Icc (a - 1 / 2 : ℝ) (b - 1 / 2), ‖H (x + y₂ * I)‖ ≤ M₂)
    (hM₃ : ∀ y ∈ Icc y₁ y₂,
      ‖H ((a - 1 / 2 : ℝ) + y * I)‖ ≤ M₃ ∧ ‖H ((b - 1 / 2 : ℝ) + y * I)‖ ≤ M₃) :
    ‖∑ k ∈ Finset.Ico a b, H k - ∫ x in (a - 1 / 2 : ℝ)..b - 1 / 2, H (x + y₂ * I)‖ ≤
      (b - a) * (M₁ * (Real.exp (-(2 * π * y₁)) - 1)⁻¹ + M₂ * (Real.exp (2 * π * y₂) - 1)⁻¹) +
        2 * (y₂ - y₁) * M₃ := by
  have hb : (a : ℝ) ≤ b := Nat.cast_le.2 hab
  have hi : ContinuousOn (fun x : ℝ => H (x + y₂ * I)) [[a - 1 / 2, b - 1 / 2]] :=
    hH.continuousOn.comp (by fun_prop) fun x hx => ⟨by
      rw [uIcc_of_le (by linarith)] at hx
      simpa only [mem_preimage, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero] using
        hx,
      by simp; linarith⟩
  have hi' := hi.fun_mul (continuous_latticeKernel_line h2.ne').continuousOn
  have e : (∫ x in (a - 1 / 2 : ℝ)..b - 1 / 2, H (x + y₂ * I) * latticeKernel (x + y₂ * I)) =
      (∫ x in (a - 1 / 2 : ℝ)..b - 1 / 2, H (x + y₂ * I) * (latticeKernel (x + y₂ * I) + 1)) -
      ∫ x in (a - 1 / 2 : ℝ)..b - 1 / 2, H (x + y₂ * I) := by
    simp only [mul_add, mul_one]
    rw [integral_add hi'.intervalIntegrable hi.intervalIntegrable, add_sub_cancel_right]
  rw [sum_eq_integral_latticeKernel hab h1 h2 hH, e]
  have b1 := norm_integral_le_of_norm_le_const (a := a - 1 / 2) (b := b - 1 / 2)
    (f := fun x : ℝ => H (x + y₁ * I) * latticeKernel (x + y₁ * I))
    (C := M₁ * (Real.exp (-(2 * π * y₁)) - 1)⁻¹) fun x hx => by
      rw [uIoc_of_le (by linarith)] at hx
      rw [norm_mul]
      exact mul_le_mul (hM₁ x ⟨hx.1.le, hx.2⟩) (norm_latticeKernel_le_of_neg h1) (norm_nonneg _)
        ((norm_nonneg _).trans (hM₁ x ⟨hx.1.le, hx.2⟩))
  have b2 := norm_integral_le_of_norm_le_const (a := a - 1 / 2) (b := b - 1 / 2)
    (f := fun x : ℝ => H (x + y₂ * I) * (latticeKernel (x + y₂ * I) + 1))
    (C := M₂ * (Real.exp (2 * π * y₂) - 1)⁻¹) fun x hx => by
      rw [uIoc_of_le (by linarith)] at hx
      rw [norm_mul]
      exact mul_le_mul (hM₂ x ⟨hx.1.le, hx.2⟩) (norm_latticeKernel_add_one_le h2) (norm_nonneg _)
        ((norm_nonneg _).trans (hM₂ x ⟨hx.1.le, hx.2⟩))
  have b3 : ∀ (s : ℝ) (k : ℤ), s = k - 1 / 2 → (∀ y ∈ Icc y₁ y₂, ‖H (s + y * I)‖ ≤ M₃) →
      ‖∫ y in y₁..y₂, H (s + y * I) * latticeKernel (s + y * I)‖ ≤ M₃ * |y₂ - y₁| :=
    fun s k hs hs' => norm_integral_le_of_norm_le_const fun y hy => by
      rw [uIoc_of_le (by linarith)] at hy
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_latticeKernel_half_le hs y)).trans
        (hs' y ⟨hy.1.le, hy.2⟩)
  have b4 := b3 (a - 1 / 2) a (by push_cast; rfl) fun y hy => (hM₃ y hy).1
  have b5 := b3 (b - 1 / 2) b (by push_cast; rfl) fun y hy => (hM₃ y hy).2
  rw [abs_of_nonneg (by linarith)] at b1 b2 b4 b5
  have t : ∀ A B C D E : ℂ, A - (B - C) + I * D - I * E - C = A - B + (I * D - I * E) :=
    fun A B C D E => by ring
  rw [t]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_)
  rw [norm_mul, norm_mul, norm_I, one_mul, one_mul]
  refine (add_le_add (add_le_add b1 b2) (add_le_add b5 b4)).trans_eq ?_
  ring

end ComplementaryLemmas
