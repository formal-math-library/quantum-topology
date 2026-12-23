import Canon.Lemmas.EichlerIntegral.GeneratingFunction
import Canon.Lemmas.EichlerIntegral.SectorRotation
import Canon.Lemmas.EichlerIntegral.SymmetricRectangle
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Gaussian ray integrals of the generating function

For a function `ψ` on `ℤ/M` of sum `0`, the integral of `exp (-b v²) v ^ j gen ψ (-i v)` along a
ray from `0` is holomorphic in `b`, and two rays on either side of the positive axis differ by
the sum of the residues at the poles `2 π n / M`.

## Main results

* `EichlerIntegral.differentiableOn_rayIntegral`
* `EichlerIntegral.rayIntegral_sub_rayIntegral`
-/

noncomputable section

open Complex Filter Topology MeasureTheory Set

namespace EichlerIntegral

variable {M : ℕ} [NeZero M] {j : ℕ} (ψ : ZMod M → ℂ)

/-- The integrand `exp (-b v²) v ^ j gen ψ (-i v)`. -/
def kernel (j : ℕ) (b v : ℂ) : ℂ := cexp (-b * v ^ 2) * v ^ j * gen ψ (-I * v)

/-- The integral of the kernel along the ray at angle `β`. -/
def rayIntegral (j : ℕ) (β : ℝ) (b : ℂ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), kernel ψ j b (cexp (β * I) * s) * cexp (β * I)

/-- The real part of a point of a ray. -/
theorem exp_ofReal_mul_I_mul_re (β s : ℝ) : (cexp (β * I) * s).re = Real.cos β * s := by
  simp [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]

/-- The imaginary part of a point of a ray. -/
theorem exp_ofReal_mul_I_mul_im (β s : ℝ) : (cexp (β * I) * s).im = Real.sin β * s := by
  simp [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]

/-- A bound of the generating function on a half plane. -/
theorem norm_gen_le {ε : ℝ} (hε : 0 < ε) {s : ℂ} (hs : ε ≤ s.re) :
    ‖gen ψ s‖ ≤ (∑ r, ‖ψ r‖) / (1 - Real.exp (-(M * ε))) := by
  have hMε := mul_pos (natCast_pos' (M := M)) hε
  have h1 : 0 < 1 - Real.exp (-(M * ε)) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    linarith
  rw [gen, norm_div]
  refine div_le_div₀ (Finset.sum_nonneg fun r _ => norm_nonneg _) ?_ h1 ?_
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [norm_mul, norm_exp]
    refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
    rw [neg_mul, neg_re, mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) r.val) (hε.le.trans hs)
    linarith
  · refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [norm_one, norm_exp, sub_le_sub_iff_left, Real.exp_le_exp]
    simpa using mul_le_mul_of_nonneg_left hs (natCast_pos' (M := M)).le

/-- The generating function is bounded on a line through `0` that is not real. -/
theorem exists_norm_gen_ray_le (hm : ∑ r, ψ r = 0) {p : ℂ} (hp : ∀ r, ψ (-r) = p * ψ r)
    (h0 : ψ 0 = 0) {β : ℝ} (hβ : Real.sin β ≠ 0) :
    ∃ C, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ‖gen ψ (-I * (cexp (β * I) * s))‖ ≤ C := by
  have habs : 0 < |Real.sin β| := abs_pos.2 hβ
  obtain ⟨C, hC0, hC⟩ := exists_norm_gen_le_cone ψ hm habs
  refine ⟨max C (‖p‖ * C), le_max_of_le_left hC0, fun s hs => ?_⟩
  have hne : -I * (cexp (β * I) * s) ≠ 0 :=
    mul_ne_zero (by simp) (mul_ne_zero (Complex.exp_ne_zero _) (ofReal_ne_zero.2 hs.ne'))
  have hre : (-I * (cexp (β * I) * s)).re = Real.sin β * s := by
    rw [neg_mul, neg_re, I_mul_re, exp_ofReal_mul_I_mul_im, neg_neg]
  have him : |Real.sin β| * |(-I * (cexp (β * I) * s)).im| ≤ |Real.sin β| * s := by
    refine mul_le_mul_of_nonneg_left ?_ habs.le
    rw [neg_mul, neg_im, I_mul_im, exp_ofReal_mul_I_mul_re, abs_neg, abs_mul, abs_of_pos hs]
    exact mul_le_of_le_one_left hs.le (Real.abs_cos_le_one β)
  rcases lt_or_gt_of_ne hβ with h | h
  · have hh := hC (-(-I * (cexp (β * I) * s)))
      (by rw [neg_re, hre, neg_im, abs_neg]; rw [abs_of_neg h] at him ⊢; linarith)
      (neg_ne_zero.2 hne)
    have hg := gen_neg ψ hp h0 (-(-I * (cexp (β * I) * s)))
    rw [neg_neg] at hg
    rw [hg, norm_mul, norm_neg]
    exact le_max_of_le_right (mul_le_mul_of_nonneg_left hh (norm_nonneg p))
  · exact le_max_of_le_left (hC _ (by rw [hre]; rw [abs_of_pos h] at him ⊢; linarith) hne)

/-- A Gaussian factor with one power of the variable decays exponentially. -/
theorem norm_exp_mul_pow_le (hj : j ≤ 1) {b v : ℂ} {a : ℝ} (ha : 0 < a)
    (h : a * ‖v‖ ^ 2 ≤ (b * v ^ 2).re) :
    ‖cexp (-b * v ^ 2) * v ^ j‖ ≤ Real.exp (1 / a) * Real.exp (-‖v‖) := by
  rw [norm_mul, norm_exp, norm_pow, neg_mul, neg_re]
  have hv : ‖v‖ ^ j ≤ Real.exp ‖v‖ := by
    interval_cases j
    · simp [Real.one_le_exp (norm_nonneg v)]
    · rw [pow_one]
      linarith [Real.add_one_le_exp ‖v‖]
  calc Real.exp (-(b * v ^ 2).re) * ‖v‖ ^ j ≤ Real.exp (-(b * v ^ 2).re) * Real.exp ‖v‖ :=
        mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le
    _ ≤ Real.exp (1 / a) * Real.exp (-‖v‖) := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        have hsq := mul_nonneg ha.le (sq_nonneg (‖v‖ - 1 / a))
        have e : a * (‖v‖ - 1 / a) ^ 2 = a * ‖v‖ ^ 2 - 2 * ‖v‖ + 1 / a := by
          field_simp
          ring
        linarith

/-- The real part of the Gaussian exponent along a ray. -/
theorem re_mul_sq_ray (b : ℂ) (β s : ℝ) :
    (b * (cexp (β * I) * s) ^ 2).re = (b * cexp (2 * β * I)).re * s ^ 2 := by
  rw [mul_pow, ← mul_assoc, ← Complex.exp_nat_mul, ← ofReal_pow, re_mul_ofReal]
  congr 4
  push_cast
  ring

/-- A bound of the generating function on a ray bounds the integrand by an exponential. -/
theorem norm_kernel_le (hj : j ≤ 1) {β C a : ℝ} {b : ℂ} (ha : 0 < a)
    (hb : a ≤ (b * cexp (2 * β * I)).re) (_hC : 0 ≤ C) {s : ℝ} (hs : 0 < s)
    (hg : ‖gen ψ (-I * (cexp (β * I) * s))‖ ≤ C) :
    ‖kernel ψ j b (cexp (β * I) * s)‖ ≤ C * Real.exp (1 / a) * Real.exp (-s) := by
  have hn : ‖cexp (β * I) * s‖ = s := by
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_real, Real.norm_of_nonneg hs.le]
  have h := norm_exp_mul_pow_le hj (b := b) (v := cexp (β * I) * s) ha (by
    rw [hn, re_mul_sq_ray]
    exact mul_le_mul_of_nonneg_right hb (sq_nonneg s))
  rw [hn] at h
  rw [kernel, norm_mul]
  calc _ ≤ Real.exp (1 / a) * Real.exp (-s) * C :=
        mul_le_mul h hg (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The integrand is continuous off the real axis. -/
theorem continuousAt_kernel {b v : ℂ} (hv : v.im ≠ 0) : ContinuousAt (kernel ψ j b) v := by
  refine ContinuousAt.mul (by fun_prop)
    (ContinuousAt.comp (differentiableAt_gen ψ (one_sub_exp_ne_zero ?_)).continuousAt (by fun_prop))
  simpa using hv

/-- The integrand along a ray off the real axis is measurable. -/
theorem aestronglyMeasurable_ray {β : ℝ} (hβ : Real.sin β ≠ 0) (b : ℂ) :
    AEStronglyMeasurable (fun s : ℝ => kernel ψ j b (cexp (β * I) * s) * cexp (β * I))
      (volume.restrict (Ioi 0)) :=
  ContinuousOn.aestronglyMeasurable (fun s hs => ContinuousAt.continuousWithinAt <|
    ContinuousAt.mul (ContinuousAt.comp (continuousAt_kernel ψ
      (by rw [exp_ofReal_mul_I_mul_im]; exact mul_ne_zero hβ hs.ne')) (by fun_prop))
      continuousAt_const) measurableSet_Ioi

/-- The ray integral is holomorphic where it converges absolutely. -/
theorem differentiableOn_rayIntegral (hj : j ≤ 1) (hm : ∑ r, ψ r = 0) {p : ℂ}
    (hp : ∀ r, ψ (-r) = p * ψ r) (h0 : ψ 0 = 0) {β : ℝ} (hβ : Real.sin β ≠ 0) :
    DifferentiableOn ℂ (rayIntegral ψ j β) {b | 0 < (b * cexp (2 * β * I)).re} := by
  intro b hb
  obtain ⟨C, hC0, hC⟩ := exists_norm_gen_ray_le ψ hm hp h0 hβ
  set a := (b * cexp (2 * β * I)).re / 2 with ha
  have ha0 : 0 < a := half_pos hb
  have hopen : IsOpen {z : ℂ | a < (z * cexp (2 * β * I)).re} :=
    isOpen_lt continuous_const (by fun_prop)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen b (half_lt_self (a := (b * cexp (2 * β * I)).re) hb)
  refine (DifferentiableAt.differentiableWithinAt ?_)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (Metric.ball_mem_nhds b hδ)
    (F := fun z (s : ℝ) => kernel ψ j z (cexp (β * I) * s) * cexp (β * I))
    (F' := fun z (s : ℝ) =>
      -(cexp (β * I) * s) ^ 2 * (kernel ψ j z (cexp (β * I) * s) * cexp (β * I)))
    (bound := fun s : ℝ => C * Real.exp (1 / a) * (s ^ 2 * Real.exp (-s)))
    (Eventually.of_forall fun z => aestronglyMeasurable_ray ψ hβ z) ?_ ?_ ?_ ?_ ?_).2.differentiableAt
  · refine ((integrableOn_exp_neg_Ioi 0).const_mul (C * Real.exp (1 / a))).mono'
      (aestronglyMeasurable_ray ψ hβ b)
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_)
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]
    exact norm_kernel_le ψ hj ha0 (by linarith [ha]) hC0 hs (hC s hs)
  · exact ((Continuous.continuousOn (by fun_prop)).aestronglyMeasurable measurableSet_Ioi).mul
      (aestronglyMeasurable_ray ψ hβ b)
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun s hs z hz => ?_
    rw [norm_mul, norm_neg, norm_pow, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_real,
      Real.norm_of_nonneg (le_of_lt hs), norm_mul, norm_exp_ofReal_mul_I, mul_one]
    calc s ^ 2 * ‖kernel ψ j z (cexp (β * I) * s)‖
        ≤ s ^ 2 * (C * Real.exp (1 / a) * Real.exp (-s)) :=
          mul_le_mul_of_nonneg_left (norm_kernel_le ψ hj ha0 (le_of_lt (hball hz)) hC0 hs (hC s hs))
            (sq_nonneg s)
      _ = _ := by ring
  · refine Integrable.const_mul ?_ _
    have h := Real.GammaIntegral_convergent (s := 3) (by norm_num)
    refine h.congr ((ae_restrict_mem measurableSet_Ioi).mono fun s _ => ?_)
    simp only [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  · refine Eventually.of_forall fun s z _ => ?_
    have h := (((((hasDerivAt_id z).neg).mul_const ((cexp (β * I) * s) ^ 2)).cexp.mul_const
      ((cexp (β * I) * s) ^ j)).mul_const (gen ψ (-I * (cexp (β * I) * s)))).mul_const
        (cexp (β * I))
    exact h.congr_deriv (by simp [kernel]; ring)

/-- The position of the `n`-th pole. -/
def pole (M n : ℕ) : ℝ := 2 * Real.pi * n / M

/-- The poles are positive. -/
theorem pole_pos {n : ℕ} (hn : 0 < n) : 0 < pole M n :=
  div_pos (mul_pos Real.two_pi_pos (Nat.cast_pos.2 hn)) natCast_pos'

/-- The denominator in the logarithmic coordinate vanishes in a narrow strip only over poles. -/
theorem exists_eq_log_pole {β : ℝ} (hβ : β < Real.pi / 2) {z : ℂ} (hz : |z.im| ≤ β)
    (h : 1 - cexp (I * M * cexp z) = 0) :
    ∃ n : ℕ, 0 < n ∧ z = (Real.log (pole M n) : ℂ) ∧ Real.exp z.re = pole M n := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (sub_eq_zero.1 h).symm
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have he : cexp z = ((2 * Real.pi * k / M : ℝ) : ℂ) := by
    push_cast
    rw [eq_div_iff hM]
    linear_combination (-I) * hk + ((M : ℂ) * cexp z - 2 * Real.pi * k) * I_sq
  have him := congr_arg Complex.im he
  rw [exp_im, ofReal_im, mul_eq_zero] at him
  have hlt : |z.im| < Real.pi / 2 := hz.trans_lt hβ
  rw [abs_lt] at hlt
  have him0 : z.im = 0 := by
    refine (Real.sin_eq_zero_iff_of_lt_of_lt ?_ ?_).1 (him.resolve_left (Real.exp_ne_zero _)) <;>
      linarith [Real.pi_pos]
  have hre := congr_arg Complex.re he
  rw [exp_re, ofReal_re, him0, Real.cos_zero, mul_one] at hre
  have hk : (0 : ℝ) < k := by
    by_contra hc
    push Not at hc
    have : 2 * Real.pi * k / M ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos Real.two_pi_pos.le hc)
        (Nat.cast_nonneg _)
    linarith [Real.exp_pos z.re]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt (Int.cast_pos.1 hk))
  simp only [Int.cast_natCast] at hre hk
  refine ⟨n, Nat.cast_pos.1 hk, Complex.ext ?_ (by simpa using him0), hre⟩
  rw [ofReal_re, pole, ← hre, Real.log_exp]

/-- The exponential of the logarithm of a pole is the pole. -/
theorem exp_log_pole {n : ℕ} (hn : 0 < n) :
    cexp (Real.log (pole M n) : ℂ) = (pole M n : ℂ) := by
  rw [← ofReal_exp, Real.exp_log (pole_pos hn)]

/-- At a pole the exponential in the denominator is one. -/
theorem exp_I_mul_pole (n : ℕ) : cexp (I * M * (pole M n : ℂ)) = 1 := by
  rw [Complex.exp_eq_one_iff]
  refine ⟨n, ?_⟩
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  rw [pole]
  push_cast
  field_simp

/-- Between two poles the denominator is bounded below. -/
theorem half_le_norm_one_sub {J : ℕ} {φ : ℝ} (hcos : 0 ≤ Real.cos φ) :
    1 / 2 ≤ ‖1 - cexp (I * ((2 * J + 1) * Real.pi : ℝ) * cexp (φ * I))‖ := by
  set Q := (2 * (J : ℝ) + 1) * Real.pi with hQ
  have hQ3 : 3 < Q := by
    rw [hQ]
    nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) J]
  have hz : (I * (Q : ℂ) * cexp (φ * I)) = ((-(Q * Real.sin φ) : ℝ) : ℂ) +
      ((Q * Real.cos φ : ℝ) : ℂ) * I := by
    rw [exp_mul_I]
    push_cast
    linear_combination (Q : ℂ) * Complex.sin φ * I_sq
  rw [hz]
  by_cases hy : 1 ≤ |Q * Real.sin φ|
  · have hn : ‖cexp (((-(Q * Real.sin φ) : ℝ) : ℂ) + ((Q * Real.cos φ : ℝ) : ℂ) * I)‖ =
        Real.exp (-(Q * Real.sin φ)) := by
      rw [norm_exp]
      simp [sin_ofReal_re]
    have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ two_pos h2
    rcases le_abs.1 hy with h | h
    · refine le_trans ?_ (norm_sub_norm_le _ _)
      rw [norm_one, hn]
      linarith [Real.exp_le_exp.2 (neg_le_neg h)]
    · rw [norm_sub_rev]
      refine le_trans ?_ (norm_sub_norm_le _ _)
      rw [norm_one, hn]
      linarith [Real.exp_le_exp.2 h]
  · push Not at hy
    have hcos' : Real.cos (Q * Real.cos φ) ≤ 0 := by
      have hQc : Real.cos Q = -1 := by
        rw [hQ, add_mul, one_mul, Real.cos_add_pi, mul_comm 2 (J : ℝ), mul_assoc,
          Real.cos_nat_mul_two_pi]
      have hd : Q - 1 ≤ Q * Real.cos φ ∧ Q * Real.cos φ ≤ Q := by
        refine ⟨?_, mul_le_of_le_one_right (by linarith) (Real.cos_le_one φ)⟩
        have hs : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
        have h1 : 1 - Real.cos φ ≤ Real.sin φ ^ 2 := by nlinarith [Real.cos_le_one φ]
        have h2 : (Q * Real.sin φ) ^ 2 ≤ 1 := by nlinarith [abs_lt.1 hy]
        nlinarith [mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ Q by linarith)]
      obtain ⟨δ, hδ, hδ'⟩ : ∃ δ, Q * Real.cos φ = Q - δ ∧ (0 ≤ δ ∧ δ ≤ 1) :=
        ⟨Q - Q * Real.cos φ, by ring, by linarith, by linarith⟩
      have hsQ : Real.sin Q = 0 := by
        rw [hQ]
        have := Real.sin_nat_mul_pi (2 * J + 1)
        push_cast at this
        exact this
      rw [hδ, Real.cos_sub, hQc, hsQ, zero_mul, add_zero, neg_one_mul, neg_nonpos]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
    refine le_trans ?_ (le_trans (le_abs_self _) (abs_re_le_norm _))
    rw [sub_re, one_re, exp_re]
    simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
      mul_one, sub_self, add_zero, zero_add]
    have := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-(Q * Real.sin φ))).le hcos'
    linarith

/-- The numerator grows at most exponentially. -/
theorem norm_num_le {v : ℂ} :
    ‖num ψ (-I * v)‖ ≤ (∑ r, ‖ψ r‖) * Real.exp (M * ‖v‖) := by
  rw [num, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [norm_mul, norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  refine (re_le_norm _).trans ?_
  rw [norm_mul, norm_mul, norm_neg, norm_neg, norm_natCast, norm_I, one_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (ZMod.val_le r)) (norm_nonneg _)

/-- The cosine of twice an angle below a quarter of `π` is positive. -/
theorem two_mul_beta_cos_pos {β : ℝ} (hβ0 : 0 < β) (hβ : β < Real.pi / 4) :
    0 < Real.cos (2 * β) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩

/-- In a strip of width less than a quarter of `π` the Gaussian exponent dominates. -/
theorem gauss_re_ge {b β : ℝ} (hb : 0 < b) (hβ : β < Real.pi / 4) {w : ℂ} (hw : |w.im| ≤ β) :
    b * Real.cos (2 * β) * ‖cexp w‖ ^ 2 ≤ ((b : ℂ) * cexp w ^ 2).re := by
  have h0 : 0 ≤ |w.im| := abs_nonneg _
  have hc : Real.cos (2 * β) ≤ Real.cos (2 * w.im) := by
    rw [← Real.cos_abs (2 * w.im), abs_mul, abs_two]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
  rw [← Complex.exp_nat_mul, re_ofReal_mul, exp_re, norm_exp, ← Real.exp_nat_mul]
  simp only [mul_re, mul_im, natCast_re, natCast_im, zero_mul, sub_zero, add_zero]
  push_cast
  rw [mul_comm (Real.exp _) (Real.cos _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hb.le) (Real.exp_pos _).le

/-- The two rays on either side of the positive axis differ by the sum over the poles. -/
theorem rayIntegral_sub_rayIntegral (hj : j ≤ 1) (hm : ∑ r, ψ r = 0) {p : ℂ}
    (hp : ∀ r, ψ (-r) = p * ψ r) (h0 : ψ 0 = 0) {β : ℝ} (hβ0 : 0 < β) (hβ : β < Real.pi / 4)
    {b : ℝ} (hb : 0 < b) :
    rayIntegral ψ j (-β) b - rayIntegral ψ j β b = -(2 * Real.pi / M) *
      ∑' n : ℕ, (pole M n : ℂ) ^ j * num ψ (-I * pole M n) *
        cexp (-(b : ℂ) * (pole M n : ℂ) ^ 2) := by
  set a := b * Real.cos (2 * β) with ha
  have ha0 : 0 < a := mul_pos hb (two_mul_beta_cos_pos hβ0 hβ)
  set g : ℂ → ℂ := fun w => cexp (-(b : ℂ) * cexp w ^ 2) * cexp w ^ j *
    num ψ (-I * cexp w) * cexp w
  set D : ℂ → ℂ := fun w => 1 - cexp (I * M * cexp w)
  have hg : Differentiable ℂ g :=
    (((((differentiable_exp.pow 2).const_mul _).cexp).mul (differentiable_exp.pow j)).mul
      ((differentiable_num ψ).comp (differentiable_exp.const_mul _))).mul differentiable_exp
  have hD : Differentiable ℂ D := ((differentiable_exp.const_mul _).cexp).const_sub 1
  have hgD : ∀ w, g w / D w = kernel ψ j b (cexp w) * cexp w := fun w => by
    simp only [g, D, kernel, gen]
    rw [show -(M : ℂ) * (-I * cexp w) = I * M * cexp w by ring]
    ring
  have hbound : ∀ w : ℂ, |w.im| ≤ β → ‖cexp (-(b : ℂ) * cexp w ^ 2) * cexp w ^ j‖ ≤
      Real.exp (1 / a) * Real.exp (-Real.exp w.re) := fun w hw => by
    rw [← norm_exp]
    exact norm_exp_mul_pow_le hj ha0 (gauss_re_ge hb hβ hw)
  have hline : ∀ γ : ℝ, |γ| ≤ β → Real.sin γ ≠ 0 →
      (Integrable fun x : ℝ => g (x + γ * I) / D (x + γ * I)) ∧
        ∫ x : ℝ, g (x + γ * I) / D (x + γ * I) = rayIntegral ψ j γ b := by
    intro γ hγ hsin
    obtain ⟨C, hC0, hC⟩ := exists_norm_gen_ray_le ψ hm hp h0 hsin
    refine ⟨?_, ?_⟩
    · simp only [hgD]
      refine integrable_line (C := Real.exp (1 / a) * C) (fun x => continuousAt_kernel ψ ?_)
        fun x => ?_
      · rw [exp_ofReal_add, exp_ofReal_mul_I_mul_im]
        exact mul_ne_zero hsin (Real.exp_ne_zero x)
      · rw [kernel, norm_mul]
        calc _ ≤ Real.exp (1 / a) * Real.exp (-Real.exp x) * C := by
              refine mul_le_mul (by simpa using hbound ((x : ℂ) + γ * I) (by simpa using hγ)) ?_
                (norm_nonneg _) (by positivity)
              rw [exp_ofReal_add]
              exact hC _ (Real.exp_pos x)
          _ = _ := by ring
    · simp only [hgD]
      exact integral_line_eq_ray _ γ
  set R : ℕ → ℝ := fun J => Real.pi * (2 * J + 1) / M with hR
  have hRpos : ∀ J, 0 < R J := fun J => div_pos (by positivity) natCast_pos'
  set T : ℕ → ℝ := fun J => Real.log (R J) with hT
  have hRtop : Tendsto R atTop atTop := by
    refine Tendsto.atTop_div_const natCast_pos' ?_
    refine Tendsto.const_mul_atTop Real.pi_pos ?_
    exact tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  have hTtop : Tendsto T atTop atTop := Real.tendsto_log_atTop.comp hRtop
  obtain ⟨hIn, hEn⟩ := hline (-β) (by rw [abs_neg, abs_of_pos hβ0])
    (by rw [Real.sin_neg, neg_ne_zero]
        exact (Real.sin_pos_of_pos_of_lt_pi hβ0 (by linarith [Real.pi_pos])).ne')
  obtain ⟨hIp, hEp⟩ := hline β (abs_of_pos hβ0).le
    (Real.sin_pos_of_pos_of_lt_pi hβ0 (by linarith [Real.pi_pos])).ne'
  set F : ℕ → ℂ := fun n => (pole M n : ℂ) ^ j * num ψ (-I * pole M n) *
    cexp (-(b : ℂ) * (pole M n : ℂ) ^ 2) with hF
  have hrect : ∀ᶠ J : ℕ in atTop, rectangleIntegral (fun w => g w / D w) β (T J) =
      -(2 * Real.pi / M) * ∑ n ∈ Finset.range (J + 1), F n := by
    filter_upwards [hTtop.eventually_gt_atTop |Real.log (pole M 1)|] with J hJ
    have hT0 : 0 ≤ T J := (abs_nonneg _).trans hJ.le
    have hsplit : ∑ n ∈ Finset.range (J + 1), F n = ∑ n ∈ Finset.range J, F (n + 1) := by
      rw [Finset.sum_range_succ', add_eq_left]
      rcases Nat.eq_zero_or_pos j with rfl | hj'
      · simp [hF, pole, num_zero, hm]
      · simp [hF, pole, zero_pow hj'.ne']
    set c : ℕ → ℂ := fun n => (Real.log (pole M (n + 1)) : ℂ)
    have hcinj : Set.InjOn c (Finset.range J) := fun m _ n _ h => by
      have := congr_arg Real.exp (ofReal_injective h)
      rw [Real.exp_log (pole_pos m.succ_pos), Real.exp_log (pole_pos n.succ_pos), pole, pole,
        div_left_inj' (natCast_pos' (M := M)).ne', mul_right_inj' Real.two_pi_pos.ne',
        Nat.cast_inj] at this
      omega
    have hcT : ∀ n < J, |Real.log (pole M (n + 1))| < T J := fun n hn => by
      rw [abs_lt]
      have h1 : Real.log (pole M 1) ≤ Real.log (pole M (n + 1)) :=
        Real.log_le_log (pole_pos one_pos) (by
          rw [pole, pole]
          gcongr
          simp)
      refine ⟨by linarith [(abs_lt.1 hJ).1], Real.log_lt_log (pole_pos n.succ_pos) ?_⟩
      rw [pole, hR]
      simp only
      refine div_lt_div_of_pos_right ?_ natCast_pos'
      have : ((n + 1 : ℕ) : ℝ) ≤ J := Nat.cast_le.2 hn
      nlinarith [Real.pi_pos]
    rw [hsplit, Finset.mul_sum, rectangleIntegral_div_eq_sum hβ0 hT0 ((Finset.range J).image c)
      hg hD ?_ ?_ ?_, Finset.sum_image hcinj, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hd : deriv D (c n) = -(I * M * (pole M (n + 1) : ℂ)) := by
        have h := ((((hasDerivAt_exp (c n)).const_mul (I * M))).cexp).const_sub 1
        rw [h.deriv]
        simp [c, exp_log_pole, exp_I_mul_pole]
      rw [hd]
      simp only [g, c, exp_log_pole n.succ_pos, hF]
      have hp0 : (pole M (n + 1) : ℂ) ≠ 0 := ofReal_ne_zero.2 (pole_pos n.succ_pos).ne'
      have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
      field_simp
    · intro w hw
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hw
      simpa [c] using hcT n (Finset.mem_range.1 hn)
    · intro w hw1 hw2 hw
      obtain ⟨n, hn, rfl, hen⟩ :=
        exists_eq_log_pole (β := β) (by linarith [Real.pi_pos]) hw2 hw
      have hnJ : pole M n ≤ R J := by
        rw [← hen, ← Real.exp_log (hRpos J), Real.exp_le_exp]
        exact (le_abs_self _).trans hw1
      rw [pole, hR, div_le_div_iff_of_pos_right natCast_pos'] at hnJ
      have hlt : (n : ℝ) < J + 1 := by nlinarith [Real.pi_pos]
      have hlt' : n < J + 1 := by exact_mod_cast hlt
      refine Finset.mem_image.2 ⟨n - 1, Finset.mem_range.2 (by omega), ?_⟩
      simp only [c, Nat.sub_add_cancel hn]
    · intro w hw
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hw
      have hd : deriv D (c n) = -(I * M * (pole M (n + 1) : ℂ)) := by
        have h := ((((hasDerivAt_exp (c n)).const_mul (I * M))).cexp).const_sub 1
        rw [h.deriv]
        simp [c, exp_log_pole, exp_I_mul_pole]
      refine ⟨by simp [D, c, exp_log_pole, exp_I_mul_pole], ?_⟩
      rw [hd]
      simp [NeZero.ne M, (pole_pos (M := M) n.succ_pos).ne']
  have hFsum : Summable F := by
    refine .of_norm_bounded ((Real.summable_pow_mul_exp_neg_nat_mul j
      (mul_pos hb (pow_pos (pole_pos (M := M) one_pos) 2))).mul_left
        ((∑ r, ‖ψ r‖) * pole M 1 ^ j)) fun n => ?_
    have hnum : ‖num ψ (-I * pole M n)‖ ≤ ∑ r, ‖ψ r‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
      rw [norm_mul, norm_exp, neg_mul, neg_re, mul_re, natCast_re, natCast_im, zero_mul, sub_zero,
        neg_mul, neg_re, mul_re, I_re, I_im, ofReal_re, ofReal_im]
      simp
    have hp : pole M n = pole M 1 * n := by simp [pole]; ring
    simp only [hF, norm_mul, norm_pow, norm_exp, norm_real, Real.norm_eq_abs]
    rw [show (-(b : ℂ) * (pole M n : ℂ) ^ 2).re = -(b * pole M n ^ 2) by
        rw [neg_mul, neg_re, ← ofReal_pow, ← ofReal_mul, ofReal_re],
      hp, abs_mul, abs_of_pos (pole_pos one_pos), Nat.abs_cast]
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [← Nat.cast_pow, Nat.cast_le]
      exact Nat.le_self_pow two_ne_zero n
    have he : Real.exp (-(b * (pole M 1 * n) ^ 2)) ≤ Real.exp (-(b * pole M 1 ^ 2) * n) := by
      rw [Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left hn (mul_pos hb (pow_pos (pole_pos (M := M) one_pos) 2)).le]
    rw [hp] at hnum
    calc (pole M 1 * n) ^ j * ‖num ψ (-I * ↑(pole M 1 * n))‖ *
          Real.exp (-(b * (pole M 1 * n) ^ 2))
        ≤ (pole M 1 * n) ^ j * (∑ r, ‖ψ r‖) * Real.exp (-(b * pole M 1 ^ 2) * n) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hnum ?_) he (Real.exp_pos _).le
            (mul_nonneg ?_ (Finset.sum_nonneg fun r _ => norm_nonneg _)) <;>
          · have := pole_pos (M := M) one_pos
            positivity
      _ = _ := by ring
  have hv1 : Tendsto (fun J => ∫ y : ℝ in -β..β, g (T J + y * I) / D (T J + y * I)) atTop (𝓝 0) := by
    set K := (∑ r, ‖ψ r‖) * 2
    refine squeeze_zero_norm (a := fun J => K * (R J ^ (j + 1) *
      Real.exp (-(a * R J ^ 2) + M * R J)) *
      |β - -β|) (fun J => intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_) ?_
    · rw [uIoc_of_le (by linarith)] at hy
      have hyβ : |y| ≤ β := abs_le.2 ⟨hy.1.le, hy.2⟩
      have he : cexp ((T J : ℂ) + y * I) = cexp (y * I) * (R J : ℂ) := by
        rw [exp_ofReal_add, hT, Real.exp_log (hRpos J)]
      have hn : ‖cexp ((T J : ℂ) + y * I)‖ = R J := by
        rw [he, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_real, Real.norm_of_nonneg (hRpos J).le]
      have hd : 1 / 2 ≤ ‖D ((T J : ℂ) + y * I)‖ := by
        simp only [D, he]
        convert half_le_norm_one_sub (J := J) (φ := y)
          (Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.1 hyβ).1, Real.pi_pos],
            by linarith [(abs_le.1 hyβ).2, Real.pi_pos]⟩) using 4
        have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
        rw [hR]
        push_cast
        field_simp
      have h2 := norm_num_le ψ (v := cexp ((T J : ℂ) + y * I))
      rw [hn] at h2
      have h3 := gauss_re_ge hb hβ (w := (T J : ℂ) + y * I) (by simpa using hyβ)
      rw [hn] at h3
      simp only [g, norm_div, norm_mul, norm_pow, hn]
      rw [div_le_iff₀ (by linarith)]
      calc _ ≤ Real.exp (-(a * R J ^ 2)) * R J ^ j * ((∑ r, ‖ψ r‖) * Real.exp (M * R J)) * R J := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right ?_ ?_) h2
              (norm_nonneg _) ?_) (hRpos J).le
            · rw [norm_exp, neg_mul, neg_re, Real.exp_le_exp]
              linarith
            · exact pow_nonneg (hRpos J).le j
            · exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (hRpos J).le j)
        _ = K * (R J ^ (j + 1) * Real.exp (-(a * R J ^ 2) + M * R J)) * (1 / 2) := by
            rw [Real.exp_add]
            ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left hd ?_
          have := hRpos J
          positivity
    · suffices Tendsto (fun J => R J ^ (j + 1) * Real.exp (-(a * R J ^ 2) + M * R J)) atTop (𝓝 0)
        by simpa using (this.const_mul K).mul_const |β - -β|
      refine squeeze_zero' (Eventually.of_forall fun J => ?_) ?_
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (j + 1)).comp hRtop)
      · have := hRpos J
        positivity
      · filter_upwards [hRtop.eventually_ge_atTop ((M + 1) / a)] with J hJ
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (pow_nonneg (hRpos J).le _)
        rw [div_le_iff₀ ha0] at hJ
        nlinarith [mul_le_mul_of_nonneg_right hJ (hRpos J).le]
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, ∀ᶠ S : ℝ in atTop, ∀ y : ℝ, |y| ≤ β →
      ‖g (-(S : ℂ) + y * I) / D (-(S : ℂ) + y * I)‖ ≤ C₀ * Real.exp (-S) := by
    obtain ⟨δ, hδ, C, hC⟩ := exists_norm_gen_le_near_zero ψ hm
    refine ⟨Real.exp (1 / a) * C, ?_⟩
    filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hδ)] with S hS y hy
    have hn : ‖cexp (-(S : ℂ) + y * I)‖ = Real.exp (-S) := by simp [norm_exp]
    rw [hgD, kernel, norm_mul, norm_mul, hn]
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
      (Real.exp_pos _).le
    · refine (hbound _ (by simpa using hy)).trans ?_
      exact mul_le_of_le_one_right (Real.exp_pos _).le
        (Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.exp_pos _).le))
    · refine hC _ (mul_ne_zero (by simp) (Complex.exp_ne_zero _)) ?_
      rw [norm_mul, norm_neg, norm_I, one_mul, hn]
      exact hS
  have hv2 : Tendsto (fun J => ∫ y : ℝ in -β..β, g (-T J + y * I) / D (-T J + y * I)) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun J => C₀ * Real.exp (-T J) * |β - -β|) ?_ ?_
    rotate_left
    · simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hTtop).const_mul C₀).mul_const (|β - -β|)
    filter_upwards [hTtop.eventually hC₀] with J hJ
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => hJ y ?_
    rw [uIoc_of_le (by linarith)] at hy
    exact abs_le.2 ⟨hy.1.le, hy.2⟩
  have hlim : Tendsto (fun J => rectangleIntegral (fun w => g w / D w) β (T J)) atTop
      (𝓝 (rayIntegral ψ j (-β) b - rayIntegral ψ j β b)) := by
    have h := ((((intervalIntegral_tendsto_integral hIn tendsto_neg_atTop_atBot tendsto_id).comp
      hTtop).sub ((intervalIntegral_tendsto_integral hIp tendsto_neg_atTop_atBot tendsto_id).comp
      hTtop)).add (hv1.const_mul I)).sub (hv2.const_mul I)
    rw [mul_zero, add_zero, sub_zero, hEn, hEp] at h
    exact h
  exact tendsto_nhds_unique (hlim.congr' hrect)
    ((hFsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul _)

end EichlerIntegral
