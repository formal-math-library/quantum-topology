/-
The mean square of nearly holomorphic functions over the circles of a cylinder.
-/
import Canon.Lemmas.Analysis.DiracSystem.Mollify
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Wirtinger
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.AddCircle

/-!
# The mean square of nearly holomorphic functions on cylinders

A function `f` on the part `{x₀ ≤ re b ≤ x₁}` of the plane with `f (b + i τ) = exp (-i φ) f b` is a
section of a flat line bundle over a cylinder. If it is holomorphic it is a sum of exponential
functions `exp (-ν b)` with `exp (i ν τ) = exp (i φ)`. So its mean square over a circle decays away
from the ends of the cylinder, at the rates which are possible. If `f` is nearly holomorphic this
is true up to the error.

## Main results

* `SeibergWitten.VortexEnd.integral_norm_sq_le`: the estimate of the mean square.
-/

open Complex Filter MeasureTheory Metric Set StableMappingClass.Moduli Topology
open scoped Real ContDiff Interval

noncomputable section

namespace SeibergWitten.VortexEnd

variable {τ φ ν x x₀ x₁ μ μ' η : ℝ} {f : ℂ → ℂ} {U : Set ℂ}

/-- **Fourier coefficients** of functions which turn. -/
private theorem exp_mul_integral_sub (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hx : x₀ ≤ x₁)
    (hxU : ∀ b : ℂ, x₀ ≤ b.re → b.re ≤ x₁ → b ∈ U)
    (hper : ∀ b : ℂ, x₀ ≤ b.re → b.re ≤ x₁ → f (b + τ * I) = exp (-(φ * I)) * f b)
    (hν : exp (ν * τ * I) = exp (φ * I)) :
    exp (ν * x₁) * (∫ y in (0 : ℝ)..τ, exp (ν * y * I) * f (x₁ + y * I)) -
      exp (ν * x₀) * (∫ y in (0 : ℝ)..τ, exp (ν * y * I) * f (x₀ + y * I)) =
        2 * ∫ x in x₀..x₁, exp (ν * x) *
          ∫ y in (0 : ℝ)..τ, exp (ν * y * I) * wirtingerBar f (x + y * I) := by
  set g : ℂ → ℂ := fun b => exp (ν * b) * f b with hg
  have he : Differentiable ℂ fun b : ℂ => exp (ν * b) := by fun_prop
  have hfd {b : ℂ} (hb : b ∈ U) : DifferentiableAt ℝ f b :=
    (hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hb)
  have hgU : ContDiffOn ℝ 1 g U := (he.contDiff.restrict_scalars ℝ).contDiffOn.mul hf
  have hR {b : ℂ} (hb : b ∈ [[(x₀ : ℂ).re, (x₁ + τ * I : ℂ).re]] ×ℂ
      [[(x₀ : ℂ).im, (x₁ + τ * I : ℂ).im]]) : b ∈ U := by
    have h1 := hb.1
    simp only [ofReal_re, add_re, mul_re, I_re, mul_zero, ofReal_im, I_im, zero_mul, sub_self,
      add_zero, uIcc_of_le hx] at h1
    exact hxU b h1.1 h1.2
  have hwg {b : ℂ} (hb : b ∈ U) : I • fderiv ℝ g b 1 - fderiv ℝ g b I =
      2 * I * (exp (ν * b) * wirtingerBar f b) := by
    have h1 := (wirtinger_mul (he.restrictScalars ℝ b) (hfd hb)).2
    rw [(wirtinger_of_differentiableAt he.differentiableAt).2, zero_mul, zero_add] at h1
    rw [← h1, wirtingerBar, smul_eq_mul]
    linear_combination (-fderiv ℝ g b I) * I_mul_I
  have h1 := integral_boundary_rect_of_differentiableOn_real g x₀ (x₁ + τ * I)
    (fun b hb => ((hgU.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hR hb))).differentiableWithinAt) ?_
  · have he' (x y : ℝ) : exp (ν * (x + y * I)) = exp (ν * x) * exp (ν * y * I) := by
      rw [← exp_add]
      ring_nf
    have h4 (x : ℝ) (hx' : x ∈ [[x₀, x₁]]) : g (x + (τ : ℝ) * I) = g (x + (0 : ℝ) * I) := by
      rw [uIcc_of_le hx] at hx'
      simp only [hg, he', hν]
      rw [hper x hx'.1 hx'.2, ofReal_zero, zero_mul, mul_zero, zero_mul, exp_zero, add_zero,
        mul_one, mul_mul_mul_comm, ← exp_add, ← mul_assoc, ← exp_add, neg_add_cancel_right]
    have h5 (h : ℂ → ℂ) (x : ℝ) : ∫ y in (0 : ℝ)..τ, exp (ν * (x + y * I)) * h (x + y * I) =
        exp (ν * x) * ∫ y in (0 : ℝ)..τ, exp (ν * y * I) * h (x + y * I) := by
      simp only [he', mul_assoc]
      exact intervalIntegral.integral_const_mul _ _
    have h6 : ∫ x in x₀..x₁, ∫ y in (0 : ℝ)..τ,
        (I • fderiv ℝ g (x + y * I) 1 - fderiv ℝ g (x + y * I) I) = 2 * I * ∫ x in x₀..x₁,
          exp (ν * x) * ∫ y in (0 : ℝ)..τ, exp (ν * y * I) * wirtingerBar f (x + y * I) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx' => ?_
      rw [uIcc_of_le hx] at hx'
      rw [← h5, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ => hwg (hxU _ (by simpa using hx'.1)
        (by simpa using hx'.2))
    rw [show (x₁ + τ * I : ℂ).re = x₁ by simp, show (x₁ + τ * I : ℂ).im = τ by simp, ofReal_re,
      ofReal_im, intervalIntegral.integral_congr h4, sub_self, zero_add, ← smul_sub, h6, h5, h5,
      smul_eq_mul] at h1
    exact mul_left_cancel₀ I_ne_zero (h1.trans (by ring))
  · refine ContinuousOn.integrableOn_compact (isCompact_uIcc.reProdIm isCompact_uIcc) ?_
    have h2 (v : ℂ) : ContinuousOn (fun b => fderiv ℝ g b v) U :=
      (hgU.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
    exact (((h2 1).const_smul I).sub (h2 I)).mono fun b hb => hR hb

/-- **Parseval's identity** for functions which turn. -/
private theorem hasSum_norm_sq (hτ : 0 < τ) (φ : ℝ) {h : ℝ → ℂ} (hh : ContinuousOn h (Icc 0 τ)) :
    HasSum (fun n : ℤ => ‖∫ y in (0 : ℝ)..τ, exp ((φ - 2 * π * n) / τ * y * I) * h y‖ ^ 2)
      (τ * ∫ y in (0 : ℝ)..τ, ‖h y‖ ^ 2) := by
  set g : ℝ → ℂ := fun y => exp (φ / τ * y * I) * h y with hg
  have hgc : ContinuousOn g (Icc 0 τ) := ContinuousOn.mul (by fun_prop) hh
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  have h1 := (hasSum_sq_fourierCoeffOn hτ (MemLp.of_bound ((hgc.mono
    Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C
      ((ae_restrict_mem measurableSet_Ioc).mono fun y hy =>
        hC y (Ioc_subset_Icc_self hy)))).mul_left (τ ^ 2)
  have h2 (y : ℝ) : ‖g y‖ = ‖h y‖ := by
    have h3 : (φ / τ * y * I : ℂ) = ((φ / τ * y : ℝ) : ℂ) * I := by push_cast; ring
    rw [norm_mul, h3, norm_exp_ofReal_mul_I, one_mul]
  have h3 (n : ℤ) : fourierCoeffOn hτ g n =
      (τ : ℂ)⁻¹ * ∫ y in (0 : ℝ)..τ, exp ((φ - 2 * π * n) / τ * y * I) * h y := by
    rw [fourierCoeffOn_eq_integral, sub_zero, one_div, real_smul, ofReal_inv]
    congr 1
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [hg, smul_eq_mul]
    rw [fourier_coe_apply, ← mul_assoc, ← exp_add]
    congr 2
    push_cast
    ring
  have h4 (a : ℝ) : τ ^ 2 * (τ⁻¹ ^ 2 * a) = a := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hτ.ne', one_pow, one_mul]
  have h5 (a : ℝ) : τ ^ 2 * (τ⁻¹ * a) = τ * a := by
    rw [sq, mul_assoc, mul_inv_cancel_left₀ hτ.ne']
  simpa only [h3, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hτ.le, mul_pow, h2,
    sub_zero, smul_eq_mul, h4, h5] using h1

/-- The Fourier coefficient of `f` with the frequency `ν` over the circle at `x`. -/
private def part (τ ν : ℝ) (f : ℂ → ℂ) (x : ℝ) : ℂ :=
  ∫ y in (0 : ℝ)..τ, exp (ν * y * I) * f (x + y * I)

private theorem continuousOn_part (hτ : 0 ≤ τ) {h : ℂ → ℂ}
    (hh : ContinuousOn h {b | x₀ ≤ b.re ∧ b.re ≤ x₁}) : ContinuousOn (part τ ν h) (Icc x₀ x₁) := by
  have hK : IsCompact (Icc x₀ x₁ ×ℂ Icc 0 τ) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hh.mono fun b hb => hb.1)
  have hmem {x y : ℝ} (hx : x ∈ Icc x₀ x₁) : (x + y * I : ℂ) ∈ {b : ℂ | x₀ ≤ b.re ∧ b.re ≤ x₁} := by
    simpa using hx
  refine fun x hx => intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => C)
    ?_ ?_ intervalIntegrable_const (ae_of_all _ fun y _ => ?_)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    refine (ContinuousOn.mul (by fun_prop) (hh.comp (by fun_prop) fun y _ =>
      hmem hx)).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [self_mem_nhdsWithin] with x hx
    refine ae_of_all _ fun y hy => ?_
    rw [uIoc_of_le hτ] at hy
    have h1 : (ν * y * I : ℂ) = ((ν * y : ℝ) : ℂ) * I := by push_cast; ring
    rw [norm_mul, h1, norm_exp_ofReal_mul_I, one_mul]
    exact hC _ ⟨by simpa using hx, by simpa using Ioc_subset_Icc_self hy⟩
  · exact continuousWithinAt_const.mul (ContinuousWithinAt.comp (f := fun t : ℝ => (t + y * I : ℂ))
      (hh _ (hmem hx)) (by fun_prop) fun t ht => hmem ht)

/-- The squares of numbers which are bounded by means. -/
private theorem sq_le_of_le {a b : ℝ} (hab : a ≤ b) {w g : ℝ → ℝ} (hw : Continuous w)
    (hg : ContinuousOn g (Icc a b)) (hw0 : ∀ t, 0 ≤ w t) (hwμ : ∫ t in a..b, w t ≤ μ⁻¹) {u v : ℝ}
    (hu : 0 ≤ u) (h : u ≤ v + 2 * ∫ t in a..b, w t * g t) :
    u ^ 2 ≤ 2 * v ^ 2 + 8 * μ⁻¹ * ∫ t in a..b, w t * g t ^ 2 := by
  have hi {k : ℝ → ℝ} (hk : ContinuousOn k (Icc a b)) : Integrable k (volume.restrict (Ioc a b)) :=
    (hk.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h1 := DiracSystem.sq_integral_mul_le (ν := volume.restrict (Ioc a b)) hw0
    (hi hw.continuousOn) (hi (hw.continuousOn.mul hg)) (hi (hw.continuousOn.mul (hg.pow 2)))
  simp only [← intervalIntegral.integral_of_le hab] at h1
  have h2 : 0 ≤ ∫ t in a..b, w t * g t ^ 2 :=
    intervalIntegral.integral_nonneg hab fun t _ => mul_nonneg (hw0 t) (sq_nonneg _)
  have h3 := mul_le_mul_of_nonneg_right hwμ h2
  have h4 := pow_le_pow_left₀ hu h 2
  nlinarith [sq_nonneg (v - 2 * ∫ t in a..b, w t * g t)]

private theorem integral_exp_le (hμ : 0 < μ) (c : ℝ) :
    ∫ t in (0 : ℝ)..c, Real.exp (-(μ * t)) ≤ μ⁻¹ := by
  have h1 (t : ℝ) : HasDerivAt (fun t => -(μ⁻¹ * Real.exp (-(μ * t)))) (Real.exp (-(μ * t))) t := by
    have h2 := ((((hasDerivAt_id t).const_mul μ).neg.exp).const_mul μ⁻¹).neg
    refine h2.congr_deriv ?_
    rw [mul_one, mul_neg, mul_neg, neg_neg, mul_comm (Real.exp _), inv_mul_cancel_left₀ hμ.ne']
    rfl
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h1 t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, sub_neg_eq_add, neg_add_le_iff_le_add]
  exact le_add_of_nonneg_left (by positivity)

private theorem norm_le_of_exp_mul_eq {a b s E : ℝ} (hab : a ≤ b) {P Q σ : ℂ} (hσ : ‖σ‖ = 1)
    {G : ℝ → ℂ} (hG : ContinuousOn G (Icc a b)) (h : exp (ν * x) * P =
      exp (ν * s) * Q + σ * (2 * ∫ t in a..b, exp (ν * t) * G t)) (hE : Real.exp (ν * (s - x)) ≤ E)
    {w : ℝ → ℝ} (hw : Continuous w) (hνw : ∀ t ∈ Icc a b, Real.exp (ν * (t - x)) ≤ w t) :
    ‖P‖ ≤ E * ‖Q‖ + 2 * ∫ t in a..b, w t * ‖G t‖ := by
  have h1 : ‖∫ t in a..b, exp (ν * t) * G t‖ ≤ Real.exp (ν * x) * ∫ t in a..b, w t * ‖G t‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ fun t ht => ?_)
      ((ContinuousOn.mul continuousOn_const (hw.continuousOn.mul
        hG.norm)).intervalIntegrable_of_Icc hab)
    rw [norm_mul, ← ofReal_mul, norm_exp_ofReal, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hνw t (Ioc_subset_Icc_self ht))
      (Real.exp_pos _).le)
    rw [← Real.exp_add]
    ring_nf
  have h2 : Real.exp (ν * x) * ‖P‖ ≤ Real.exp (ν * s) * ‖Q‖ +
      2 * (Real.exp (ν * x) * ∫ t in a..b, w t * ‖G t‖) := by
    rw [← norm_exp_ofReal, ofReal_mul, ← norm_mul, h, ← norm_exp_ofReal (ν * s), ofReal_mul,
      ← norm_mul]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, hσ, one_mul, norm_mul, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (h1.trans_eq (by rw [← ofReal_mul, norm_exp_ofReal])) two_pos.le
  have h3 : Real.exp (ν * s) ≤ Real.exp (ν * x) * E := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le)
    rw [← Real.exp_add]
    ring_nf
  refine le_of_mul_le_mul_left (h2.trans ?_) (Real.exp_pos (ν * x))
  nlinarith [mul_le_mul_of_nonneg_right h3 (norm_nonneg Q)]

variable (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
  (hxU : ∀ b : ℂ, x₀ ≤ b.re → b.re ≤ x₁ → b ∈ U)
  (hper : ∀ b : ℂ, x₀ ≤ b.re → b.re ≤ x₁ → f (b + τ * I) = exp (-(φ * I)) * f b)
include hU hf hxU hper

private theorem exp_mul_part_sub (hν : exp (ν * τ * I) = exp (φ * I)) {a b : ℝ} (ha : x₀ ≤ a)
    (hab : a ≤ b) (hb : b ≤ x₁) :
    exp (ν * b) * part τ ν f b - exp (ν * a) * part τ ν f a =
      2 * ∫ t in a..b, exp (ν * t) * part τ ν (wirtingerBar f) t :=
  exp_mul_integral_sub hU hf hab (fun z h1 h2 => hxU z (ha.trans h1) (h2.trans hb))
    (fun z h1 h2 => hper z (ha.trans h1) (h2.trans hb)) hν

private theorem norm_part_sq_le (hτ : 0 ≤ τ) (hμ : 0 < μ) (hμ' : 0 < μ')
    (hν : exp (ν * τ * I) = exp (φ * I)) (hνμ : μ ≤ ν ∨ ν ≤ -μ') (hx : x₀ ≤ x) (hx' : x ≤ x₁) :
    ‖part τ ν f x‖ ^ 2 ≤ 2 * (Real.exp (-(μ * (x - x₀))) * ‖part τ ν f x₀‖) ^ 2 +
      2 * (Real.exp (-(μ' * (x₁ - x))) * ‖part τ ν f x₁‖) ^ 2 +
      (8 * μ⁻¹ * (∫ t in x₀..x, Real.exp (-(μ * (x - t))) * ‖part τ ν (wirtingerBar f) t‖ ^ 2) +
      8 * μ'⁻¹ * ∫ t in x..x₁, Real.exp (-(μ' * (t - x))) * ‖part τ ν (wirtingerBar f) t‖ ^ 2) := by
  have hG : ContinuousOn (part τ ν (wirtingerBar f)) (Icc x₀ x₁) :=
    continuousOn_part hτ ((continuousOn_wirtinger hU hf).2.mono fun b hb => hxU b hb.1 hb.2)
  have h0 {a b : ℝ} (hab : a ≤ b) (w : ℝ → ℝ) : 0 ≤ ∫ t in a..b,
      Real.exp (w t) * ‖part τ ν (wirtingerBar f) t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab fun t _ => by positivity
  have h1 := h0 hx fun t => -(μ * (x - t))
  have h2 := h0 hx' fun t => -(μ' * (t - x))
  rcases hνμ with h | h
  · have h3 := exp_mul_part_sub hU hf hxU hper hν le_rfl hx hx'
    rw [sub_eq_iff_eq_add', ← one_mul (2 * _)] at h3
    have hG' := hG.mono (Icc_subset_Icc_right hx')
    have h4 := sq_le_of_le hx (w := fun t => Real.exp (-(μ * (x - t)))) (by fun_prop) hG'.norm
      (fun t => (Real.exp_pos _).le) (by
        rw [intervalIntegral.integral_comp_sub_left (fun t => Real.exp (-(μ * t))), sub_self]
        exact integral_exp_le hμ _) (norm_nonneg _)
      (norm_le_of_exp_mul_eq hx norm_one hG' h3 (E := Real.exp (-(μ * (x - x₀)))) ?_ (by fun_prop)
        fun t ht => ?_)
    · have h5 : 0 ≤ 8 * μ'⁻¹ * ∫ t in x..x₁,
        Real.exp (-(μ' * (t - x))) * ‖part τ ν (wirtingerBar f) t‖ ^ 2 := by positivity
      nlinarith [sq_nonneg (Real.exp (-(μ' * (x₁ - x))) * ‖part τ ν f x₁‖)]
    · exact Real.exp_le_exp.2 (by nlinarith)
    · exact Real.exp_le_exp.2 (by nlinarith [ht.2])
  · have h3 : exp (ν * x) * part τ ν f x = exp (ν * x₁) * part τ ν f x₁ + -1 *
        (2 * ∫ t in x..x₁, exp (ν * t) * part τ ν (wirtingerBar f) t) := by
      rw [← exp_mul_part_sub hU hf hxU hper hν hx hx' le_rfl]
      ring
    have hG' := hG.mono (Icc_subset_Icc_left hx)
    have h4 := sq_le_of_le hx' (w := fun t => Real.exp (-(μ' * (t - x)))) (by fun_prop) hG'.norm
      (fun t => (Real.exp_pos _).le) (by
        rw [intervalIntegral.integral_comp_sub_right (fun t => Real.exp (-(μ' * t))), sub_self]
        exact integral_exp_le hμ' _) (norm_nonneg _)
      (norm_le_of_exp_mul_eq hx' (by simp) hG' h3 (E := Real.exp (-(μ' * (x₁ - x)))) ?_
        (by fun_prop) fun t ht => ?_)
    · have h5 : 0 ≤ 8 * μ⁻¹ * ∫ t in x₀..x,
        Real.exp (-(μ * (x - t))) * ‖part τ ν (wirtingerBar f) t‖ ^ 2 := by positivity
      nlinarith [sq_nonneg (Real.exp (-(μ * (x - x₀))) * ‖part τ ν f x₀‖)]
    · exact Real.exp_le_exp.2 (by nlinarith)
    · exact Real.exp_le_exp.2 (by nlinarith [ht.1])

/-- **The mean square** of nearly holomorphic functions on cylinders which turn. -/
theorem integral_norm_sq_le (hτ : 0 < τ) (hμ : 0 < μ) (hμ' : 0 < μ')
    (h : ∀ ν : ℝ, exp (ν * τ * I) = exp (φ * I) → μ ≤ ν ∨ ν ≤ -μ') (hx : x₀ ≤ x) (hx' : x ≤ x₁)
    (hη : ∀ b : ℂ, x₀ ≤ b.re → b.re ≤ x₁ → ‖wirtingerBar f b‖ ≤ η) :
    ∫ y in (0 : ℝ)..τ, ‖f (x + y * I)‖ ^ 2 ≤
      2 * Real.exp (-(μ * (x - x₀))) ^ 2 * (∫ y in (0 : ℝ)..τ, ‖f (x₀ + y * I)‖ ^ 2) +
      2 * Real.exp (-(μ' * (x₁ - x))) ^ 2 * (∫ y in (0 : ℝ)..τ, ‖f (x₁ + y * I)‖ ^ 2) +
      8 * (μ⁻¹ ^ 2 + μ'⁻¹ ^ 2) * τ * η ^ 2 := by
  have hfc : ContinuousOn f {b | x₀ ≤ b.re ∧ b.re ≤ x₁} :=
    hf.continuousOn.mono fun b hb => hxU b hb.1 hb.2
  have hfb : ContinuousOn (wirtingerBar f) {b | x₀ ≤ b.re ∧ b.re ≤ x₁} :=
    (continuousOn_wirtinger hU hf).2.mono fun b hb => hxU b hb.1 hb.2
  have hG (ν : ℝ) := continuousOn_part (ν := ν) hτ.le hfb
  set ν : ℤ → ℝ := fun n => (φ - 2 * π * n) / τ with hνdef
  have hν (n : ℤ) : exp (ν n * τ * I) = exp (φ * I) := by
    rw [← ofReal_mul, hνdef]
    simp only
    rw [div_mul_cancel₀ _ hτ.ne']
    push_cast
    rw [sub_mul, exp_sub, mul_right_comm, mul_comm _ (n : ℂ), exp_int_mul_two_pi_mul_I, div_one]
  have hsum {h : ℂ → ℂ} (hh : ContinuousOn h {b | x₀ ≤ b.re ∧ b.re ≤ x₁}) {t : ℝ}
      (ht : x₀ ≤ t ∧ t ≤ x₁) : HasSum (fun n => ‖part τ (ν n) h t‖ ^ 2)
        (τ * ∫ y in (0 : ℝ)..τ, ‖h (t + y * I)‖ ^ 2) := by
    have h1 := hasSum_norm_sq hτ φ (h := fun y => h (t + y * I))
      (hh.comp (by fun_prop) fun y _ => by simpa using ht)
    simpa [part, hνdef] using h1
  have hsη (s : Finset ℤ) {t : ℝ} (ht : x₀ ≤ t ∧ t ≤ x₁) :
      ∑ n ∈ s, ‖part τ (ν n) (wirtingerBar f) t‖ ^ 2 ≤ τ ^ 2 * η ^ 2 := by
    have h1 : ∫ y in (0 : ℝ)..τ, ‖wirtingerBar f (t + y * I)‖ ^ 2 ≤ ∫ _ in (0 : ℝ)..τ, η ^ 2 :=
      intervalIntegral.integral_mono_on hτ.le (((hfb.comp (by fun_prop) fun y _ => by
        simpa using ht).norm.pow 2).intervalIntegrable_of_Icc hτ.le) intervalIntegrable_const
          fun y _ => pow_le_pow_left₀ (norm_nonneg _) (hη _ (by simpa using ht.1)
            (by simpa using ht.2)) 2
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    refine (sum_le_hasSum s (fun n _ => sq_nonneg _) (hsum hfb ht)).trans
      ((mul_le_mul_of_nonneg_left h1 hτ.le).trans_eq (by ring))
  have hint (s : Finset ℤ) {a b m : ℝ} (hab : a ≤ b) (ha : x₀ ≤ a) (hb : b ≤ x₁) {w : ℝ → ℝ}
      (hw : Continuous w) (hwm : ∫ t in a..b, Real.exp (w t) ≤ m) :
      ∑ n ∈ s, ∫ t in a..b, Real.exp (w t) * ‖part τ (ν n) (wirtingerBar f) t‖ ^ 2 ≤
        m * (τ ^ 2 * η ^ 2) := by
    have hc (n : ℤ) : ContinuousOn (fun t => Real.exp (w t) *
        ‖part τ (ν n) (wirtingerBar f) t‖ ^ 2) (Icc a b) :=
      (Real.continuous_exp.comp hw).continuousOn.mul
        (((hG (ν n)).mono (Icc_subset_Icc ha hb)).norm.pow 2)
    rw [← intervalIntegral.integral_finsetSum fun n _ => (hc n).intervalIntegrable_of_Icc hab]
    refine (intervalIntegral.integral_mono_on (g := fun t => Real.exp (w t) * (τ ^ 2 * η ^ 2)) hab
      ((continuousOn_finsetSum s fun n _ => hc n).intervalIntegrable_of_Icc hab)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_).trans ?_
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsη s ⟨ha.trans ht.1, ht.2.trans hb⟩) (Real.exp_pos _).le
    · rw [intervalIntegral.integral_mul_const]
      exact mul_le_mul_of_nonneg_right hwm (by positivity)
  refine le_of_mul_le_mul_left (hasSum_le_of_sum_le (hsum hfc ⟨hx, hx'⟩) fun s => ?_) hτ
  refine (Finset.sum_le_sum fun n _ => norm_part_sq_le hU hf hxU hper hτ.le hμ hμ' (hν n)
    (h _ (hν n)) hx hx').trans ?_
  have h1 := sum_le_hasSum s (fun n _ => sq_nonneg _) (hsum hfc ⟨le_rfl, hx.trans hx'⟩)
  have h2 := sum_le_hasSum s (fun n _ => sq_nonneg _) (hsum hfc ⟨hx.trans hx', le_rfl⟩)
  have h3 := hint s (m := μ⁻¹) hx le_rfl hx' (w := fun t => -(μ * (x - t))) (by fun_prop) (by
    rw [intervalIntegral.integral_comp_sub_left (fun t => Real.exp (-(μ * t))), sub_self]
    exact integral_exp_le hμ _)
  have h4 := hint s (m := μ'⁻¹) hx' hx le_rfl (w := fun t => -(μ' * (t - x))) (by fun_prop) (by
    rw [intervalIntegral.integral_comp_sub_right (fun t => Real.exp (-(μ' * t))), sub_self]
    exact integral_exp_le hμ' _)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_pow]
  have h5 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (Real.exp (-(μ * (x - x₀)))))
  have h6 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (Real.exp (-(μ' * (x₁ - x)))))
  have h7 := mul_le_mul_of_nonneg_left h3 (inv_pos.2 hμ).le
  have h8 := mul_le_mul_of_nonneg_left h4 (inv_pos.2 hμ').le
  linarith

end SeibergWitten.VortexEnd
