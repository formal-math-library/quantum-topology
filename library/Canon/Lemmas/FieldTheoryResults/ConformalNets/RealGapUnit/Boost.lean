/-
The quarter turn of the circle as a product of commutators.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.CircleCommutators
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The quarter turn as a product of commutators

A boost of the disc, lifted to the line, commutes with the half turn up to inversion, so its
square is a commutator. Every boost is a square, two boosts compose to a third followed by a
rotation, and so the quarter turn is exactly a product of three commutators.

## Main definitions

* `FieldTheoryResults.ConformalNets.boost`: the lift of the boost `z ↦ (z - w) / (1 - conj w * z)`.

## Main results

* `FieldTheoryResults.ConformalNets.boost_comp`: two boosts compose to a boost and a rotation.
* `FieldTheoryResults.ConformalNets.exists_quarter_word`: the product of commutators.
-/

open Set ConformalNet Complex
open scoped ContDiff ComplexConjugate Real

noncomputable section

namespace FieldTheoryResults.ConformalNets

/-- The point of the unit circle at `t`, the circle having length four. -/
def circlePoint (t : ℝ) : ℂ :=
  exp (((π / 2 * t : ℝ) : ℂ) * I)

/-- The lift to the line of the boost `z ↦ (z - w) / (1 - conj w * z)` of the circle. -/
def boost (w : ℂ) (t : ℝ) : ℝ :=
  t + 4 / π * arg (1 - w * circlePoint (-t))

theorem norm_circlePoint (t : ℝ) : ‖circlePoint t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem circlePoint_add (s t : ℝ) : circlePoint (s + t) = circlePoint s * circlePoint t := by
  rw [circlePoint, circlePoint, circlePoint, ← Complex.exp_add]
  push_cast
  ring_nf

theorem circlePoint_neg (t : ℝ) : circlePoint (-t) = conj (circlePoint t) := by
  rw [circlePoint, circlePoint, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I]
  push_cast
  ring_nf

theorem circlePoint_two : circlePoint 2 = -1 := by
  rw [circlePoint, show π / 2 * 2 = π by ring, exp_pi_mul_I]

theorem circlePoint_four : circlePoint 4 = 1 := by
  rw [show (4 : ℝ) = 2 + 2 by norm_num, circlePoint_add, circlePoint_two]
  norm_num

/-- The denominator of a boost has positive real part. -/
theorem re_boostDenom_pos {w : ℂ} (hw : ‖w‖ < 1) (t : ℝ) :
    0 < (1 - w * circlePoint t).re := by
  have h : (w * circlePoint t).re ≤ ‖w‖ := by
    refine (re_le_norm _).trans_eq ?_
    rw [norm_mul, norm_circlePoint, mul_one]
  rw [sub_re, one_re]
  linarith

/-- In the right half plane the argument is the arctangent of the slope. -/
theorem arg_eq_arctan_div {z : ℂ} (hz : 0 < z.re) : arg z = Real.arctan (z.im / z.re) := by
  have h := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hz))
  rw [← tan_arg, Real.arctan_tan h.1 h.2]

/-- Twice the argument turns a number into its quotient by its conjugate. -/
theorem exp_two_arg {z : ℂ} (hz : z ≠ 0) :
    exp (((2 * arg z : ℝ) : ℂ) * I) = z / conj z := by
  have h := norm_mul_exp_arg_mul_I z
  have hn : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  have e : exp (arg z * I) = z / ‖z‖ := by rw [eq_div_iff hn, mul_comm, h]
  have hc : z * conj z = (‖z‖ : ℂ) ^ 2 := mul_conj' z
  rw [show ((2 * arg z : ℝ) : ℂ) * I = arg z * I + arg z * I by push_cast; ring, Complex.exp_add,
    e, div_mul_div_comm, eq_div_iff ((map_ne_zero conj).2 hz)]
  field_simp
  linear_combination hc

/-- A boost on the points of the circle. -/
theorem circlePoint_boost {w : ℂ} (hw : ‖w‖ < 1) (t : ℝ) :
    circlePoint (boost w t) = (circlePoint t - w) / (1 - conj w * circlePoint t) := by
  have hd : 1 - w * circlePoint (-t) ≠ 0 := fun h => by
    have := re_boostDenom_pos hw (-t)
    rw [h, zero_re] at this
    exact lt_irrefl _ this
  have e : circlePoint (4 / π * arg (1 - w * circlePoint (-t))) =
      exp (((2 * arg (1 - w * circlePoint (-t)) : ℝ) : ℂ) * I) := by
    rw [circlePoint]
    congr 3
    field_simp
    ring
  have he : circlePoint t * circlePoint (-t) = 1 := by
    rw [← circlePoint_add, add_neg_cancel, circlePoint, mul_zero, ofReal_zero, zero_mul,
      Complex.exp_zero]
  rw [boost, circlePoint_add, e, exp_two_arg hd, map_sub, map_one, map_mul, ← circlePoint_neg,
    neg_neg, ← mul_div_assoc]
  congr 1
  linear_combination -w * he

theorem boost_zero (t : ℝ) : boost 0 t = t := by
  simp [boost]

/-- A boost in rectangular coordinates. -/
theorem boost_eq {w : ℂ} (hw : ‖w‖ < 1) (t : ℝ) :
    boost w t = t + 4 / π * Real.arctan ((w.re * Real.sin (π / 2 * t) -
      w.im * Real.cos (π / 2 * t)) / (1 - (w.re * Real.cos (π / 2 * t) +
      w.im * Real.sin (π / 2 * t)))) := by
  rw [boost, arg_eq_arctan_div (re_boostDenom_pos hw (-t))]
  have hre : (circlePoint (-t)).re = Real.cos (π / 2 * t) := by
    rw [circlePoint, exp_ofReal_mul_I_re, mul_neg, Real.cos_neg]
  have him : (circlePoint (-t)).im = -Real.sin (π / 2 * t) := by
    rw [circlePoint, exp_ofReal_mul_I_im, mul_neg, Real.sin_neg]
  rw [sub_im, sub_re, mul_im, mul_re, hre, him, one_re, one_im]
  ring_nf

/-- A boost is a diffeomorphism of the circle. -/
theorem isCircleDiffeo_boost {w : ℂ} (hw : ‖w‖ < 1) : IsCircleDiffeo (boost w) := by
  have hD : ∀ t, 0 < 1 - (w.re * Real.cos (π / 2 * t) + w.im * Real.sin (π / 2 * t)) := by
    intro t
    have h := re_boostDenom_pos hw (-t)
    rw [sub_re, mul_re, circlePoint, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, mul_neg,
      Real.cos_neg, Real.sin_neg, one_re] at h
    linarith
  refine ⟨?_, fun t => ?_, fun t => ?_⟩
  · rw [funext (boost_eq hw)]
    refine contDiff_id.add (contDiff_const.mul (Real.contDiff_arctan.comp ?_))
    exact ContDiff.div (by fun_prop) (by fun_prop) fun t => (hD t).ne'
  · rw [funext (boost_eq hw)]
    set x := π / 2 * t with hx
    have ha : HasDerivAt (fun t => π / 2 * t) (π / 2) t := by
      simpa using (hasDerivAt_id t).const_mul (π / 2)
    have hN' : HasDerivAt (fun t => w.re * Real.sin (π / 2 * t) - w.im * Real.cos (π / 2 * t))
        (w.re * (Real.cos x * (π / 2)) - w.im * (-Real.sin x * (π / 2))) t :=
      (ha.sin.const_mul w.re).sub (ha.cos.const_mul w.im)
    have hD' : HasDerivAt
        (fun t => 1 - (w.re * Real.cos (π / 2 * t) + w.im * Real.sin (π / 2 * t)))
        (-(w.re * (-Real.sin x * (π / 2)) + w.im * (Real.cos x * (π / 2)))) t :=
      ((ha.cos.const_mul w.re).add (ha.sin.const_mul w.im)).const_sub 1
    have h := (hasDerivAt_id' t).fun_add ((hN'.fun_div hD' (hD t).ne').arctan.const_mul (4 / π))
    refine lt_of_lt_of_eq ?_ h.deriv.symm
    simp only [← hx]
    set N := w.re * Real.sin x - w.im * Real.cos x with hN
    set D := 1 - (w.re * Real.cos x + w.im * Real.sin x) with hDdef
    have hD0 : 0 < D := hD t
    have key : 2 * D - D ^ 2 - N ^ 2 = 1 - (w.re ^ 2 + w.im ^ 2) := by
      rw [hN, hDdef]
      linear_combination (-(w.re ^ 2) - w.im ^ 2) * Real.sin_sq_add_cos_sq x
    have hw2 : w.re ^ 2 + w.im ^ 2 < 1 := by
      have h1 := Complex.sq_norm w
      rw [normSq_apply] at h1
      nlinarith [norm_nonneg w]
    have hpos : 0 < (2 * D - D ^ 2 - N ^ 2) / (D ^ 2 + N ^ 2) :=
      div_pos (by linarith) (add_pos_of_pos_of_nonneg (pow_pos hD0 2) (sq_nonneg N))
    refine lt_of_lt_of_eq hpos ?_
    rw [show w.re * (Real.cos x * (π / 2)) - w.im * (-Real.sin x * (π / 2)) =
        π / 2 * (1 - D) by rw [hDdef]; ring,
      show -(w.re * (-Real.sin x * (π / 2)) + w.im * (Real.cos x * (π / 2))) = π / 2 * N by
        rw [hN]; ring]
    field_simp
    ring
  · have e : circlePoint (-(t + 4)) = circlePoint (-t) := by
      rw [circlePoint_neg, circlePoint_neg, circlePoint_add, circlePoint_four, mul_one]
    rw [boost, boost, e]
    ring

/-- The parameter of a composite of two boosts lies in the disc. -/
theorem norm_boostParam_lt {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    0 < (1 + a * conj b).re ∧ ‖(a + b) / (1 + a * conj b)‖ < 1 := by
  have hab : ‖a * conj b‖ < 1 := by
    rw [norm_mul, norm_conj]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg a) ha hb.le
  have hre : 0 < (1 + a * conj b).re := by
    rw [add_re, one_re]
    linarith [neg_le_of_abs_le (abs_re_le_norm (a * conj b))]
  refine ⟨hre, ?_⟩
  have hne : 1 + a * conj b ≠ 0 := fun h => by simp [h] at hre
  rw [norm_div, div_lt_one (norm_pos_iff.2 hne)]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  have key : ‖1 + a * conj b‖ ^ 2 - ‖a + b‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) := by
    simp only [Complex.sq_norm, normSq_apply, add_re, add_im, one_re, one_im, mul_re, mul_im,
      conj_re, conj_im]
    ring
  nlinarith [mul_pos (show 0 < 1 - ‖a‖ ^ 2 by nlinarith [norm_nonneg a])
    (show 0 < 1 - ‖b‖ ^ 2 by nlinarith [norm_nonneg b])]

/-- Two boosts compose to a boost and a rotation, on the points of the circle. -/
theorem circlePoint_boost_boost {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (t : ℝ) :
    circlePoint (boost a (boost b t) -
      (boost ((a + b) / (1 + a * conj b)) t + 4 / π * arg (1 + a * conj b))) = 1 := by
  obtain ⟨hre, hw⟩ := norm_boostParam_lt ha hb
  have hne : 1 + a * conj b ≠ 0 := fun h => by simp [h] at hre
  have hne' : 1 + conj a * b ≠ 0 := fun h => hne (by
    have h' := congrArg conj h
    simpa using h')
  have hnz : ∀ {v : ℂ}, ‖v‖ < 1 → ∀ s, 1 - conj v * circlePoint s ≠ 0 := fun {v} hv s h => by
    have := re_boostDenom_pos (w := conj v) (by rwa [norm_conj]) s
    rw [h, zero_re] at this
    exact lt_irrefl _ this
  have e₁ : circlePoint (4 / π * arg (1 + a * conj b)) =
      (1 + a * conj b) / (1 + conj a * b) := by
    rw [show (1 + a * conj b) / (1 + conj a * b) = (1 + a * conj b) / conj (1 + a * conj b) by
      simp, ← exp_two_arg hne, circlePoint]
    congr 3
    field_simp
    ring
  have hL : circlePoint (boost a (boost b t)) =
      circlePoint (boost ((a + b) / (1 + a * conj b)) t + 4 / π * arg (1 + a * conj b)) := by
    rw [circlePoint_add, e₁, circlePoint_boost ha, circlePoint_boost hb, circlePoint_boost hw]
    set z := circlePoint t
    have h₁ : 1 - conj b * z ≠ 0 := hnz hb t
    have h₂ : (1 - conj b * z) - conj a * (z - b) ≠ 0 := fun h => hnz ha (boost b t) (by
      rw [circlePoint_boost hb, ← mul_div_assoc, one_sub_div h₁, h, zero_div])
    have h₃ : 1 + conj a * b - (conj a + conj b) * z ≠ 0 := fun h => h₂ (by linear_combination h)
    simp only [map_div₀, map_add, map_mul, map_one, conj_conj]
    rw [div_sub' h₁, ← mul_div_assoc (conj a), one_sub_div h₁, div_div_div_cancel_right₀ h₁,
      sub_div' hne, div_mul_eq_mul_div _ _ z, one_sub_div hne', div_div_div_eq, div_mul_div_comm,
      div_eq_div_iff h₂ (mul_ne_zero (mul_ne_zero hne h₃) hne')]
    ring
  rw [sub_eq_add_neg, circlePoint_add, hL, ← circlePoint_add, add_neg_cancel, circlePoint,
    mul_zero, ofReal_zero, zero_mul, Complex.exp_zero]

/-- **Two boosts compose to a boost followed by a rotation.** -/
theorem boost_comp {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (t : ℝ) :
    boost a (boost b t) =
      boost ((a + b) / (1 + a * conj b)) t + 4 / π * arg (1 + a * conj b) := by
  let F : ℝ → ℝ := fun s => boost (s * a) (boost (s * b) t) -
    (boost ((s * a + s * b) / (1 + s * a * conj (s * b : ℂ))) t +
      4 / π * arg (1 + s * a * conj (s * b : ℂ)))
  have hn : ∀ {v : ℂ}, ‖v‖ < 1 → ∀ s ∈ Icc (0 : ℝ) 1, ‖(s : ℂ) * v‖ < 1 :=
    fun {v} hv s hs => by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hs.1]
      nlinarith [norm_nonneg v, hs.2]
  have harg : ∀ {f : ℝ → ℂ}, ContinuousOn f (Icc (0 : ℝ) 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, 0 < (f s).re) → ContinuousOn (fun s => arg (f s)) (Icc 0 1) :=
    fun hf hpos s hs => (continuousAt_arg (Or.inl (hpos s hs))).comp_continuousWithinAt (hf s hs)
  have hcb : ∀ {f : ℝ → ℂ} {g : ℝ → ℝ}, ContinuousOn f (Icc (0 : ℝ) 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, ‖f s‖ < 1) → ContinuousOn g (Icc (0 : ℝ) 1) →
        ContinuousOn (fun s => boost (f s) (g s)) (Icc 0 1) := fun {f g} hf hn hg => by
    refine hg.add (continuousOn_const.mul (harg ?_ fun s hs => re_boostDenom_pos (hn s hs) _))
    exact continuousOn_const.sub (hf.mul
      ((show Continuous circlePoint by unfold circlePoint; fun_prop).comp_continuousOn hg.neg))
  have hcs : ∀ v : ℂ, ContinuousOn (fun s : ℝ => (s : ℂ) * v) (Icc 0 1) := fun v =>
    (continuous_ofReal.mul continuous_const).continuousOn
  have hden : ContinuousOn (fun s : ℝ => 1 + s * a * conj (s * b : ℂ)) (Icc 0 1) :=
    (by fun_prop : Continuous fun s : ℝ => 1 + (s : ℂ) * a * conj (s * b : ℂ)).continuousOn
  have hpar : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (1 + s * a * conj (s * b : ℂ)).re ∧
      ‖(s * a + s * b) / (1 + s * a * conj (s * b : ℂ))‖ < 1 :=
    fun s hs => norm_boostParam_lt (hn ha s hs) (hn hb s hs)
  have hF : ContinuousOn F (Icc 0 1) := by
    refine (hcb (hcs a) (hn ha) (hcb (hcs b) (hn hb) continuousOn_const)).sub
      ((hcb (((hcs a).add (hcs b)).div hden fun s hs h => by
        have := (hpar s hs).1
        rw [h, zero_re] at this
        exact lt_irrefl _ this) (fun s hs => (hpar s hs).2) continuousOn_const).add
        (continuousOn_const.mul (harg hden fun s hs => (hpar s hs).1)))
  have key : ∀ x : ℝ, circlePoint x = 1 → ∃ n : ℤ, x = 4 * (n : ℝ) := fun x h => by
    rw [circlePoint, Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn'⟩ := h
    refine ⟨n, ?_⟩
    have h' := congrArg Complex.im hn'
    simp at h'
    have := Real.pi_pos
    nlinarith
  have hint : ∀ s ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, F s = 4 * (n : ℝ) := fun s hs =>
    key _ (circlePoint_boost_boost (hn ha s hs) (hn hb s hs) t)
  have h0 : F 0 = 0 := by simp [F, boost_zero]
  suffices h1 : F 1 = 0 by
    have := h1
    simp only [F, ofReal_one, one_mul] at this
    linarith
  by_contra h1
  obtain ⟨n, hn1⟩ := hint 1 ⟨zero_le_one, le_rfl⟩
  have hn0 : n ≠ 0 := fun h => h1 (by rw [hn1, h]; simp)
  obtain ⟨y, hy, hy2⟩ : ∃ y, y ∈ uIcc (F 0) (F 1) ∧ (y = 2 ∨ y = -2) := by
    rw [h0, hn1]
    rcases lt_or_gt_of_ne hn0 with hneg | hpos
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      exact ⟨-2, mem_uIcc.2 (Or.inr ⟨by linarith, by norm_num⟩), Or.inr rfl⟩
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hpos
      exact ⟨2, mem_uIcc.2 (Or.inl ⟨by norm_num, by linarith⟩), Or.inl rfl⟩
  obtain ⟨s, hs, hsy⟩ := intermediate_value_uIcc
    (hF.mono (by rw [uIcc_of_le zero_le_one])) hy
  rw [uIcc_of_le zero_le_one] at hs
  obtain ⟨m, hm⟩ := hint s hs
  rw [hsy] at hm
  rcases hy2 with rfl | rfl
  · have : (2 : ℤ) = 4 * m := by exact_mod_cast hm
    omega
  · have : (-2 : ℤ) = 4 * m := by exact_mod_cast hm
    omega

/-- A boost turned by half a turn is the opposite boost. -/
theorem boost_half_turn (w : ℂ) (t : ℝ) : boost (-w) (t - 2) + 2 = boost w t := by
  rw [boost, boost, show circlePoint (-(t - 2)) = -circlePoint (-t) by
    rw [neg_sub, sub_eq_add_neg, circlePoint_add, circlePoint_two, neg_one_mul], neg_mul_neg]
  ring

/-- Opposite boosts are inverse to each other. -/
theorem boost_neg_boost {p : ℂ} (hp : ‖p‖ < 1) (t : ℝ) : boost (-p) (boost p t) = t := by
  have hn : ‖-p‖ < 1 := by rwa [norm_neg]
  have hs : ‖p‖ ^ 2 < 1 := by nlinarith [norm_nonneg p]
  rw [boost_comp hn hp, neg_add_cancel, zero_div, boost_zero,
    show 1 + -p * conj p = ((1 - ‖p‖ ^ 2 : ℝ) : ℂ) by rw [neg_mul, mul_conj']; push_cast; ring,
    arg_ofReal_of_nonneg (by linarith), mul_zero, add_zero]

/-- **Every boost is a commutator.** -/
theorem exists_word_boost {w : ℂ} (hw : ‖w‖ < 1) :
    ∃ l, IsCircleWord l ∧ ∀ t, wordFun l t = boost w t := by
  set s := Real.sqrt (1 - ‖w‖ ^ 2) with hs
  have hs2 : s ^ 2 = 1 - ‖w‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg w])
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set p : ℂ := w / ((1 + s : ℝ) : ℂ) with hpdef
  have hp : ‖p‖ < 1 := by
    rw [norm_div, norm_real, Real.norm_of_nonneg (by linarith), div_lt_one (by linarith)]
    linarith
  have hpc : 1 + p * conj p = ((2 / (1 + s) : ℝ) : ℂ) := by
    rw [mul_conj', norm_div, norm_real, Real.norm_of_nonneg (show 0 ≤ 1 + s by linarith)]
    norm_cast
    field_simp
    nlinarith
  have hadd : IsCircleDiffeo fun t : ℝ => t + 2 :=
    ⟨contDiff_id.add contDiff_const, fun t => by simp, fun t => by ring⟩
  refine ⟨[(boost p, fun t => t + 2)], fun q hq => ?_, fun t => ?_⟩
  · obtain rfl := List.mem_singleton.1 hq
    exact ⟨isCircleDiffeo_boost hp, hadd⟩
  have i₁ : ∀ x, Function.invFun (boost p) x = boost (-p) x := fun x =>
    (isCircleDiffeo_boost hp).strictMono.injective
      (((isCircleDiffeo_invFun (isCircleDiffeo_boost hp)).2.2 x).trans (by
        have h := boost_neg_boost (p := -p) (by rwa [norm_neg]) x
        rw [neg_neg] at h
        exact h.symm))
  have i₂ : Function.invFun (fun t : ℝ => t + 2) t = t - 2 :=
    hadd.strictMono.injective (((isCircleDiffeo_invFun hadd).2.2 t).trans (sub_add_cancel t 2).symm)
  show boost p (Function.invFun (boost p) (Function.invFun (fun t : ℝ => t + 2) t) + 2) = _
  rw [i₂, i₁, boost_half_turn, boost_comp hp hp, hpc, arg_ofReal_of_nonneg (by positivity),
    mul_zero, add_zero]
  congr 1
  rw [hpdef]
  push_cast
  have : (1 : ℂ) + s ≠ 0 := by
    exact_mod_cast (show (1 + s : ℝ) ≠ 0 by linarith)
  field_simp
  ring

/-- **The quarter turn is a product of commutators.** -/
theorem exists_quarter_word : ∃ l, IsCircleWord l ∧ ∀ t, wordFun l t = t - 1 := by
  set a : ℂ := 9 / 10 with hadef
  set b : ℂ := 5 / 9 * (-1 + I) with hbdef
  have ha : ‖a‖ < 1 := by rw [hadef]; norm_num
  have hb : ‖b‖ < 1 := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
    rw [Complex.sq_norm, normSq_apply, hbdef]
    simp [mul_re, mul_im]
    norm_num
  have hab : 1 + a * conj b = (1 - I) / 2 := by
    rw [hadef, hbdef, map_mul, map_div₀, map_add, map_neg, map_one, conj_I,
      map_ofNat, map_ofNat]
    norm_num [Complex.ext_iff]
  have harg : arg (1 + a * conj b) = -(π / 4) := by
    rw [hab, arg_eq_arctan_div (by norm_num)]
    norm_num
  set w := (a + b) / (1 + a * conj b) with hw
  have hwn : ‖w‖ < 1 := (norm_boostParam_lt ha hb).2
  obtain ⟨la, hla, ea⟩ := exists_word_boost ha
  obtain ⟨lb, hlb, eb⟩ := exists_word_boost hb
  obtain ⟨lw, hlw, ew⟩ := exists_word_boost (w := -w) (by rwa [norm_neg])
  refine ⟨la ++ (lb ++ lw), fun q hq => ?_, fun t => ?_⟩
  · rcases List.mem_append.1 hq with h | h
    · exact hla q h
    rcases List.mem_append.1 h with h | h
    · exact hlb q h
    exact hlw q h
  rw [wordFun_append, wordFun_append, Function.comp_apply, Function.comp_apply, ea, eb, ew,
    boost_comp ha hb, ← hw, harg]
  have h := boost_neg_boost (p := -w) (by rwa [norm_neg]) t
  rw [neg_neg] at h
  rw [h]
  field_simp
  ring

end FieldTheoryResults.ConformalNets
