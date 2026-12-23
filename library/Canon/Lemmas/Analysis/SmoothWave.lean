/-
Bounds on the derivative of Mathlib's smooth transition function; a smooth square wave and its
primitive, a smooth triangle wave.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The derivative of the smooth transition, a smooth square wave and a smooth triangle wave

The smooth transition `Real.smoothTransition` rises from `0` to `1` on the interval `[0, 1]`.
The first part of this file bounds its derivative: it is nonnegative, vanishes outside `(0, 1)`
and is at most `15` everywhere.  Such a bound makes it possible to check, with explicit constants,
that a curve built from the smooth transition stays transverse to a given direction.

The smooth square wave `Real.squareWave` is a smooth even function of period `4` which is
constant equal to `1` near the multiples of `4` and constant equal to `-1` near the other even
integers.  Its primitive `Real.triangleWave` is a smooth odd function of period `4` which is
exactly `v ↦ v - 4 k` near `4 k` and exactly `v ↦ -(v - 4 k - 2)` near `4 k + 2`: a zigzag with
straight pieces.  These functions serve to write explicit closed curves which are straight lines
in prescribed regions.

## Main definitions and results

* `Real.deriv_smoothTransition_nonneg`: the derivative of the smooth transition is nonnegative.
* `Real.deriv_smoothTransition_of_nonpos`, `Real.deriv_smoothTransition_of_one_le`: it vanishes
  outside the open unit interval.
* `Real.deriv_smoothTransition_le`: it is at most `15`.
* `Real.squareWave`, `Real.triangleWave`: the two waves.
* `Real.squareWave_add_two`, `Real.triangleWave_add_two`: they change sign under the shift by
  `2`.
* `Real.squareWave_of_abs_sub_le`, `Real.triangleWave_of_abs_sub_le`: their values near the even
  integers.
* `Real.hasDerivAt_triangleWave`: the derivative of the triangle wave is the square wave.
* `Real.abs_deriv_squareWave_le`: the derivative of the square wave is at most `48` in absolute
  value.
* `Real.exists_int_abs_sub_le_abs_triangleWave`: away from the straight pieces through its
  zeros the triangle wave is at least `2/3` in absolute value.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Real

/-! ### The derivative of the smooth transition -/

/-- The smooth transition is differentiable, with derivative `deriv smoothTransition x`. -/
theorem hasDerivAt_smoothTransition (x : ℝ) :
    HasDerivAt smoothTransition (deriv smoothTransition x) x :=
  ((smoothTransition.contDiff (n := 1)).differentiable (by norm_num) x).hasDerivAt

/-- The derivative of the smooth transition is nonnegative. -/
theorem deriv_smoothTransition_nonneg (x : ℝ) : 0 ≤ deriv smoothTransition x :=
  smoothTransition.monotone.deriv_nonneg

/-- The derivative of the smooth transition vanishes on the half-line where it is `0`. -/
theorem deriv_smoothTransition_of_nonpos {x : ℝ} (h : x ≤ 0) : deriv smoothTransition x = 0 := by
  have hmin : IsLocalMin smoothTransition x := by
    refine Filter.Eventually.of_forall fun y => ?_
    rw [smoothTransition.zero_of_nonpos h]
    exact smoothTransition.nonneg y
  exact hmin.deriv_eq_zero

/-- The derivative of the smooth transition vanishes on the half-line where it is `1`. -/
theorem deriv_smoothTransition_of_one_le {x : ℝ} (h : 1 ≤ x) : deriv smoothTransition x = 0 := by
  have hmax : IsLocalMax smoothTransition x := by
    refine Filter.Eventually.of_forall fun y => ?_
    rw [smoothTransition.one_of_one_le h]
    exact smoothTransition.le_one y
  exact hmax.deriv_eq_zero

/-- For positive `x` the quantity `expNegInvGlue x / x ^ 2` is at most `2`. -/
theorem expNegInvGlue_mul_inv_sq_le {x : ℝ} (hx : 0 < x) : expNegInvGlue x * (x ^ 2)⁻¹ ≤ 2 := by
  have h2 : expNegInvGlue x = Real.exp (-x⁻¹) := by simp [expNegInvGlue, not_le.2 hx]
  rw [h2, Real.exp_neg]
  have hy : 0 < x⁻¹ := inv_pos.2 hx
  have hq := quadratic_le_exp_of_nonneg hy.le
  have he : 0 < Real.exp x⁻¹ := Real.exp_pos _
  rw [← inv_pow, ← div_eq_inv_mul, div_le_iff₀ he]
  nlinarith

/-- The derivative of the smooth transition is at most `15`. -/
theorem deriv_smoothTransition_le (t : ℝ) : deriv smoothTransition t ≤ 15 := by
  rcases le_or_gt t 0 with h0 | h0
  · rw [deriv_smoothTransition_of_nonpos h0]; norm_num
  rcases le_or_gt 1 t with h1 | h1
  · rw [deriv_smoothTransition_of_one_le h1]; norm_num
  have h1' : 0 < 1 - t := sub_pos.2 h1
  have hf := expNegInvGlue_hasDerivAt_of_pos h0
  have hg : HasDerivAt (fun y : ℝ => expNegInvGlue (1 - y))
      (-(expNegInvGlue (1 - t) * ((1 - t) ^ 2)⁻¹)) t := by
    have h := expNegInvGlue_hasDerivAt_of_pos h1'
    have h' := h.comp t ((hasDerivAt_id t).const_sub 1)
    simpa [Function.comp_def] using h'
  have hA : 0 < expNegInvGlue t := expNegInvGlue.pos_of_pos h0
  have hB : 0 < expNegInvGlue (1 - t) := expNegInvGlue.pos_of_pos h1'
  have hD : 0 < expNegInvGlue t + expNegInvGlue (1 - t) := add_pos hA hB
  have h : HasDerivAt (fun y : ℝ => expNegInvGlue y / (expNegInvGlue y + expNegInvGlue (1 - y)))
      _ t := hf.div (hf.add hg) hD.ne'
  have h2 : (fun y : ℝ => expNegInvGlue y / (expNegInvGlue y + expNegInvGlue (1 - y)))
      = smoothTransition := rfl
  rw [h2] at h
  rw [h.deriv]
  have ha := expNegInvGlue_mul_inv_sq_le h0
  have hb := expNegInvGlue_mul_inv_sq_le h1'
  -- the denominator is at least `exp (-2)`
  have hhalf : Real.exp (-2) ≤ expNegInvGlue t + expNegInvGlue (1 - t) := by
    have e : expNegInvGlue (1 / 2) = Real.exp (-2) := by
      simp [expNegInvGlue]
    rcases le_total t (1 / 2) with ht | ht
    · have := expNegInvGlue.monotone (show (1 / 2 : ℝ) ≤ 1 - t by linarith)
      linarith
    · have := expNegInvGlue.monotone ht
      linarith
  have he2 : (1 : ℝ) / 15 * 2 ≤ Real.exp (-2) := by
    rw [Real.exp_neg]
    have h1 : Real.exp 2 < 7.5 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [this]
      have := exp_one_lt_d9
      have hpos := Real.exp_pos 1
      nlinarith
    have hpos := Real.exp_pos 2
    rw [le_inv_comm₀ (by norm_num) hpos]
    norm_num
    linarith
  rw [div_le_iff₀ (by positivity)]
  set a := expNegInvGlue t
  set b := expNegInvGlue (1 - t)
  set p := a * (t ^ 2)⁻¹
  set q := b * ((1 - t) ^ 2)⁻¹
  have hp0 : 0 ≤ p := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hnum : p * (a + b) - a * (p + -q) = p * b + a * q := by ring
  rw [hnum]
  have h15 : 2 ≤ 15 * (a + b) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right ha hB.le, mul_le_mul_of_nonneg_left hb hA.le,
    mul_pos hD hD]

/-! ### The square wave and the triangle wave -/

/-- A smooth square wave: an even smooth function of period `4` with values in `[-1, 1]`, equal
to `1` on `[-2/3, 2/3]` and to `-1` on `[4/3, 8/3]`, which changes sign under the shift by
`2`. -/
def squareWave (t : ℝ) : ℝ :=
  2 * smoothTransition (1 / 2 + cos (π * t / 2)) - 1

/-- A smooth triangle wave: the primitive of the smooth square wave vanishing at `0`.  It is an
odd smooth function of period `4`, equal to the identity on `[-2/3, 2/3]`, which changes sign
under the shift by `2`. -/
def triangleWave (v : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..v, squareWave t

/-- The smooth square wave is smooth. -/
theorem contDiff_squareWave : ContDiff ℝ ∞ squareWave := by
  unfold squareWave
  have h : ContDiff ℝ ∞ fun t : ℝ => 1 / 2 + cos (π * t / 2) :=
    contDiff_const.add (contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const 2))
  exact (contDiff_const.mul (smoothTransition.contDiff.comp h)).sub contDiff_const

/-- The smooth square wave is continuous. -/
theorem continuous_squareWave : Continuous squareWave :=
  contDiff_squareWave.continuous

/-- The smooth square wave has values in `[-1, 1]`. -/
theorem abs_squareWave_le_one (t : ℝ) : |squareWave t| ≤ 1 := by
  unfold squareWave
  have h0 := smoothTransition.nonneg (1 / 2 + cos (π * t / 2))
  have h1 := smoothTransition.le_one (1 / 2 + cos (π * t / 2))
  rw [abs_le]
  constructor <;> linarith

/-- The smooth square wave changes sign under the shift by `2`. -/
theorem squareWave_add_two (t : ℝ) : squareWave (t + 2) = -squareWave t := by
  unfold squareWave
  have h : π * (t + 2) / 2 = π * t / 2 + π := by ring
  rw [h, cos_add_pi]
  have h2 : 1 / 2 + -cos (π * t / 2) = 1 - (1 / 2 + cos (π * t / 2)) := by ring
  rw [h2, smoothTransition_one_sub]
  ring

/-- The smooth square wave is even. -/
theorem squareWave_neg (t : ℝ) : squareWave (-t) = squareWave t := by
  unfold squareWave
  have h : π * -t / 2 = -(π * t / 2) := by ring
  rw [h, cos_neg]

/-- The smooth square wave is multiplied by `(-1) ^ k` under the shift by `2 k`. -/
theorem squareWave_add_int (t : ℝ) (k : ℤ) :
    squareWave (t + 2 * k) = (-1) ^ k * squareWave t := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h : t + 2 * ((n : ℤ) + 1 : ℤ) = t + 2 * (n : ℤ) + 2 := by push_cast; ring
    rw [h, squareWave_add_two, ih, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    ring
  | pred n ih =>
    have h : t + 2 * ((-(n : ℤ) - 1 : ℤ) : ℝ) + 2 = t + 2 * ((-(n : ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    have h2 := squareWave_add_two (t + 2 * ((-(n : ℤ) - 1 : ℤ) : ℝ))
    rw [h, ih] at h2
    rw [zpow_sub_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    have : squareWave (t + 2 * ((-(n : ℤ) - 1 : ℤ) : ℝ)) = -((-1) ^ (-(n : ℤ)) * squareWave t) := by
      rw [h2]; ring
    rw [this]
    ring

/-- The smooth square wave equals `1` on `[-2/3, 2/3]`. -/
theorem squareWave_of_abs_le {t : ℝ} (h : |t| ≤ 2 / 3) : squareWave t = 1 := by
  unfold squareWave
  have hc : 1 / 2 ≤ cos (π * t / 2) := by
    rw [← cos_abs, ← cos_pi_div_three]
    have hpi := pi_pos
    have ht : |π * t / 2| = π * |t| / 2 := by
      rw [abs_div, abs_mul, abs_of_pos hpi, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [ht]
    apply cos_le_cos_of_nonneg_of_le_pi
    · positivity
    · linarith
    · nlinarith [abs_nonneg t]
  rw [smoothTransition.one_of_one_le (by linarith)]
  norm_num

/-- The smooth square wave is nonnegative on `[-1, 1]`. -/
theorem squareWave_nonneg {t : ℝ} (h : |t| ≤ 1) : 0 ≤ squareWave t := by
  unfold squareWave
  have hpi := pi_pos
  have hc : 0 ≤ cos (π * t / 2) := by
    apply cos_nonneg_of_mem_Icc
    have := abs_le.1 h
    constructor <;> nlinarith
  have hm := smoothTransition.monotone (show (1 / 2 : ℝ) ≤ 1 / 2 + cos (π * t / 2) by linarith)
  rw [smoothTransition_half] at hm
  linarith

/-- The smooth square wave is nonpositive on `[1, 3]`. -/
theorem squareWave_nonpos {t : ℝ} (h : |t - 2| ≤ 1) : squareWave t ≤ 0 := by
  have h2 := squareWave_add_two (t - 2)
  rw [sub_add_cancel] at h2
  rw [h2]
  linarith [squareWave_nonneg h]

/-- The derivative of the smooth square wave is at most `48` in absolute value. -/
theorem abs_deriv_squareWave_le (t : ℝ) : |deriv squareWave t| ≤ 48 := by
  have h1 : HasDerivAt (fun t : ℝ => π * t / 2) (π / 2) t := by
    have := ((hasDerivAt_id t).const_mul π).div_const 2
    simpa using this
  have h2 : HasDerivAt (fun t : ℝ => 1 / 2 + cos (π * t / 2)) (-sin (π * t / 2) * (π / 2)) t :=
    ((hasDerivAt_cos _).comp t h1).const_add _
  have h3 := ((hasDerivAt_smoothTransition _).comp t h2).const_mul 2
  have h4 : HasDerivAt squareWave
      (2 * (deriv smoothTransition (1 / 2 + cos (π * t / 2)) * (-sin (π * t / 2) * (π / 2)))) t :=
    h3.sub_const 1
  rw [h4.deriv]
  have hs := abs_sin_le_one (π * t / 2)
  have hd0 := deriv_smoothTransition_nonneg (1 / 2 + cos (π * t / 2))
  have hd1 := deriv_smoothTransition_le (1 / 2 + cos (π * t / 2))
  have hpi := pi_pos
  have hpi2 := pi_lt_d2
  have e : 2 * (deriv smoothTransition (1 / 2 + cos (π * t / 2)) * (-sin (π * t / 2) * (π / 2))) =
      -(π * deriv smoothTransition (1 / 2 + cos (π * t / 2)) * sin (π * t / 2)) := by ring
  rw [e, abs_neg, abs_mul, abs_mul, abs_of_pos hpi, abs_of_nonneg hd0]
  have : π * deriv smoothTransition (1 / 2 + cos (π * t / 2)) ≤ 48 := by nlinarith
  have hnn : 0 ≤ π * deriv smoothTransition (1 / 2 + cos (π * t / 2)) := by positivity
  nlinarith [abs_nonneg (sin (π * t / 2))]

/-- The smooth triangle wave has the smooth square wave as derivative. -/
theorem hasDerivAt_triangleWave (v : ℝ) : HasDerivAt triangleWave (squareWave v) v :=
  (continuous_squareWave.integral_hasStrictDerivAt 0 v).hasDerivAt

/-- The derivative of the smooth triangle wave is the smooth square wave. -/
theorem deriv_triangleWave : deriv triangleWave = squareWave :=
  funext fun v => (hasDerivAt_triangleWave v).deriv

/-- The smooth triangle wave is smooth. -/
theorem contDiff_triangleWave : ContDiff ℝ ∞ triangleWave := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun v => (hasDerivAt_triangleWave v).differentiableAt, ?_⟩
  rw [deriv_triangleWave]
  exact contDiff_squareWave

/-- The smooth triangle wave is continuous. -/
theorem continuous_triangleWave : Continuous triangleWave :=
  contDiff_triangleWave.continuous

/-- The smooth triangle wave is the identity on `[-2/3, 2/3]`. -/
theorem triangleWave_of_abs_le {v : ℝ} (h : |v| ≤ 2 / 3) : triangleWave v = v := by
  unfold triangleWave
  have hc : ∀ t ∈ uIcc (0 : ℝ) v, squareWave t = 1 := by
    intro t ht
    apply squareWave_of_abs_le
    rcases le_total 0 v with hv | hv
    · rw [uIcc_of_le hv] at ht
      rw [abs_of_nonneg hv] at h
      rw [abs_of_nonneg ht.1]
      linarith [ht.2]
    · rw [uIcc_of_ge hv] at ht
      rw [abs_of_nonpos hv] at h
      rw [abs_of_nonpos ht.2]
      linarith [ht.1]
  rw [intervalIntegral.integral_congr hc]
  simp

/-- The smooth triangle wave is odd. -/
theorem triangleWave_neg (v : ℝ) : triangleWave (-v) = -triangleWave v := by
  unfold triangleWave
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := v) squareWave
  simp only [squareWave_neg, neg_zero] at h
  rw [h, intervalIntegral.integral_symm]

/-- The integral of the smooth square wave over a half period vanishes. -/
theorem integral_squareWave_zero_two : ∫ t in (0 : ℝ)..2, squareWave t = 0 := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2) squareWave 2
  have h2 : ∀ x : ℝ, squareWave (2 - x) = -squareWave x := by
    intro x
    have := squareWave_add_two (-x)
    rw [squareWave_neg] at this
    rw [← this]
    congr 1
    ring
  simp only [h2, sub_self, sub_zero] at h
  rw [intervalIntegral.integral_neg] at h
  linarith

/-- The smooth triangle wave changes sign under the shift by `2`. -/
theorem triangleWave_add_two (v : ℝ) : triangleWave (v + 2) = -triangleWave v := by
  unfold triangleWave
  have hi : ∀ a b : ℝ, IntervalIntegrable squareWave MeasureTheory.volume a b :=
    fun a b => continuous_squareWave.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 2) (hi 2 (v + 2)),
    integral_squareWave_zero_two, zero_add]
  have h := intervalIntegral.integral_comp_add_right (a := 0) (b := v) squareWave 2
  simp only [squareWave_add_two, zero_add] at h
  rw [← h, intervalIntegral.integral_neg]

/-- The smooth triangle wave is multiplied by `(-1) ^ k` under the shift by `2 k`. -/
theorem triangleWave_add_int (v : ℝ) (k : ℤ) :
    triangleWave (v + 2 * k) = (-1) ^ k * triangleWave v := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h : v + 2 * ((n : ℤ) + 1 : ℤ) = v + 2 * (n : ℤ) + 2 := by push_cast; ring
    rw [h, triangleWave_add_two, ih, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    ring
  | pred n ih =>
    have h : v + 2 * ((-(n : ℤ) - 1 : ℤ) : ℝ) + 2 = v + 2 * ((-(n : ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    have h2 := triangleWave_add_two (v + 2 * ((-(n : ℤ) - 1 : ℤ) : ℝ))
    rw [h, ih] at h2
    rw [zpow_sub_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    have : triangleWave (v + 2 * ((-(n : ℤ) - 1 : ℤ) : ℝ)) =
        -((-1) ^ (-(n : ℤ)) * triangleWave v) := by
      rw [h2]; ring
    rw [this]
    ring

/-- The smooth triangle wave is bounded by the absolute value of its argument. -/
theorem abs_triangleWave_le (v : ℝ) : |triangleWave v| ≤ |v| := by
  unfold triangleWave
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := v) (C := 1)
    (f := squareWave) (fun x _ => by rw [Real.norm_eq_abs]; exact abs_squareWave_le_one x)
  simpa using h

/-- The smooth triangle wave is monotone on `[-1, 1]`. -/
theorem monotoneOn_triangleWave : MonotoneOn triangleWave (Icc (-1) 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) continuous_triangleWave.continuousOn
    (fun x _ => (hasDerivAt_triangleWave x).differentiableAt.differentiableWithinAt)
  intro x hx
  rw [interior_Icc] at hx
  rw [deriv_triangleWave]
  exact squareWave_nonneg (abs_le.2 ⟨hx.1.le, hx.2.le⟩)

/-- On `[-1, 1]` the smooth triangle wave is at least `2/3` in absolute value outside
`[-2/3, 2/3]`. -/
theorem two_thirds_le_abs_triangleWave {x : ℝ} (h1 : 2 / 3 ≤ |x|) (h2 : |x| ≤ 1) :
    2 / 3 ≤ |triangleWave x| := by
  have key : ∀ y : ℝ, 2 / 3 ≤ y → y ≤ 1 → 2 / 3 ≤ triangleWave y := by
    intro y hy1 hy2
    have hm := monotoneOn_triangleWave (a := 2 / 3) (b := y) ⟨by norm_num, by norm_num⟩
      ⟨by linarith, hy2⟩ hy1
    rw [triangleWave_of_abs_le (by rw [abs_of_nonneg]; norm_num)] at hm
    exact hm
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h1 h2
    exact (key x h1 h2).trans (le_abs_self _)
  · rw [abs_of_nonpos hx] at h1 h2
    have := key (-x) h1 h2
    rw [triangleWave_neg] at this
    exact this.trans (neg_le_abs _)

/-- Every real number is within distance `1` of an even integer. -/
theorem exists_int_abs_sub_two_mul_le (v : ℝ) : ∃ k : ℤ, |v - 2 * k| ≤ 1 := by
  refine ⟨round (v / 2), ?_⟩
  have h := abs_sub_round (v / 2)
  have e : v - 2 * (round (v / 2) : ℝ) = 2 * (v / 2 - round (v / 2)) := by ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Near an even integer `2 k` the smooth triangle wave is `v ↦ (-1) ^ k (v - 2 k)`. -/
theorem triangleWave_of_abs_sub_le {v : ℝ} {k : ℤ} (h : |v - 2 * k| ≤ 2 / 3) :
    triangleWave v = (-1) ^ k * (v - 2 * k) := by
  have h1 := triangleWave_add_int (v - 2 * k) k
  rw [sub_add_cancel] at h1
  rw [h1, triangleWave_of_abs_le h]

/-- Near an even integer `2 k` the smooth square wave is constant equal to `(-1) ^ k`. -/
theorem squareWave_of_abs_sub_le {v : ℝ} {k : ℤ} (h : |v - 2 * k| ≤ 2 / 3) :
    squareWave v = (-1) ^ k := by
  have h1 := squareWave_add_int (v - 2 * k) k
  rw [sub_add_cancel] at h1
  rw [h1, squareWave_of_abs_le h, mul_one]

/-- For every real `v` there is an even integer `2 k` with `|v - 2 k| ≤ |triangleWave v|`, unless
`|triangleWave v| ≥ 2/3`. -/
theorem exists_int_abs_sub_le_abs_triangleWave (v : ℝ) :
    ∃ k : ℤ, |v - 2 * k| ≤ 1 ∧ (|v - 2 * k| ≤ 2 / 3 ∨ 2 / 3 ≤ |triangleWave v|) := by
  obtain ⟨k, hk⟩ := exists_int_abs_sub_two_mul_le v
  refine ⟨k, hk, ?_⟩
  rcases le_total |v - 2 * k| (2 / 3) with h | h
  · exact Or.inl h
  · right
    have h1 := triangleWave_add_int (v - 2 * k) k
    rw [sub_add_cancel] at h1
    rw [h1, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    exact two_thirds_le_abs_triangleWave h hk

end Real
