/-
The conformal map of the unit disc onto a half disc.
-/
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The conformal map of the disc onto a half disc

The closed unit disc is cut along its diameter into two half discs.  Each of them is conformally a
disc again: the map `ComplementaryLemmas.HalfDisc.ofDisc` carries the closed disc onto the closed upper
half disc, continuously up to the boundary and holomorphically inside, and its mirror image
`ComplementaryLemmas.HalfDisc.ofDiscLower` does the same for the lower half disc.  So the disc is obtained
from two discs that are sewn along half of their boundary circles.

## Main definitions

* `ComplementaryLemmas.HalfDisc.ofDisc`, `ComplementaryLemmas.HalfDisc.ofDiscLower`: the two maps.
* `ComplementaryLemmas.HalfDisc.toDisc`: the inverse of the first, a rational map.
* `ComplementaryLemmas.HalfDisc.angle`: the map of angles on the upper half circle.

## Main results

* `ComplementaryLemmas.HalfDisc.bijOn_ofDisc`, `ComplementaryLemmas.HalfDisc.continuousOn_ofDisc`,
  `ComplementaryLemmas.HalfDisc.differentiableOn_ofDisc`: the conformal map.
* `ComplementaryLemmas.HalfDisc.image_lower_arc`: the lower half circle goes onto the diameter.
* `ComplementaryLemmas.HalfDisc.ofDisc_exp`, `ComplementaryLemmas.HalfDisc.contDiffOn_angle`,
  `ComplementaryLemmas.HalfDisc.deriv_angle_pos`: the upper half circle goes to itself, by a smooth map of
  angles with positive derivative off the ends.
* `ComplementaryLemmas.HalfDisc.ofDisc_eq_ofDiscLower_iff`: the points that the two maps identify.
-/

open Complex Set Metric
open scoped ComplexConjugate

noncomputable section

namespace ComplementaryLemmas.HalfDisc

/-- The closed upper half of the unit disc. -/
def upper : Set ℂ := {w | normSq w ≤ 1 ∧ 0 ≤ w.im}

/-- The rational map that opens the closed upper half disc up to the closed disc. -/
def toDisc (w : ℂ) : ℂ :=
  ((1 + w) ^ 2 - I * (1 - w) ^ 2) / ((1 + w) ^ 2 + I * (1 - w) ^ 2)

/-- The inverse map, from the closed disc to the closed upper half disc. -/
def ofDisc (z : ℂ) : ℂ :=
  (sqrt I * sqrt (1 + z) - sqrt (1 - z)) / (sqrt I * sqrt (1 + z) + sqrt (1 - z))

/-- The closed unit disc in terms of the square of the norm. -/
theorem mem_closedBall_iff {z : ℂ} : z ∈ closedBall (0 : ℂ) 1 ↔ normSq z ≤ 1 := by
  rw [mem_closedBall_zero_iff, normSq_eq_norm_sq, sq_le_one_iff₀ (norm_nonneg z)]

/-- The open unit disc in terms of the square of the norm. -/
theorem mem_ball_iff {z : ℂ} : z ∈ ball (0 : ℂ) 1 ↔ normSq z < 1 := by
  rw [mem_ball_zero_iff, normSq_eq_norm_sq, sq_lt_one_iff₀ (norm_nonneg z)]

/-- The square root squares to the number. -/
theorem sq_sqrt (z : ℂ) : sqrt z ^ 2 = z := by
  simp [sqrt]

/-- The square root has nonnegative real part. -/
theorem re_sqrt_nonneg (z : ℂ) : 0 ≤ (sqrt z).re := by
  rw [sqrt, cpow_inv_two_re]
  positivity

/-- The square root of a number with nonnegative real part lies in the sector about the positive
real axis of angle half a right angle on either side. -/
theorem abs_im_sqrt_le {z : ℂ} (hz : 0 ≤ z.re) : |(sqrt z).im| ≤ (sqrt z).re := by
  have h := congrArg re (sq_sqrt z)
  rw [pow_two, mul_re] at h
  exact abs_le_of_sq_le_sq (by nlinarith) (re_sqrt_nonneg z)

/-! ### The rational map -/

/-- The squares of the norms of numerator and denominator of `toDisc w` differ by a positive
multiple of `(1 - |w|²) Im w`. -/
theorem normSq_numerator_add (w : ℂ) :
    normSq ((1 + w) ^ 2 - I * (1 - w) ^ 2) + 16 * ((1 - normSq w) * w.im) =
      normSq ((1 + w) ^ 2 + I * (1 - w) ^ 2) := by
  simp only [normSq_apply, pow_two, add_re, sub_re, mul_re, add_im, sub_im, mul_im, I_re, I_im,
    one_re, one_im]
  ring

/-- The denominator of `toDisc w` has no zero in the closed upper half disc. -/
theorem denominator_ne_zero {w : ℂ} (hw : w ∈ upper) :
    (1 + w) ^ 2 + I * (1 - w) ^ 2 ≠ 0 := by
  intro h
  have hN := normSq_numerator_add w
  rw [h, map_zero] at hN
  have h0 : (1 + w) ^ 2 - I * (1 - w) ^ 2 = 0 := normSq_eq_zero.1
    (le_antisymm (by nlinarith [mul_nonneg (sub_nonneg.2 hw.1) hw.2]) (normSq_nonneg _))
  have h1 : (1 + w) ^ 2 = 0 := by linear_combination (1 / 2) * (h + h0)
  have h2 : w = -1 := by linear_combination pow_eq_zero_iff two_ne_zero |>.1 h1
  rw [h2] at h
  norm_num at h

/-- The defect `1 - |z|²` of the image `z` of `w` is a positive multiple of `(1 - |w|²) Im w`. -/
theorem one_sub_normSq_toDisc {w : ℂ} (hw : w ∈ upper) :
    (1 - normSq (toDisc w)) * normSq ((1 + w) ^ 2 + I * (1 - w) ^ 2) =
      16 * ((1 - normSq w) * w.im) := by
  have hD := normSq_pos.2 (denominator_ne_zero hw)
  rw [toDisc, normSq_div, sub_mul, div_mul_cancel₀ _ hD.ne', one_mul,
    ← normSq_numerator_add w]
  ring

/-- The imaginary part of the image of `w`. -/
theorem toDisc_im {w : ℂ} (hw : w ∈ upper) :
    (toDisc w).im * normSq ((1 + w) ^ 2 + I * (1 - w) ^ 2) =
      2 * (4 * w.im ^ 2 - (1 - normSq w) ^ 2) := by
  have hD := normSq_pos.2 (denominator_ne_zero hw)
  rw [toDisc, div_im, sub_mul, div_mul_cancel₀ _ hD.ne', div_mul_cancel₀ _ hD.ne']
  simp only [normSq_apply, pow_two, add_re, sub_re, mul_re, add_im, sub_im, mul_im, I_re, I_im,
    one_re, one_im]
  ring

/-- The closed upper half disc goes into the closed disc. -/
theorem mapsTo_toDisc : MapsTo toDisc upper (closedBall 0 1) := by
  intro w hw
  have hD := normSq_pos.2 (denominator_ne_zero hw)
  have h := one_sub_normSq_toDisc hw
  have h' : 0 ≤ (1 - normSq w) * w.im := mul_nonneg (sub_nonneg.2 hw.1) hw.2
  rw [mem_closedBall_iff]
  by_contra! hlt
  nlinarith

/-- The rational map is injective on the closed upper half disc. -/
theorem injOn_toDisc : InjOn toDisc upper := by
  intro w hw v hv h
  have h1 : ((1 + w) * (1 - v)) ^ 2 = ((1 + v) * (1 - w)) ^ 2 := by
    have h2 := (div_eq_div_iff (denominator_ne_zero hw) (denominator_ne_zero hv)).1 h
    have h3 : I * (((1 + w) * (1 - v)) ^ 2 - ((1 + v) * (1 - w)) ^ 2) = 0 := by
      linear_combination (1 / 2) * h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left I_ne_zero)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
  · linear_combination (1 / 2) * h2
  · have h3 : w * v = 1 := by linear_combination (-1 / 2) * h2
    have h4 : normSq w * normSq v = 1 := by rw [← map_mul, h3, map_one]
    have h5 : normSq w = 1 := by nlinarith [hw.1, hv.1, normSq_nonneg w, normSq_nonneg v]
    have h6 : v = conj w := by
      have : w * conj w = 1 := by rw [mul_conj, h5, ofReal_one]
      have hw0 : w ≠ 0 := left_ne_zero_of_mul_eq_one h3
      exact mul_left_cancel₀ hw0 (h3.trans this.symm)
    have h7 : w.im = 0 := by
      have := hv.2
      rw [h6, conj_im] at this
      exact le_antisymm (by linarith) hw.2
    rw [h6]
    exact (conj_eq_iff_im.2 h7).symm

/-- The rational map commutes with the reflection in the imaginary axis. -/
theorem toDisc_neg_conj (w : ℂ) : toDisc (-conj w) = -conj (toDisc w) := by
  have hN : (1 + -conj w) ^ 2 - I * (1 - -conj w) ^ 2 =
      -I * conj ((1 + w) ^ 2 - I * (1 - w) ^ 2) := by
    simp only [map_sub, map_pow, map_add, map_mul, map_one, conj_I]
    linear_combination (1 - conj w) ^ 2 * I_sq
  have hD : (1 + -conj w) ^ 2 + I * (1 - -conj w) ^ 2 =
      I * conj ((1 + w) ^ 2 + I * (1 - w) ^ 2) := by
    simp only [map_sub, map_pow, map_add, map_mul, map_one, conj_I]
    linear_combination (1 - conj w) ^ 2 * I_sq
  rw [toDisc, hN, hD, toDisc, map_div₀, neg_mul, neg_div, mul_div_mul_left _ _ I_ne_zero]

/-! ### The inverse map -/

/-- The product of the square root of `1 + z` and the conjugate of the square root of `1 - z`. -/
def sector (z : ℂ) : ℂ := sqrt (1 + z) * conj (sqrt (1 - z))

/-- The real part of the square of `sector z`. -/
theorem re_sector_sq (z : ℂ) : (sector z).re ^ 2 - (sector z).im ^ 2 = 1 - normSq z := by
  have h : sector z ^ 2 = (1 + z) * conj (1 - z) := by
    rw [sector, mul_pow, sq_sqrt, ← map_pow, sq_sqrt]
  have h' := congrArg re h
  simp only [pow_two, mul_re, map_sub, map_one, sub_re, add_re, one_re, conj_re, sub_im, add_im,
    one_im, conj_im] at h'
  rw [normSq_apply]
  linarith

/-- For `z` in the closed disc `1 + z` has nonnegative real part. -/
theorem re_one_add_nonneg {z : ℂ} (hz : normSq z ≤ 1) : 0 ≤ (1 + z).re := by
  rw [normSq_apply] at hz
  rw [add_re, one_re]
  nlinarith [mul_self_nonneg z.im, mul_self_nonneg (z.re - 1)]

/-- For `z` in the closed disc `1 - z` has nonnegative real part. -/
theorem re_one_sub_nonneg {z : ℂ} (hz : normSq z ≤ 1) : 0 ≤ (1 - z).re := by
  rw [sub_eq_add_neg]
  exact re_one_add_nonneg (by rwa [normSq_neg])

/-- For `z` in the closed disc `sector z` has nonnegative real part. -/
theorem re_sector_nonneg {z : ℂ} (hz : normSq z ≤ 1) : 0 ≤ (sector z).re := by
  have h1 := abs_im_sqrt_le (re_one_add_nonneg hz)
  have h2 := abs_im_sqrt_le (re_one_sub_nonneg hz)
  have h3 := mul_le_mul h1 h2 (abs_nonneg _) (re_sqrt_nonneg _)
  rw [← abs_mul] at h3
  rw [sector, mul_re, conj_re, conj_im]
  linarith [neg_abs_le ((sqrt (1 + z)).im * (sqrt (1 - z)).im)]

/-- For `z` in the closed disc `sector z` lies in the sector about the positive real axis of angle
half a right angle on either side. -/
theorem abs_im_sector_le {z : ℂ} (hz : normSq z ≤ 1) : |(sector z).im| ≤ (sector z).re :=
  abs_le_of_sq_le_sq (by linarith [re_sector_sq z]) (re_sector_nonneg hz)

/-- Multiplication by the square root of `i` turns that sector into the first quadrant. -/
theorem sqrt_I_mul_nonneg (x : ℂ) :
    0 ≤ x.re - x.im → 0 ≤ x.re + x.im → 0 ≤ (sqrt I * x).re ∧ 0 ≤ (sqrt I * x).im := by
  intro h1 h2
  have h : sqrt I * x = (√2⁻¹ : ℝ) * ((x.re - x.im : ℝ) + (x.re + x.im : ℝ) * I) := by
    rw [sqrt_I]
    apply Complex.ext <;> simp <;> ring
  rw [h, re_ofReal_mul, im_ofReal_mul]
  constructor
  · exact mul_nonneg (Real.sqrt_nonneg _) (by simpa using h1)
  · exact mul_nonneg (Real.sqrt_nonneg _) (by simpa using h2)

/-- The product of the first term of the formula for `ofDisc z` and the conjugate of the second
lies in the closed first quadrant. -/
theorem quadrant {z : ℂ} (hz : normSq z ≤ 1) :
    0 ≤ (sqrt I * sqrt (1 + z) * conj (sqrt (1 - z))).re ∧
      0 ≤ (sqrt I * sqrt (1 + z) * conj (sqrt (1 - z))).im := by
  rw [mul_assoc]
  have h := abs_le.1 (abs_im_sector_le hz)
  exact sqrt_I_mul_nonneg (sector z) (by linarith) (by linarith)

/-- The square of the first term of the formula for `ofDisc z`. -/
theorem sq_sqrt_I_mul (z : ℂ) : (sqrt I * sqrt (1 + z)) ^ 2 = I * (1 + z) := by
  rw [mul_pow, sq_sqrt, sq_sqrt]

/-- The denominator of `ofDisc z` has no zero in the closed disc. -/
theorem ofDisc_denominator_ne_zero {z : ℂ} (hz : normSq z ≤ 1) :
    sqrt I * sqrt (1 + z) + sqrt (1 - z) ≠ 0 := by
  intro h
  have h1 := (quadrant hz).1
  rw [eq_neg_of_add_eq_zero_left h, neg_mul, mul_conj, neg_re, ofReal_re] at h1
  have h2 : sqrt (1 - z) = 0 := normSq_eq_zero.1 (le_antisymm (by linarith) (normSq_nonneg _))
  have h3 := sq_sqrt (1 - z)
  have h4 := sq_sqrt_I_mul z
  rw [h2] at h h3
  rw [add_zero] at h
  rw [h] at h4
  have h5 : (I : ℂ) * 2 = 0 := by linear_combination -h4 - I * h3
  simp at h5

/-- The closed disc goes into the closed upper half disc. -/
theorem ofDisc_mem_upper {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : ofDisc z ∈ upper := by
  rw [mem_closedBall_iff] at hz
  have hD := normSq_pos.2 (ofDisc_denominator_ne_zero hz)
  obtain ⟨h1, h2⟩ := quadrant hz
  constructor
  · rw [ofDisc, normSq_div, div_le_one hD, normSq_add, normSq_sub]
    linarith
  · have h3 : (ofDisc z).im = 2 * (sqrt I * sqrt (1 + z) * conj (sqrt (1 - z))).im /
        normSq (sqrt I * sqrt (1 + z) + sqrt (1 - z)) := by
      rw [ofDisc, div_im, ← sub_div]
      congr 1
      simp only [mul_im, sub_im, add_re, sub_re, add_im, conj_re, conj_im]
      ring
    rw [h3]
    positivity

/-- The rational map is a left inverse on the closed disc. -/
theorem toDisc_ofDisc {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : toDisc (ofDisc z) = z := by
  have hD := ofDisc_denominator_ne_zero (mem_closedBall_iff.1 hz)
  have ha := sq_sqrt_I_mul z
  have hb := sq_sqrt (1 - z)
  have hw := denominator_ne_zero (ofDisc_mem_upper hz)
  rw [toDisc, div_eq_iff hw]
  rw [ofDisc]
  generalize sqrt I * sqrt (1 + z) = a at *
  generalize sqrt (1 - z) = b at *
  have h1 : 1 + (a - b) / (a + b) = 2 * a / (a + b) := by field_simp; ring
  have h2 : 1 - (a - b) / (a + b) = 2 * b / (a + b) := by field_simp; ring
  rw [h1, h2, div_pow, div_pow, mul_pow, mul_pow, ha, hb]
  field_simp
  ring

/-- The closed disc goes bijectively onto the closed upper half disc. -/
theorem bijOn_ofDisc : BijOn ofDisc (closedBall 0 1) upper := by
  refine ⟨fun z hz => ofDisc_mem_upper hz, fun z hz v hv h => ?_, fun w hw => ?_⟩
  · rw [← toDisc_ofDisc hz, h, toDisc_ofDisc hv]
  · exact ⟨toDisc w, mapsTo_toDisc hw,
      injOn_toDisc (ofDisc_mem_upper (mapsTo_toDisc hw)) hw (toDisc_ofDisc (mapsTo_toDisc hw))⟩

/-- The rational map is a right inverse on the closed upper half disc. -/
theorem ofDisc_toDisc {w : ℂ} (hw : w ∈ upper) : ofDisc (toDisc w) = w :=
  injOn_toDisc (ofDisc_mem_upper (mapsTo_toDisc hw)) hw (toDisc_ofDisc (mapsTo_toDisc hw))

/-- The map onto the upper half disc is continuous up to the boundary. -/
theorem continuousOn_ofDisc : ContinuousOn ofDisc (closedBall 0 1) := by
  have hs : ∀ {f : ℂ → ℂ}, Continuous f → (∀ z ∈ closedBall (0 : ℂ) 1, 0 ≤ (f z).re) →
      ContinuousOn (fun z => sqrt (f z)) (closedBall 0 1) := fun hf h z hz =>
    (ContinuousAt.comp (f := _) (continuousAt_cpow_const_of_re_pos (Or.inl (h z hz))
      (by norm_num)) hf.continuousAt).continuousWithinAt
  have h1 := hs (f := fun z => 1 + z) (by fun_prop)
    fun z hz => re_one_add_nonneg (mem_closedBall_iff.1 hz)
  have h2 := hs (f := fun z => 1 - z) (by fun_prop)
    fun z hz => re_one_sub_nonneg (mem_closedBall_iff.1 hz)
  exact ((continuousOn_const.mul h1).sub h2).div ((continuousOn_const.mul h1).add h2)
    fun z hz => ofDisc_denominator_ne_zero (mem_closedBall_iff.1 hz)

/-- The map onto the upper half disc is holomorphic inside the disc. -/
theorem differentiableOn_ofDisc : DifferentiableOn ℂ ofDisc (ball 0 1) := by
  have hre : ∀ {z : ℂ}, normSq z < 1 → 0 < (1 + z).re := fun {z} hz => by
    rw [normSq_apply] at hz
    rw [add_re, one_re]
    nlinarith [mul_self_nonneg z.im, mul_self_nonneg (z.re - 1)]
  intro z hz
  rw [mem_ball_iff] at hz
  have h1 : DifferentiableAt ℂ (fun z => sqrt (1 + z)) z :=
    (differentiableAt_id.const_add 1).cpow_const (Or.inl (hre hz))
  have h2 : DifferentiableAt ℂ (fun z => sqrt (1 - z)) z :=
    (differentiableAt_id.const_sub 1).cpow_const (Or.inl (by
      have := hre (z := -z) (by rwa [normSq_neg])
      rwa [← sub_eq_add_neg] at this))
  exact (((h1.const_mul _).sub h2).div ((h1.const_mul _).add h2)
    (ofDisc_denominator_ne_zero hz.le)).differentiableWithinAt

/-- The map onto the upper half disc commutes with the reflection in the imaginary axis. -/
theorem ofDisc_neg_conj {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ofDisc (-conj z) = -conj (ofDisc z) := by
  have hz' : -conj z ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_iff] at hz ⊢
    rwa [normSq_neg, normSq_conj]
  obtain ⟨h1, h2⟩ := ofDisc_mem_upper hz
  have hw : -conj (ofDisc z) ∈ upper := ⟨by rwa [normSq_neg, normSq_conj], by simpa using h2⟩
  refine injOn_toDisc (ofDisc_mem_upper hz') hw ?_
  rw [toDisc_ofDisc hz', toDisc_neg_conj, toDisc_ofDisc hz]

/-- The points of the closed disc that go to the diameter are those of the closed lower half of
the unit circle. -/
theorem im_ofDisc_eq_zero_iff {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (ofDisc z).im = 0 ↔ normSq z = 1 ∧ z.im ≤ 0 := by
  have hw := ofDisc_mem_upper hz
  have hD := normSq_pos.2 (denominator_ne_zero hw)
  have h1 := one_sub_normSq_toDisc hw
  have h2 := toDisc_im hw
  rw [toDisc_ofDisc hz] at h1 h2
  constructor
  · intro h
    rw [h] at h1 h2
    constructor
    · rw [mul_zero, mul_zero, mul_eq_zero, or_iff_left hD.ne'] at h1
      linarith
    · by_contra! hlt
      nlinarith [mul_pos hlt hD, sq_nonneg (1 - normSq (ofDisc z))]
  · rintro ⟨h, him⟩
    rw [h, sub_self, zero_mul, eq_comm, mul_eq_zero, mul_eq_zero] at h1
    rcases h1 with h1 | h1 | h1
    · norm_num at h1
    · rw [h1] at h2
      have h3 : (ofDisc z).im ^ 2 ≤ 0 := by nlinarith [mul_nonneg (neg_nonneg.2 him) hD.le]
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))
    · exact h1

/-- The number `1 - i x` is not zero for real `x`. -/
theorem one_sub_ofReal_mul_I_ne_zero (x : ℝ) : 1 - (x : ℂ) * I ≠ 0 := by
  intro h
  have := congrArg re h
  simp at this

/-- The point of the unit circle at angle `φ` in terms of the tangent of half the angle. -/
theorem exp_eq_tan {φ : ℝ} (hφ : Real.cos (φ / 2) ≠ 0) :
    exp (φ * I) = (1 + Real.tan (φ / 2) * I) / (1 - Real.tan (φ / 2) * I) := by
  have hc : (Real.cos (φ / 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 hφ
  have h1 : exp (φ * I) = (Real.cos (φ / 2) + Real.sin (φ / 2) * I) ^ 2 := by
    rw [ofReal_cos, ofReal_sin, ← exp_mul_I, ← exp_nat_mul]
    congr 1
    push_cast
    ring
  have h2 : (Real.cos (φ / 2) : ℂ) ^ 2 + (Real.sin (φ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (φ / 2)
  have h3 : (Real.tan (φ / 2) : ℂ) * Real.cos (φ / 2) = Real.sin (φ / 2) := by
    exact_mod_cast Real.tan_mul_cos hφ
  rw [eq_div_iff (one_sub_ofReal_mul_I_ne_zero _), h1, ← mul_left_inj' hc]
  linear_combination (-(Real.cos (φ / 2) + Real.sin (φ / 2) * I) ^ 2 * I - I) * h3 +
    (Real.cos (φ / 2) + Real.sin (φ / 2) * I) * h2 -
      (Real.cos (φ / 2) + Real.sin (φ / 2) * I) * (Real.sin (φ / 2)) ^ 2 * I_sq

/-- The point at angle `φ` of the unit circle goes to the point at angle
`2 arctan (tan² (φ / 2))`. -/
theorem toDisc_exp {φ : ℝ} (hφ : Real.cos (φ / 2) ≠ 0) :
    toDisc (exp (φ * I)) = exp ((2 * Real.arctan (Real.tan (φ / 2) ^ 2) : ℝ) * I) := by
  have h0 : Real.cos (2 * Real.arctan (Real.tan (φ / 2) ^ 2) / 2) ≠ 0 := by
    rw [mul_div_cancel_left₀ _ two_ne_zero]
    exact (Real.cos_arctan_pos _).ne'
  rw [exp_eq_tan hφ, exp_eq_tan h0, mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan]
  have h1 := one_sub_ofReal_mul_I_ne_zero (Real.tan (φ / 2))
  have h2 := one_sub_ofReal_mul_I_ne_zero (Real.tan (φ / 2) ^ 2)
  have h3 : 1 + (1 + (Real.tan (φ / 2) : ℂ) * I) / (1 - Real.tan (φ / 2) * I) =
      2 / (1 - Real.tan (φ / 2) * I) := by
    field_simp
    ring
  have h4 : 1 - (1 + (Real.tan (φ / 2) : ℂ) * I) / (1 - Real.tan (φ / 2) * I) =
      -2 * Real.tan (φ / 2) * I / (1 - Real.tan (φ / 2) * I) := by
    field_simp
    ring
  rw [toDisc, h3, h4]
  generalize Real.tan (φ / 2) = τ at *
  have h5 : (2 / (1 - (τ : ℂ) * I)) ^ 2 - I * (-2 * τ * I / (1 - τ * I)) ^ 2 =
      4 / (1 - τ * I) ^ 2 * (1 + (τ ^ 2 : ℝ) * I) := by
    push_cast
    field_simp
    linear_combination -4 * (τ : ℂ) ^ 2 * I * I_sq
  have h6 : (2 / (1 - (τ : ℂ) * I)) ^ 2 + I * (-2 * τ * I / (1 - τ * I)) ^ 2 =
      4 / (1 - τ * I) ^ 2 * (1 - (τ ^ 2 : ℝ) * I) := by
    push_cast
    field_simp
    linear_combination 4 * (τ : ℂ) ^ 2 * I * I_sq
  rw [h5, h6, mul_div_mul_left _ _ (div_ne_zero (by norm_num) (pow_ne_zero 2 h1))]

/-- The closed lower half circle goes onto the diameter. -/
theorem image_lower_arc : (fun θ : ℝ => ofDisc (exp ((-θ : ℝ) * I))) '' Icc 0 Real.pi =
    (↑) '' Icc (-1 : ℝ) 1 := by
  have hcirc : ∀ θ : ℝ, exp ((-θ : ℝ) * I) ∈ closedBall (0 : ℂ) 1 := fun θ => by
    rw [mem_closedBall_zero_iff, norm_exp_ofReal_mul_I]
  ext w
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    have h0 : (ofDisc (exp ((-θ : ℝ) * I))).im = 0 := by
      rw [im_ofDisc_eq_zero_iff (hcirc θ), normSq_eq_norm_sq, norm_exp_ofReal_mul_I,
        exp_ofReal_mul_I_im, Real.sin_neg]
      exact ⟨one_pow 2, neg_nonpos.2 (Real.sin_nonneg_of_mem_Icc hθ)⟩
    have h1 := (ofDisc_mem_upper (hcirc θ)).1
    rw [normSq_apply, h0, mul_zero, add_zero] at h1
    exact ⟨_, abs_le.1 (abs_le_one_iff_mul_self_le_one.2 h1), Complex.ext rfl h0.symm⟩
  · rintro ⟨x, hx, rfl⟩
    have hx' : (x : ℂ) ∈ upper := ⟨by
      rw [normSq_ofReal]
      exact abs_le_one_iff_mul_self_le_one.1 (abs_le.2 hx), (ofReal_im x).ge⟩
    obtain ⟨z, hz, h⟩ := bijOn_ofDisc.surjOn hx'
    obtain ⟨h1, h2⟩ := (im_ofDisc_eq_zero_iff hz).1 (by rw [h, ofReal_im])
    rw [normSq_apply] at h1
    refine ⟨Real.arccos z.re, ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩
    have h3 : exp ((-Real.arccos z.re : ℝ) * I) = z := by
      apply Complex.ext
      · rw [exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_arccos] <;> nlinarith
      · rw [exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_arccos, neg_eq_iff_eq_neg,
          Real.sqrt_eq_iff_mul_self_eq (by nlinarith) (by linarith)]
        linarith
    simp only [h3, h]

/-! ### The angles on the upper half circle -/

/-- The angle on the upper half circle to which `ofDisc` carries the angle `θ`. -/
def angle (θ : ℝ) : ℝ := 2 * Real.arctan √(Real.tan (θ / 2))

/-- The tangent of half an angle of the open upper half circle is positive. -/
theorem tan_half_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : 0 < Real.tan (θ / 2) :=
  Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hθ.1]) (by linarith [hθ.2])

/-- The open upper half circle goes to itself. -/
theorem angle_mem {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : angle θ ∈ Ioo 0 Real.pi := by
  have h1 := Real.arctan_pos.2 (Real.sqrt_pos.2 (tan_half_pos hθ))
  have h2 := Real.arctan_lt_pi_div_two √(Real.tan (θ / 2))
  constructor <;> rw [angle] <;> linarith

/-- The closed upper half circle lies in the closed upper half disc. -/
theorem exp_mem_upper {φ : ℝ} (hφ : φ ∈ Icc 0 Real.pi) : exp (φ * I) ∈ upper := by
  constructor
  · rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
  · rw [exp_ofReal_mul_I_im]
    exact Real.sin_nonneg_of_mem_Icc hφ

/-- The upper half circle goes to itself, the angle `θ` to `angle θ`. -/
theorem ofDisc_exp {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    ofDisc (exp (θ * I)) = exp (angle θ * I) := by
  have hφ := angle_mem hθ
  have h0 : Real.cos (angle θ / 2) ≠ 0 := by
    rw [angle, mul_div_cancel_left₀ _ two_ne_zero]
    exact (Real.cos_arctan_pos _).ne'
  have h1 : toDisc (exp (angle θ * I)) = exp (θ * I) := by
    rw [toDisc_exp h0, angle, mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan,
      Real.sq_sqrt (tan_half_pos hθ).le, Real.arctan_tan (by linarith [hθ.1, Real.pi_pos])
        (by linarith [hθ.2]), mul_div_cancel₀ θ two_ne_zero]
  rw [← h1, ofDisc_toDisc (exp_mem_upper (Ioo_subset_Icc_self hφ))]

/-- The map of angles is smooth off the ends. -/
theorem contDiffOn_angle {n : WithTop ℕ∞} : ContDiffOn ℝ n angle (Ioo 0 Real.pi) := by
  intro θ hθ
  have hc : Real.cos (θ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩).ne'
  have h1 : ContDiffAt ℝ n (fun θ : ℝ => Real.tan (θ / 2)) θ :=
    ContDiffAt.comp (g := Real.tan) (f := fun θ : ℝ => θ / 2) θ (Real.contDiffAt_tan.2 hc)
      (contDiffAt_id.div_const 2)
  exact (contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp θ
    (h1.sqrt (tan_half_pos hθ).ne'))).contDiffWithinAt

/-- The derivative of the map of angles. -/
theorem hasDerivAt_angle {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    HasDerivAt angle ((1 + Real.tan (θ / 2) ^ 2) /
      (2 * √(Real.tan (θ / 2)) * (1 + Real.tan (θ / 2)))) θ := by
  have hc : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have h1 : HasDerivAt (fun θ : ℝ => Real.tan (θ / 2)) (1 / Real.cos (θ / 2) ^ 2 * (1 / 2)) θ :=
    HasDerivAt.comp (h₂ := Real.tan) (h := fun θ : ℝ => θ / 2) θ (Real.hasDerivAt_tan hc.ne')
      ((hasDerivAt_id θ).div_const 2)
  have ht := tan_half_pos hθ
  have h2 := ((h1.sqrt ht.ne').arctan).const_mul 2
  have h3 := Real.sqrt_pos.2 ht
  have h4 : 1 / Real.cos (θ / 2) ^ 2 = 1 + Real.tan (θ / 2) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow]
    field_simp
    linarith [Real.cos_sq_add_sin_sq (θ / 2)]
  convert! h2 using 1
  rw [h4, Real.sq_sqrt ht.le]
  field_simp

/-- The map of angles has positive derivative off the ends. -/
theorem deriv_angle_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : 0 < deriv angle θ := by
  have h := tan_half_pos hθ
  have h' := Real.sqrt_pos.2 h
  rw [(hasDerivAt_angle hθ).deriv]
  positivity

/-- The derivative of the map of angles at the middle of the upper half circle. -/
theorem deriv_angle_pi_div_two : deriv angle (Real.pi / 2) = 1 / 2 := by
  rw [(hasDerivAt_angle ⟨by positivity, by linarith [Real.pi_pos]⟩).deriv,
    show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four]
  norm_num

/-- Past the middle of the upper half circle the derivative of the map of angles is larger. -/
theorem half_lt_deriv_angle {θ : ℝ} (hθ : θ ∈ Ioo (Real.pi / 2) Real.pi) :
    1 / 2 < deriv angle θ := by
  have hθ' : θ ∈ Ioo 0 Real.pi := ⟨(by positivity : 0 < Real.pi / 2).trans hθ.1, hθ.2⟩
  have ht : 1 < Real.tan (θ / 2) := by
    rw [← Real.tan_pi_div_four]
    exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [hθ.2]) (by linarith [hθ.1])
  rw [(hasDerivAt_angle hθ').deriv]
  obtain ⟨u, hu, hut⟩ : ∃ u, 1 < u ∧ u ^ 2 = Real.tan (θ / 2) :=
    ⟨√(Real.tan (θ / 2)), Real.lt_sqrt_of_sq_lt (by simpa using ht), Real.sq_sqrt (by linarith)⟩
  have hu0 : 0 < u := one_pos.trans hu
  rw [← hut, Real.sqrt_sq hu0.le, div_lt_div_iff₀ two_pos (by positivity)]
  nlinarith [mul_pos (sub_pos.2 hu) (sub_pos.2 (one_lt_pow₀ hu three_ne_zero))]

/-! ### The lower half disc -/

/-- The closed lower half of the unit disc. -/
def lower : Set ℂ := {w | normSq w ≤ 1 ∧ w.im ≤ 0}

/-- The map from the closed disc to the closed lower half disc, the mirror image of `ofDisc`. -/
def ofDiscLower (z : ℂ) : ℂ := -ofDisc (-z)

/-- The map onto the lower half disc is the mirror image of the one onto the upper half disc. -/
theorem ofDiscLower_eq {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ofDiscLower z = conj (ofDisc (conj z)) := by
  have hz' : conj z ∈ closedBall (0 : ℂ) 1 := by
    rwa [mem_closedBall_iff, normSq_conj, ← mem_closedBall_iff]
  have h := ofDisc_neg_conj hz'
  rw [conj_conj] at h
  rw [ofDiscLower, h, neg_neg]

/-- The closed disc is symmetric about `0`. -/
theorem neg_mem_closedBall {z : ℂ} : -z ∈ closedBall (0 : ℂ) 1 ↔ z ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_iff, normSq_neg, ← mem_closedBall_iff]

/-- The closed disc goes bijectively onto the closed lower half disc. -/
theorem bijOn_ofDiscLower : BijOn ofDiscLower (closedBall 0 1) lower := by
  refine ⟨fun z hz => ?_, fun z hz v hv h => ?_, fun w hw => ?_⟩
  · obtain ⟨h1, h2⟩ := ofDisc_mem_upper (neg_mem_closedBall.2 hz)
    exact ⟨by rwa [ofDiscLower, normSq_neg], by rw [ofDiscLower, neg_im]; linarith⟩
  · exact neg_injective (bijOn_ofDisc.injOn (neg_mem_closedBall.2 hz) (neg_mem_closedBall.2 hv)
      (neg_injective h))
  · have hw' : -w ∈ upper := ⟨by rw [normSq_neg]; exact hw.1, by rw [neg_im]; linarith [hw.2]⟩
    obtain ⟨z, hz, h⟩ := bijOn_ofDisc.surjOn hw'
    exact ⟨-z, neg_mem_closedBall.2 hz, by rw [ofDiscLower, neg_neg, h, neg_neg]⟩

/-- The map onto the lower half disc is continuous up to the boundary. -/
theorem continuousOn_ofDiscLower : ContinuousOn ofDiscLower (closedBall 0 1) :=
  (continuousOn_ofDisc.comp continuousOn_neg fun _ hz => neg_mem_closedBall.2 hz).neg

/-- The map onto the lower half disc is holomorphic inside the disc. -/
theorem differentiableOn_ofDiscLower : DifferentiableOn ℂ ofDiscLower (ball 0 1) :=
  (differentiableOn_ofDisc.comp differentiable_neg.differentiableOn fun _ hz => by
    rwa [mem_ball_iff, normSq_neg, ← mem_ball_iff]).neg

/-- The lower half circle goes to itself, the angle `-θ` to `-angle θ`. -/
theorem ofDiscLower_exp {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    ofDiscLower (exp ((-θ : ℝ) * I)) = exp ((-angle θ : ℝ) * I) := by
  have h : ∀ t : ℝ, conj (exp (t * I)) = exp ((-t : ℝ) * I) := fun t => by
    rw [← exp_conj, map_mul, conj_I, conj_ofReal, ofReal_neg, mul_neg, neg_mul]
  have h1 : exp ((-θ : ℝ) * I) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_exp_ofReal_mul_I]
  rw [ofDiscLower_eq h1, h, neg_neg, ofDisc_exp hθ, h]

/-! ### The disc cut along its diameter -/

/-- The two half discs cover the disc. -/
theorem upper_union_lower : upper ∪ lower = closedBall 0 1 := by
  ext w
  rw [mem_closedBall_iff]
  constructor
  · rintro (h | h) <;> exact h.1
  · exact fun h => (le_total 0 w.im).imp (fun h' => ⟨h, h'⟩) fun h' => ⟨h, h'⟩

/-- The two maps agree on the arc that they sew: the point of the closed lower half circle of the
first disc and the conjugate point of the second go to the same point of the diameter, and no other
points are identified. -/
theorem ofDisc_eq_ofDiscLower_iff {z v : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hv : v ∈ closedBall (0 : ℂ) 1) :
    ofDisc z = ofDiscLower v ↔ v = conj z ∧ normSq z = 1 ∧ z.im ≤ 0 := by
  have hz' : conj z ∈ closedBall (0 : ℂ) 1 := by
    rwa [mem_closedBall_iff, normSq_conj, ← mem_closedBall_iff]
  have h1 : ofDiscLower (conj z) = conj (ofDisc z) := by rw [ofDiscLower_eq hz', conj_conj]
  constructor
  · intro h
    have h2 : (ofDisc z).im = 0 :=
      le_antisymm (h ▸ (bijOn_ofDiscLower.mapsTo hv).2) (ofDisc_mem_upper hz).2
    refine ⟨bijOn_ofDiscLower.injOn hv hz' ?_, (im_ofDisc_eq_zero_iff hz).1 h2⟩
    rw [h1, ← h, conj_eq_iff_im.2 h2]
  · rintro ⟨rfl, h⟩
    rw [h1, conj_eq_iff_im.2 ((im_ofDisc_eq_zero_iff hz).2 h)]

end ComplementaryLemmas.HalfDisc
