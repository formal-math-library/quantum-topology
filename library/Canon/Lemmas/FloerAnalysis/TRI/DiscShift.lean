/-
Pinches of the disc by translations of the strip with a varying length.
-/
import Canon.Lemmas.FloerAnalysis.TRI.Pinch
import Canon.Lemmas.HeegaardFloer.Translation
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Translations of varying length

On the disc `2 Im z / (1 + |z|²)` is the hyperbolic tangent of `π` times the strip coordinate
along `ℝ`, and `z ↦ (z - i c) / (1 + i c z)` translates the strip.  With `c` a continuous
function of this height in `[-1, 1]` these formulas stay continuous and keep the two edges; where
`c = 1` everything goes to `-i`, where `c = -1` to `i`.  So two such functions pinch the disc
along a line across the strip, turned if need be to a strip with other ends.

## Main results

* `FloerAnalysis.discShift`: the map.
* `FloerAnalysis.shiftPinch`: the pinch at a height.
* `FloerAnalysis.homotopicWith_shiftPinch`: pinches of linearly joined data splice alike.
-/

noncomputable section

namespace FloerAnalysis

open Complex Metric Set HeegaardFloer
open scoped unitInterval Real

/-- The hyperbolic tangent of `π` times the strip coordinate along `ℝ`. -/
def discHeight (z : ℂ) : ℝ :=
  2 * z.im / (1 + normSq z)

/-- The height is continuous. -/
theorem continuous_discHeight : Continuous discHeight :=
  (continuous_const.mul continuous_im).div (continuous_const.add continuous_normSq)
    fun z => by linarith [normSq_nonneg z]

/-- On the circle the height is the imaginary part. -/
theorem discHeight_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : discHeight z = z.im := by
  rw [discHeight, normSq_eq_norm_sq, hz]
  ring

/-- The height lies between `-1` and `1`. -/
theorem discHeight_mem (z : ℂ) : discHeight z ∈ Icc (-1 : ℝ) 1 := by
  have h1 : 0 < 1 + normSq z := by linarith [normSq_nonneg z]
  rw [discHeight, mem_Icc, div_le_one h1, le_div_iff₀ h1, normSq_apply]
  constructor <;> nlinarith [sq_nonneg (z.re), sq_nonneg (z.im - 1), sq_nonneg (z.im + 1)]

/-- The height at `i` is `1`. -/
theorem discHeight_I : discHeight Complex.I = 1 := by
  rw [discHeight_of_norm_eq_one (by simp), I_im]

/-- The height at `-i` is `-1`. -/
theorem discHeight_neg_I : discHeight (-Complex.I) = -1 := by
  rw [discHeight_of_norm_eq_one (by simp), neg_im, I_im]

/-- A length function: continuous with values in `[-1, 1]`, not `1` at height `1` and not `-1` at
height `-1`. -/
structure ShiftProfile where
  /-- The function of the height. -/
  toFun : C(ℝ, ℝ)
  /-- Its values. -/
  mem : ∀ t, toFun t ∈ Icc (-1 : ℝ) 1
  /-- Its value at height `1`. -/
  lt_one : toFun 1 < 1
  /-- Its value at height `-1`. -/
  neg_one_lt : -1 < toFun (-1)

namespace ShiftProfile

variable (f : ShiftProfile)

/-- The linear interpolation of two length functions. -/
def mix (f g : ShiftProfile) (s : I) : ShiftProfile where
  toFun := ⟨fun t => (1 - (s : ℝ)) * f.toFun t + s * g.toFun t, by fun_prop⟩
  mem t := by
    have := f.mem t
    have := g.mem t
    have := s.2
    simp only [ContinuousMap.coe_mk, mem_Icc] at *
    constructor <;> nlinarith
  lt_one := by
    have := f.lt_one
    have := g.lt_one
    have := s.2
    simp only [ContinuousMap.coe_mk, mem_Icc] at *
    rcases eq_or_lt_of_le this.1 with h | h
    · rw [← h]
      linarith
    · nlinarith
  neg_one_lt := by
    have := f.neg_one_lt
    have := g.neg_one_lt
    have := s.2
    simp only [ContinuousMap.coe_mk, mem_Icc] at *
    rcases eq_or_lt_of_le this.1 with h | h
    · rw [← h]
      linarith
    · nlinarith

/-- The denominator of the translation does not vanish on the disc. -/
theorem den_ne_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 + Complex.I * ((s * f.toFun (discHeight z) : ℝ) : ℂ) * z ≠ 0 := by
  set c := s * f.toFun (discHeight z) with hc
  intro h
  have hm := f.mem (discHeight z)
  by_cases hc1 : |c| < 1
  · exact one_add_I_mul_ne_zero hc1 hz h
  have habs : |c| ≤ 1 := by
    rw [hc, abs_mul, abs_of_nonneg hs.1]
    exact mul_le_one₀ hs.2 (abs_nonneg _) (abs_le.2 ⟨hm.1, hm.2⟩)
  have hc' : c = 1 ∨ c = -1 := abs_eq zero_le_one |>.1 (le_antisymm habs (not_lt.1 hc1))
  have hlt := f.lt_one
  have hgt := f.neg_one_lt
  rcases hc' with hc' | hc'
  · have hzI : z = Complex.I := by
      rw [hc', ofReal_one, mul_one] at h
      linear_combination (-Complex.I) * h + z * I_mul_I
    rw [hc, hzI, discHeight_I] at hc'
    have := hs.1
    have := hs.2
    nlinarith [(f.mem 1).1]
  · have hzI : z = -Complex.I := by
      rw [hc', ofReal_neg, ofReal_one] at h
      linear_combination Complex.I * h + z * I_mul_I
    rw [hc, hzI, discHeight_neg_I] at hc'
    have := hs.1
    have := hs.2
    nlinarith [(f.mem (-1)).2]

end ShiftProfile

/-- The translation of varying length, scaled by `s`. -/
def discShiftFun (f : ShiftProfile) (s : ℝ) (z : ℂ) : ℂ :=
  diskTranslationFun (s * f.toFun (discHeight z)) z

/-- The disc goes into the disc. -/
theorem norm_discShiftFun_le (f : ShiftProfile) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {z : ℂ}
    (hz : ‖z‖ ≤ 1) : ‖discShiftFun f s z‖ ≤ 1 := by
  rw [discShiftFun, diskTranslationFun, norm_div,
    div_le_one (norm_pos_iff.2 (f.den_ne_zero hs hz))]
  have hm := f.mem (discHeight z)
  have hc2 : (s * f.toFun (discHeight z)) ^ 2 ≤ 1 := by
    have := hs.1
    have := hs.2
    rw [sq_le_one_iff_abs_le_one, abs_mul, abs_of_nonneg hs.1]
    exact mul_le_one₀ hs.2 (abs_nonneg _) (abs_le.2 ⟨hm.1, hm.2⟩)
  have hz2 : normSq z ≤ 1 := by
    rw [normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) hz
  have h := normSq_one_add_sub_normSq_sub (s * f.toFun (discHeight z)) z
  have h' : 0 ≤ (1 - (s * f.toFun (discHeight z)) ^ 2) * (1 - normSq z) :=
    mul_nonneg (by linarith) (by linarith)
  rw [norm_def, norm_def]
  exact Real.sqrt_le_sqrt (by linarith)

/-- The circle goes into the circle. -/
theorem norm_discShiftFun_eq (f : ShiftProfile) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {z : ℂ}
    (hz : ‖z‖ = 1) : ‖discShiftFun f s z‖ = 1 := by
  rw [discShiftFun, diskTranslationFun, norm_div,
    div_eq_one_iff_eq (norm_ne_zero_iff.2 (f.den_ne_zero hs hz.le))]
  have h := normSq_one_add_sub_normSq_sub (s * f.toFun (discHeight z)) z
  rw [normSq_eq_norm_sq z, hz] at h
  rw [norm_def, norm_def, show normSq (z - Complex.I * ↑(s * f.toFun (discHeight z))) =
    normSq (1 + Complex.I * ↑(s * f.toFun (discHeight z)) * z) by linarith]

/-- The map of the disc, for all scales at once, is continuous. -/
theorem continuous_discShiftFun (f : ShiftProfile) :
    Continuous fun a : I × closedBall (0 : ℂ) 1 => discShiftFun f a.1 a.2 := by
  unfold discShiftFun diskTranslationFun
  have h : Continuous fun a : I × closedBall (0 : ℂ) 1 => discHeight a.2 :=
    continuous_discHeight.comp (continuous_subtype_val.comp continuous_snd)
  have hs : Continuous fun a : I × closedBall (0 : ℂ) 1 =>
      ((((a.1 : ℝ) * f.toFun (discHeight a.2)) : ℝ) : ℂ) :=
    continuous_ofReal.comp ((continuous_subtype_val.comp continuous_fst).mul
      (f.toFun.continuous.comp h))
  exact Continuous.div ((continuous_subtype_val.comp continuous_snd).sub (continuous_const.mul hs))
    (continuous_const.add ((continuous_const.mul hs).mul
      (continuous_subtype_val.comp continuous_snd)))
    fun a => f.den_ne_zero a.1.2 (mem_closedBall_zero_iff.1 a.2.2)

/-- The translation of varying length of the disc, in a coordinate turned by `r` and followed by
a turn by `r'`. -/
def discShift (f : ShiftProfile) (r r' : Circle) :
    C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) where
  toFun z := ⟨(r' : ℂ) * discShiftFun f 1 (r * z), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    refine norm_discShiftFun_le f (right_mem_Icc.2 zero_le_one) ?_
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.1 z.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_const.mul ?_) _
    have hr : Continuous fun z : closedBall (0 : ℂ) 1 =>
        (⟨(r : ℂ) * z, by
          rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
          exact mem_closedBall_zero_iff.1 z.2⟩ : closedBall (0 : ℂ) 1) :=
      Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
    exact (continuous_discShiftFun f).comp ((continuous_const (y := (1 : I))).prodMk hr)

/-- The value of the map. -/
theorem coe_discShift (f : ShiftProfile) (r r' : Circle) (z : closedBall (0 : ℂ) 1) :
    (discShift f r r' z : ℂ) = r' * discShiftFun f 1 (r * z) :=
  rfl

/-- A translation of varying length is joined to the identity. -/
theorem isCircleDeformation_discShift (f : ShiftProfile) (r r' : Circle) :
    IsCircleDeformation (discShift f r r') := by
  obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = r := ⟨arg r, Circle.exp_arg r⟩
  obtain ⟨b, rfl⟩ : ∃ b, Circle.exp b = r' := ⟨arg r', Circle.exp_arg r'⟩
  have hn : ∀ (s : I) (z : closedBall (0 : ℂ) 1),
      ‖(Circle.exp ((s : ℝ) * a) : ℂ) * z‖ ≤ 1 := fun s z => by
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.1 z.2
  refine ⟨⟨fun p => ⟨(Circle.exp ((p.1 : ℝ) * b) : ℂ) *
      discShiftFun f p.1 ((Circle.exp ((p.1 : ℝ) * a) : ℂ) * p.2), ?_⟩, ?_⟩,
    fun z => ?_, fun z => ?_, fun s z hz => ?_⟩
  · rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact norm_discShiftFun_le f p.1.2 (hn p.1 p.2)
  · refine Continuous.subtype_mk (Continuous.mul (by fun_prop) ?_) _
    have hr : Continuous fun p : I × closedBall (0 : ℂ) 1 =>
        (⟨(Circle.exp ((p.1 : ℝ) * a) : ℂ) * p.2, mem_closedBall_zero_iff.2 (hn p.1 p.2)⟩ :
          closedBall (0 : ℂ) 1) := Continuous.subtype_mk (by fun_prop) _
    exact (continuous_discShiftFun f).comp (continuous_fst.prodMk hr)
  · apply Subtype.ext
    simp [discShiftFun, diskTranslationFun_zero]
  · apply Subtype.ext
    simp [coe_discShift]
  · change ‖(Circle.exp ((s : ℝ) * b) : ℂ) * _‖ = 1
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact norm_discShiftFun_eq f s.2 (by rw [norm_mul, Circle.norm_coe, one_mul, hz])

/-- Where the length is `-1` the value is `i`. -/
theorem discShiftFun_eq_I (f : ShiftProfile) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (h : f.toFun (discHeight z) = -1) : discShiftFun f 1 z = Complex.I := by
  have hd := f.den_ne_zero (right_mem_Icc.2 (zero_le_one (α := ℝ))) hz
  rw [one_mul, h] at hd
  rw [discShiftFun, diskTranslationFun, one_mul, h, div_eq_iff hd]
  push_cast
  linear_combination z * I_mul_I

/-- Where the length is `1` the value is `-i`. -/
theorem discShiftFun_eq_neg_I (f : ShiftProfile) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (h : f.toFun (discHeight z) = 1) : discShiftFun f 1 z = -Complex.I := by
  have hd := f.den_ne_zero (right_mem_Icc.2 (zero_le_one (α := ℝ))) hz
  rw [one_mul, h] at hd
  rw [discShiftFun, diskTranslationFun, one_mul, h, div_eq_iff hd]
  push_cast
  linear_combination z * I_mul_I

/-- Where the length is zero the point stays. -/
theorem discShiftFun_eq_self (f : ShiftProfile) {z : ℂ} (h : f.toFun (discHeight z) = 0) :
    discShiftFun f 1 z = z := by
  rw [discShiftFun, h, mul_zero, diskTranslationFun_zero]

/-- The point `i` stays. -/
theorem discShiftFun_I (f : ShiftProfile) : discShiftFun f 1 Complex.I = Complex.I := by
  by_cases h : f.toFun (discHeight Complex.I) = -1
  · exact discShiftFun_eq_I f (by simp) h
  · have hm := f.mem (discHeight Complex.I)
    rw [discShiftFun, one_mul]
    refine diskTranslationFun_I (abs_lt.2 ⟨lt_of_le_of_ne hm.1 (Ne.symm h), ?_⟩)
    rw [discHeight_I]
    exact f.lt_one

/-- The point `-i` stays. -/
theorem discShiftFun_neg_I (f : ShiftProfile) :
    discShiftFun f 1 (-Complex.I) = -Complex.I := by
  by_cases h : f.toFun (discHeight (-Complex.I)) = 1
  · exact discShiftFun_eq_neg_I f (by simp) h
  · have hm := f.mem (discHeight (-Complex.I))
    rw [discShiftFun, one_mul]
    refine diskTranslationFun_neg_I (abs_lt.2 ⟨?_, lt_of_le_of_ne hm.2 h⟩)
    rw [discHeight_neg_I]
    exact f.neg_one_lt

/-- The real part keeps its sign, or becomes zero. -/
theorem re_discShiftFun (f : ShiftProfile) (z : ℂ) :
    ∃ k : ℝ, 0 ≤ k ∧ (discShiftFun f 1 z).re = k * z.re := by
  refine ⟨_, div_nonneg ?_ (normSq_nonneg _), re_diskTranslationFun _ z⟩
  have hm := f.mem (discHeight z)
  rw [one_mul]
  nlinarith [hm.1, hm.2]

/-- On the circle the imaginary part of the image is a Möbius function of that of the point. -/
theorem im_discShiftFun (f : ShiftProfile) {z : ℂ} (hz : ‖z‖ = 1) :
    0 < 1 + f.toFun z.im ^ 2 - 2 * f.toFun z.im * z.im ∧
      (discShiftFun f 1 z).im = ((1 + f.toFun z.im ^ 2) * z.im - 2 * f.toFun z.im) /
        (1 + f.toFun z.im ^ 2 - 2 * f.toFun z.im * z.im) := by
  have hd := f.den_ne_zero (right_mem_Icc.2 (zero_le_one (α := ℝ))) hz.le
  rw [one_mul, discHeight_of_norm_eq_one hz] at hd
  have h1 : z.re * z.re + z.im * z.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hz, one_pow]
  have hden : normSq (1 + Complex.I * (f.toFun z.im : ℂ) * z) =
      1 + f.toFun z.im ^ 2 - 2 * f.toFun z.im * z.im := by
    simp only [normSq_apply, add_re, one_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im,
      mul_zero, sub_zero, mul_im, one_mul, zero_add, add_im, one_im]
    linear_combination (f.toFun z.im) ^ 2 * h1
  refine ⟨hden ▸ normSq_pos.2 hd, ?_⟩
  rw [discShiftFun, one_mul, discHeight_of_norm_eq_one hz, diskTranslationFun, div_im, ← sub_div,
    hden]
  congr 1
  simp only [add_re, one_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero,
    sub_zero, mul_im, one_mul, zero_add, add_im, one_im, sub_re, sub_im]
  linear_combination (-(f.toFun z.im)) * h1

/-- A non-negative length keeps the lower half of the circle. -/
theorem im_discShiftFun_nonpos (f : ShiftProfile) {z : ℂ} (hz : ‖z‖ = 1) (hy : z.im ≤ 0)
    (hc : 0 ≤ f.toFun z.im) : (discShiftFun f 1 z).im ≤ 0 := by
  obtain ⟨hpos, he⟩ := im_discShiftFun f hz
  rw [he]
  refine div_nonpos_of_nonpos_of_nonneg ?_ hpos.le
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 1 + f.toFun z.im ^ 2) hy]

/-- A non-positive length keeps the upper half of the circle. -/
theorem im_discShiftFun_nonneg (f : ShiftProfile) {z : ℂ} (hz : ‖z‖ = 1) (hy : 0 ≤ z.im)
    (hc : f.toFun z.im ≤ 0) : 0 ≤ (discShiftFun f 1 z).im := by
  obtain ⟨hpos, he⟩ := im_discShiftFun f hz
  rw [he]
  refine div_nonneg ?_ hpos.le
  nlinarith [mul_nonneg (by positivity : 0 ≤ 1 + f.toFun z.im ^ 2) hy]

/-! ### The pinch at a height -/

/-- A turned point of the circle has modulus one. -/
theorem norm_circle_mul (r : Circle) {z : ℂ} (hz : ‖z‖ = 1) : ‖(r : ℂ) * z‖ = 1 := by
  rw [norm_mul, Circle.norm_coe, hz, one_mul]

/-- The end `i`, turned, as a point of the disc. -/
def turnedI (r : Circle) : closedBall (0 : ℂ) 1 :=
  ⟨(r : ℂ) * Complex.I, mem_closedBall_zero_iff.2 (norm_circle_mul r Complex.norm_I).le⟩

/-- The end `-i`, turned, as a point of the disc. -/
def turnedNegI (r : Circle) : closedBall (0 : ℂ) 1 :=
  ⟨(r : ℂ) * -Complex.I, mem_closedBall_zero_iff.2
    (norm_circle_mul r (by rw [norm_neg, Complex.norm_I])).le⟩

/-- The pinch of the disc, in a coordinate turned by `r`, at the height `α`, by a length `f` that
is `-1` from that height on and a length `g` that is `1` up to it, each part turned back by `r₁`,
`r₂`. -/
def shiftPinch (r r₁ r₂ : Circle) (α : ℝ) (f g : ShiftProfile)
    (hf : ∀ t ∈ Icc α 1, f.toFun t = -1) (hg : ∀ t ∈ Icc (-1) α, g.toFun t = 1) : Pinch where
  lower := {z | discHeight ((r : ℂ) * z) ≤ α}
  upper := {z | α ≤ discHeight ((r : ℂ) * z)}
  isClosed_lower := isClosed_le
    (continuous_discHeight.comp (continuous_const.mul continuous_subtype_val)) continuous_const
  isClosed_upper := isClosed_le continuous_const
    (continuous_discHeight.comp (continuous_const.mul continuous_subtype_val))
  cover := eq_univ_of_forall fun z => le_total (discHeight ((r : ℂ) * z)) α
  fst := discShift f r r₁
  snd := discShift g r r₂
  node₁ := turnedI r₁
  node₂ := turnedNegI r₂
  fst_eq z hz := Subtype.ext (by
    change (discShift f r r₁ z : ℂ) = (r₁ : ℂ) * Complex.I
    rw [coe_discShift, discShiftFun_eq_I f (by
      rw [norm_mul, Circle.norm_coe, one_mul]
      exact mem_closedBall_zero_iff.1 z.2) (hf _ ⟨hz, (discHeight_mem _).2⟩)])
  snd_eq z hz := Subtype.ext (by
    change (discShift g r r₂ z : ℂ) = (r₂ : ℂ) * -Complex.I
    rw [coe_discShift, discShiftFun_eq_neg_I g (by
      rw [norm_mul, Circle.norm_coe, one_mul]
      exact mem_closedBall_zero_iff.1 z.2) (hg _ ⟨(discHeight_mem _).1, hz⟩)])
  fst_deformation := isCircleDeformation_discShift f r r₁
  snd_deformation := isCircleDeformation_discShift g r r₂
  norm_node₁ := norm_circle_mul r₁ Complex.norm_I
  norm_node₂ := norm_circle_mul r₂ (by rw [norm_neg, Complex.norm_I])

/-- The interpolated lengths give maps continuous in both variables. -/
theorem continuous_discShift_mix (f f' : ShiftProfile) (r r' : Circle) :
    Continuous fun a : I × closedBall (0 : ℂ) 1 => discShift (f.mix f' a.1) r r' a.2 := by
  refine Continuous.subtype_mk (continuous_const.mul ?_) _
  unfold discShiftFun diskTranslationFun
  have hz : Continuous fun a : I × closedBall (0 : ℂ) 1 => (r : ℂ) * a.2 :=
    continuous_const.mul (continuous_subtype_val.comp continuous_snd)
  have hh := continuous_discHeight.comp hz
  have hs : Continuous fun a : I × closedBall (0 : ℂ) 1 =>
      (((1 * (f.mix f' a.1).toFun (discHeight ((r : ℂ) * a.2))) : ℝ) : ℂ) := by
    refine continuous_ofReal.comp (continuous_const.mul ?_)
    change Continuous fun a : I × closedBall (0 : ℂ) 1 =>
      (1 - (a.1 : ℝ)) * f.toFun (discHeight ((r : ℂ) * a.2)) +
        (a.1 : ℝ) * f'.toFun (discHeight ((r : ℂ) * a.2))
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (f.toFun.continuous.comp hh)).add
        ((continuous_subtype_val.comp continuous_fst).mul (f'.toFun.continuous.comp hh))
  exact Continuous.div (hz.sub (continuous_const.mul hs))
    (continuous_const.add ((continuous_const.mul hs).mul hz))
    fun a => (f.mix f' a.1).den_ne_zero (right_mem_Icc.2 zero_le_one) (by
      rw [norm_mul, Circle.norm_coe, one_mul]
      exact mem_closedBall_zero_iff.1 a.2.2)

variable {X : Type*} [TopologicalSpace X] {u₁ u₂ : C(closedBall (0 : ℂ) 1, X)}
  {B B₁ B₂ : closedBall (0 : ℂ) 1 → Set X}

/-- Pinches whose data are joined linearly splice to maps of one class. -/
theorem homotopicWith_shiftPinch (r r₁ r₂ : Circle) (α α' : ℝ) (f g f' g' : ShiftProfile)
    (hf : ∀ t ∈ Icc (min α α') 1, f.toFun t = -1)
    (hg : ∀ t ∈ Icc (-1) (max α α'), g.toFun t = 1)
    (hf' : ∀ t ∈ Icc (min α α') 1, f'.toFun t = -1)
    (hg' : ∀ t ∈ Icc (-1) (max α α'), g'.toFun t = 1)
    (h₁ : BoundaryIn B₁ u₁) (h₂ : BoundaryIn B₂ u₂)
    (hlow : ∀ (s : I) (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 →
      discHeight ((r : ℂ) * z) ≤ (1 - (s : ℝ)) * α + s * α' →
        B₁ (discShift (f.mix f' s) r r₁ z) ⊆ B z)
    (hup : ∀ (s : I) (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 →
      (1 - (s : ℝ)) * α + s * α' ≤ discHeight ((r : ℂ) * z) →
        B₂ (discShift (g.mix g' s) r r₂ z) ⊆ B z)
    (h : u₁ (turnedI r₁) = u₂ (turnedNegI r₂)) :
    ContinuousMap.HomotopicWith
      ((shiftPinch r r₁ r₂ α f g (fun t ht => hf t ⟨(min_le_left _ _).trans ht.1, ht.2⟩)
        fun t ht => hg t ⟨ht.1, ht.2.trans (le_max_left _ _)⟩).splice u₁ u₂ h)
      ((shiftPinch r r₁ r₂ α' f' g' (fun t ht => hf' t ⟨(min_le_right _ _).trans ht.1, ht.2⟩)
        fun t ht => hg' t ⟨ht.1, ht.2.trans (le_max_right _ _)⟩).splice u₁ u₂ h)
      (BoundaryIn B) := by
  have hmix : ∀ (s : I), (1 - (s : ℝ)) * α + s * α' ∈ Icc (min α α') (max α α') := fun s => by
    have hs := s.2
    constructor <;> nlinarith [min_le_left α α', min_le_right α α', le_max_left α α',
      le_max_right α α', hs.1, hs.2]
  set Q : I → Pinch := fun s => shiftPinch r r₁ r₂ ((1 - (s : ℝ)) * α + s * α')
    (f.mix f' s) (g.mix g' s)
    (fun t ht => by
      have ht' : t ∈ Icc (min α α') 1 := ⟨(hmix s).1.trans ht.1, ht.2⟩
      simp only [ShiftProfile.mix, ContinuousMap.coe_mk, hf t ht', hf' t ht']
      ring)
    (fun t ht => by
      have ht' : t ∈ Icc (-1) (max α α') := ⟨ht.1, ht.2.trans (hmix s).2⟩
      simp only [ShiftProfile.mix, ContinuousMap.coe_mk, hg t ht', hg' t ht']
      ring) with hQ
  have hh : Continuous fun a : I × closedBall (0 : ℂ) 1 => discHeight ((r : ℂ) * a.2) :=
    continuous_discHeight.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
  have hα : Continuous fun a : I × closedBall (0 : ℂ) 1 => (1 - (a.1 : ℝ)) * α + a.1 * α' := by
    fun_prop
  have key := Pinch.homotopicWith_splice_family (u₁ := u₁) (u₂ := u₂) (B := B) Q
    (continuous_discShift_mix f f' r r₁) (continuous_discShift_mix g g' r r₂)
    (isClosed_le hh hα) (isClosed_le hα hh) (fun _ => rfl) (fun _ => rfl) h₁ h₂ hlow hup h h
  convert key using 1
  · ext z
    have h0 : ∀ k k' : ShiftProfile, ∀ r' : Circle, discShift (k.mix k' 0) r r' z =
        discShift k r r' z := fun k k' r' => Subtype.ext (by
      simp [coe_discShift, discShiftFun, ShiftProfile.mix])
    simp [hQ, Pinch.splice, shiftPinch, h0]
    congr 1
  · ext z
    have h1 : ∀ k k' : ShiftProfile, ∀ r' : Circle, discShift (k.mix k' 1) r r' z =
        discShift k' r r' z := fun k k' r' => Subtype.ext (by
      simp [coe_discShift, discShiftFun, ShiftProfile.mix])
    simp [hQ, Pinch.splice, shiftPinch, h1]
    congr 1

end FloerAnalysis
