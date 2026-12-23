/-
A vector field of the plane that contracts onto two round holes joined by a segment.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A field contracting onto two holes and a segment

The field `eyeField` of the plane vanishes on the closed discs of radius `1 / 4` about `0` and
`1`, is radial near them, keeps the real axis and points inwards on large circles.  Going
backwards along it, every point of the disc of radius `3` off the two discs and the segment
between them escapes, which the inequalities of this file show.

## Main definitions

* `FloerAnalysis.BP.eyeField`: the field.
-/

open Set Complex
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.BP

/-- One within distance `3 / 10` of `w`, zero from distance `2 / 5` on. -/
def nearHole (w z : ℂ) : ℝ :=
  Real.smoothTransition ((16 / 100 - normSq (z - w)) * (100 / 7))

theorem nearHole_eq_one {w z : ℂ} (h : normSq (z - w) ≤ 9 / 100) : nearHole w z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem nearHole_eq_zero {w z : ℂ} (h : 16 / 100 ≤ normSq (z - w)) : nearHole w z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem normSq_ge_re_sq (z : ℂ) : z.re ^ 2 ≤ normSq z := by
  rw [normSq_apply]; nlinarith [mul_self_nonneg z.im]

theorem nearHole_zero_eq_zero {z : ℂ} (h : 2 / 5 ≤ z.re) : nearHole 0 z = 0 :=
  nearHole_eq_zero (by rw [sub_zero]; nlinarith [normSq_ge_re_sq z])

theorem nearHole_one_eq_zero {z : ℂ} (h : z.re ≤ 3 / 5) : nearHole 1 z = 0 :=
  nearHole_eq_zero (by
    have := normSq_ge_re_sq (z - 1)
    simp only [sub_re, one_re] at this
    nlinarith)

/-- The horizontal component of the direction: linear near the holes, a double well elsewhere. -/
def eyeSlope (z : ℂ) : ℝ :=
  nearHole 0 z * -z.re + nearHole 1 z * (1 - z.re) +
    (1 - nearHole 0 z - nearHole 1 z) * -(z.re * (z.re - 1 / 2) * (z.re - 1))

theorem eyeSlope_of_le_half {z : ℂ} (h : z.re ≤ 1 / 2) :
    eyeSlope z = -z.re * (nearHole 0 z + (1 - nearHole 0 z) * ((z.re - 1 / 2) * (z.re - 1))) := by
  rw [eyeSlope, nearHole_one_eq_zero (by linarith)]
  ring

theorem eyeSlope_of_half_le {z : ℂ} (h : 1 / 2 ≤ z.re) :
    eyeSlope z =
      (1 - z.re) * (nearHole 1 z + (1 - nearHole 1 z) * (z.re * (z.re - 1 / 2))) := by
  rw [eyeSlope, nearHole_zero_eq_zero (by linarith)]
  ring

theorem re_mul_eyeSlope_nonpos {z : ℂ} (h : z.re ≤ 1 / 2) : z.re * eyeSlope z ≤ 0 := by
  have h0 : 0 ≤ nearHole 0 z := Real.smoothTransition.nonneg _
  have h1 : nearHole 0 z ≤ 1 := Real.smoothTransition.le_one _
  rw [eyeSlope_of_le_half h]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (mul_nonneg_of_nonpos_of_nonpos
    (sub_nonpos.2 h) (by linarith : z.re - 1 ≤ 0)), mul_self_nonneg z.re]

theorem re_sub_one_mul_eyeSlope_nonpos {z : ℂ} (h : 1 / 2 ≤ z.re) :
    (z.re - 1) * eyeSlope z ≤ 0 := by
  have h0 : 0 ≤ nearHole 1 z := Real.smoothTransition.nonneg _
  have h1 : nearHole 1 z ≤ 1 := Real.smoothTransition.le_one _
  rw [eyeSlope_of_half_le h]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (mul_nonneg (by linarith : (0 : ℝ) ≤ z.re)
    (sub_nonneg.2 h)), mul_self_nonneg (z.re - 1)]

theorem eyeSlope_of_neg {z : ℂ} (h : z.re < 0) : -z.re / 2 ≤ eyeSlope z := by
  have h1 : nearHole 0 z ≤ 1 := Real.smoothTransition.le_one _
  have h2 : (1 / 2 : ℝ) ≤ (z.re - 1 / 2) * (z.re - 1) := by nlinarith
  rw [eyeSlope_of_le_half (by linarith)]
  have hk : (1 / 2 : ℝ) ≤ nearHole 0 z + (1 - nearHole 0 z) * ((z.re - 1 / 2) * (z.re - 1)) := by
    have h0 : 0 ≤ nearHole 0 z := Real.smoothTransition.nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h1)]
  nlinarith [mul_le_mul_of_nonneg_left hk (show 0 ≤ -z.re by linarith)]

theorem eyeSlope_of_one_lt {z : ℂ} (h : 1 < z.re) : eyeSlope z ≤ (1 - z.re) / 2 := by
  have h1 : nearHole 1 z ≤ 1 := Real.smoothTransition.le_one _
  have h2 : (1 / 2 : ℝ) ≤ z.re * (z.re - 1 / 2) := by nlinarith
  rw [eyeSlope_of_half_le (by linarith)]
  have hk : (1 / 2 : ℝ) ≤ nearHole 1 z + (1 - nearHole 1 z) * (z.re * (z.re - 1 / 2)) := by
    have h0 : 0 ≤ nearHole 1 z := Real.smoothTransition.nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h1)]
  nlinarith [mul_le_mul_of_nonneg_left hk (show 0 ≤ z.re - 1 by linarith)]

/-- The direction of the field. -/
def eyeDirection (z : ℂ) : ℂ :=
  eyeSlope z - z.im * I

@[simp] theorem eyeDirection_re (z : ℂ) : (eyeDirection z).re = eyeSlope z := by
  simp [eyeDirection]

@[simp] theorem eyeDirection_im (z : ℂ) : (eyeDirection z).im = -z.im := by
  simp [eyeDirection]

theorem eyeDirection_near_zero {z : ℂ} (h : normSq z ≤ 9 / 100) : eyeDirection z = -z := by
  have hre : z.re ≤ 1 / 2 := by nlinarith [normSq_ge_re_sq z]
  apply Complex.ext
  · simp [eyeSlope_of_le_half hre, nearHole_eq_one (show normSq (z - 0) ≤ 9 / 100 by simpa)]
  · simp

theorem eyeDirection_near_one {z : ℂ} (h : normSq (z - 1) ≤ 9 / 100) :
    eyeDirection z = -(z - 1) := by
  have hre : 1 / 2 ≤ z.re := by
    have := normSq_ge_re_sq (z - 1)
    simp only [sub_re, one_re] at this
    nlinarith
  apply Complex.ext
  · simp [eyeSlope_of_half_le hre, nearHole_eq_one h]
  · simp

/-- On circles of radius at least `3` the field points inwards. -/
theorem re_mul_eyeSlope_lt {z : ℂ} (h : 9 ≤ normSq z) : z.re * eyeSlope z < z.im ^ 2 := by
  rw [normSq_apply] at h
  rcases le_or_gt z.re (1 / 2) with hx | hx
  · have := re_mul_eyeSlope_nonpos hx
    rcases eq_or_ne z.im 0 with hy | hy
    · rw [hy] at h ⊢
      have hx0 : z.re < 0 := by nlinarith
      nlinarith [eyeSlope_of_neg hx0]
    · nlinarith [mul_self_pos.2 hy]
  · rcases le_or_gt z.re 1 with hx1 | hx1
    · have hy : 8 ≤ z.im ^ 2 := by nlinarith
      have h0 : 0 ≤ nearHole 1 z := Real.smoothTransition.nonneg _
      have h1 : nearHole 1 z ≤ 1 := Real.smoothTransition.le_one _
      have hk : nearHole 1 z + (1 - nearHole 1 z) * (z.re * (z.re - 1 / 2)) ≤ 1 := by
        nlinarith [mul_nonneg (sub_nonneg.2 h1)
          (sub_nonneg.2 (show z.re * (z.re - 1 / 2) ≤ 1 by nlinarith))]
      have hk0 : 0 ≤ nearHole 1 z + (1 - nearHole 1 z) * (z.re * (z.re - 1 / 2)) := by
        nlinarith [mul_nonneg (sub_nonneg.2 h1)
          (mul_nonneg (show (0 : ℝ) ≤ z.re by linarith) (sub_nonneg.2 hx.le))]
      have hs : eyeSlope z ≤ 1 := by
        rw [eyeSlope_of_half_le hx.le]
        nlinarith [mul_le_one₀ (show 1 - z.re ≤ 1 by linarith) hk0 hk]
      nlinarith
    · nlinarith [eyeSlope_of_one_lt hx1, sq_nonneg z.im]

/-- The speed: zero exactly on the two closed holes and outside a large disc. -/
def eyeSpeed (z : ℂ) : ℝ :=
  Real.smoothTransition ((25 - normSq z) / 9) *
    (expNegInvGlue (normSq z - 1 / 16) * expNegInvGlue (normSq (z - 1) - 1 / 16))

theorem eyeSpeed_nonneg (z : ℂ) : 0 ≤ eyeSpeed z :=
  mul_nonneg (Real.smoothTransition.nonneg _)
    (mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))

theorem eyeSpeed_pos {z : ℂ} (h : normSq z ≤ 16) (h0 : 1 / 16 < normSq z)
    (h1 : 1 / 16 < normSq (z - 1)) : 0 < eyeSpeed z := by
  rw [eyeSpeed, Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  exact mul_pos (expNegInvGlue.pos_of_pos (by linarith)) (expNegInvGlue.pos_of_pos (by linarith))

theorem eyeSpeed_eq_zero {z : ℂ} (h : normSq z ≤ 1 / 16 ∨ normSq (z - 1) ≤ 1 / 16) :
    eyeSpeed z = 0 := by
  rcases h with h | h <;>
    rw [eyeSpeed, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 h)] <;> ring

/-- The field. -/
def eyeField (z : ℂ) : ℂ :=
  eyeSpeed z • eyeDirection z

theorem contDiff_normSq : ContDiff ℝ ∞ fun z : ℂ => normSq z := by
  have : (fun z : ℂ => normSq z) = fun z => z.re * z.re + z.im * z.im :=
    funext normSq_apply
  rw [this]
  exact (reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)

theorem contDiff_eyeSpeed : ContDiff ℝ ∞ eyeSpeed :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_normSq).div_const _)).mul
    ((expNegInvGlue.contDiff.comp (contDiff_normSq.sub contDiff_const)).mul
      (expNegInvGlue.contDiff.comp
        ((contDiff_normSq.comp (contDiff_id.sub contDiff_const)).sub contDiff_const)))

theorem contDiff_nearHole (w : ℂ) : ContDiff ℝ ∞ (nearHole w) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_normSq.comp (contDiff_id.sub contDiff_const))).mul
      contDiff_const)

theorem contDiff_eyeField : ContDiff ℝ ∞ eyeField := by
  have hre : ContDiff ℝ ∞ fun z : ℂ => z.re := reCLM.contDiff
  have him : ContDiff ℝ ∞ fun z : ℂ => z.im := imCLM.contDiff
  have hs : ContDiff ℝ ∞ eyeSlope :=
    (((contDiff_nearHole 0).mul hre.neg).add
        ((contDiff_nearHole 1).mul (contDiff_const.sub hre))).add
      (((contDiff_const.sub (contDiff_nearHole 0)).sub (contDiff_nearHole 1)).mul
        (((hre.mul (hre.sub contDiff_const)).mul (hre.sub contDiff_const)).neg))
  exact contDiff_eyeSpeed.smul
    ((ofRealCLM.contDiff.comp hs).sub ((ofRealCLM.contDiff.comp him).mul contDiff_const))

theorem hasCompactSupport_eyeField : HasCompactSupport eyeField := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 5) fun z hz => ?_
  have h : 25 ≤ normSq z := by
    rw [normSq_eq_norm_sq]
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    nlinarith
  simp [eyeField, eyeSpeed, Real.smoothTransition.zero_of_nonpos
    (show (25 - normSq z) / 9 ≤ 0 by linarith)]

theorem eyeField_re (z : ℂ) : (eyeField z).re = eyeSpeed z * eyeSlope z := by
  simp [eyeField]

theorem eyeField_im (z : ℂ) : (eyeField z).im = -(eyeSpeed z * z.im) := by
  simp [eyeField]

end FloerAnalysis.BP

end
