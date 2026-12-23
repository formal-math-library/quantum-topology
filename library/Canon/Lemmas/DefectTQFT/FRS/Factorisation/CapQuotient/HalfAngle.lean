/-
Halving the angle about a seam.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Halving the angle

Two quadrants glued along one edge make a corner of angle `2π` seen from outside, which is a
half-plane after halving the angle.  With the modulus kept the edge of the half-plane is carried
linearly to the two free edges: `doubleAngle (X, Y) = ((X² - Y²) / r, 2 X Y / r)`, and the absolute
value of the second coordinate is the depth in the quadrant of the sign of `Y`.

## Main definitions

* `DefectTQFT.FRS.HalfAngle.doubleAngle`, `DefectTQFT.FRS.HalfAngle.radius`.
* `DefectTQFT.FRS.HalfAngle.halveAngle b`: back from the quadrant `b`.
-/

open scoped ContDiff

noncomputable section

namespace DefectTQFT.FRS.HalfAngle

/-- The distance from the origin. -/
def radius (p : ℝ × ℝ) : ℝ :=
  √(p.1 ^ 2 + p.2 ^ 2)

/-- The angle doubled and the modulus kept. -/
def doubleAngle (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 ^ 2 - p.2 ^ 2) / radius p, 2 * p.1 * p.2 / radius p)

/-- The sign of a quadrant: `1` for `true` and `-1` for `false`. -/
def quadrantSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- The angle of a point `(ζ, τ)` of the quadrant `b` halved, the modulus kept. -/
def halveAngle (b : Bool) (z : ℝ × ℝ) : ℝ × ℝ :=
  (√(radius z * (radius z + z.1) / 2), quadrantSign b * √(radius z * (radius z - z.1) / 2))

theorem radius_nonneg (p : ℝ × ℝ) : 0 ≤ radius p :=
  Real.sqrt_nonneg _

theorem sq_radius (p : ℝ × ℝ) : radius p ^ 2 = p.1 ^ 2 + p.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem radius_eq_zero_iff {p : ℝ × ℝ} : radius p = 0 ↔ p = 0 := by
  rw [radius, Real.sqrt_eq_zero (by positivity)]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg p.1) (sq_nonneg p.2)).1 h
    exact Prod.ext (by simpa using h1) (by simpa using h2)
  · rintro rfl
    simp

theorem abs_fst_le_radius (p : ℝ × ℝ) : |p.1| ≤ radius p :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg p.2])

theorem abs_snd_le_radius (p : ℝ × ℝ) : |p.2| ≤ radius p :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg p.1])

theorem continuous_radius : Continuous radius := by
  unfold radius
  fun_prop

theorem contDiffAt_radius {p : ℝ × ℝ} (hp : p ≠ 0) : ContDiffAt ℝ ∞ radius p := by
  refine ContDiffAt.sqrt (by fun_prop) fun h => hp (radius_eq_zero_iff.1 ?_)
  rw [radius, h, Real.sqrt_zero]

/-- Doubling the angle keeps the modulus. -/
theorem radius_doubleAngle (p : ℝ × ℝ) : radius (doubleAngle p) = radius p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [doubleAngle, radius]
  · have hr : radius p ≠ 0 := radius_eq_zero_iff.not.2 hp
    conv_lhs => rw [radius]
    rw [← Real.sqrt_sq (radius_nonneg p)]
    congr 1
    simp only [doubleAngle]
    field_simp
    linear_combination (-(radius p) ^ 2 - p.1 ^ 2 - p.2 ^ 2) * sq_radius p

theorem continuous_doubleAngle : Continuous doubleAngle := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  rcases eq_or_ne p 0 with rfl | hp
  · have hb : ∀ q, ‖doubleAngle q‖ ≤ radius q := fun q =>
      radius_doubleAngle q ▸ max_le (abs_fst_le_radius _) (abs_snd_le_radius _)
    have h0 : doubleAngle 0 = 0 := by simp [doubleAngle]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm hb ?_
    simpa [radius] using continuous_radius.tendsto (0 : ℝ × ℝ)
  · have hr : radius p ≠ 0 := radius_eq_zero_iff.not.2 hp
    exact ((by fun_prop : ContinuousAt (fun q : ℝ × ℝ => q.1 ^ 2 - q.2 ^ 2) p).div
      continuous_radius.continuousAt hr).prodMk
      ((by fun_prop : ContinuousAt (fun q : ℝ × ℝ => 2 * q.1 * q.2) p).div
      continuous_radius.continuousAt hr)

theorem contDiffAt_doubleAngle {p : ℝ × ℝ} (hp : p ≠ 0) : ContDiffAt ℝ ∞ doubleAngle p := by
  have hr : radius p ≠ 0 := radius_eq_zero_iff.not.2 hp
  exact ((by fun_prop : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => q.1 ^ 2 - q.2 ^ 2) p).div
    (contDiffAt_radius hp) hr).prodMk
    ((by fun_prop : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => 2 * q.1 * q.2) p).div
    (contDiffAt_radius hp) hr)

theorem radius_halveAngle (b : Bool) (z : ℝ × ℝ) : radius (halveAngle b z) = radius z := by
  have h := abs_le.1 (abs_fst_le_radius z)
  have h1 : 0 ≤ radius z * (radius z + z.1) / 2 := by
    have := mul_nonneg (radius_nonneg z) (by linarith : 0 ≤ radius z + z.1); linarith
  have h2 : 0 ≤ radius z * (radius z - z.1) / 2 := by
    have := mul_nonneg (radius_nonneg z) (by linarith : 0 ≤ radius z - z.1); linarith
  conv_lhs => rw [radius]
  rw [← Real.sqrt_sq (radius_nonneg z)]
  congr 1
  rw [halveAngle, mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
  cases b <;> simp [quadrantSign] <;> ring

theorem halveAngle_fst_nonneg (b : Bool) (z : ℝ × ℝ) : 0 ≤ (halveAngle b z).1 :=
  Real.sqrt_nonneg _

theorem quadrantSign_mul_halveAngle_nonneg (b : Bool) (z : ℝ × ℝ) :
    0 ≤ quadrantSign b * (halveAngle b z).2 := by
  cases b <;> simp [halveAngle, quadrantSign] <;> positivity

/-- Doubling undoes halving: the depth is the second coordinate with the sign of the quadrant. -/
theorem doubleAngle_halveAngle (b : Bool) {z : ℝ × ℝ} (hz : 0 ≤ z.2) :
    doubleAngle (halveAngle b z) = (z.1, quadrantSign b * z.2) := by
  rcases eq_or_ne z 0 with rfl | hne
  · simp [halveAngle, doubleAngle, radius]
  have hr : radius z ≠ 0 := radius_eq_zero_iff.not.2 hne
  have h := abs_le.1 (abs_fst_le_radius z)
  have h1 : 0 ≤ radius z * (radius z + z.1) / 2 := by
    have := mul_nonneg (radius_nonneg z) (by linarith : 0 ≤ radius z + z.1); linarith
  have h2 : 0 ≤ radius z * (radius z - z.1) / 2 := by
    have := mul_nonneg (radius_nonneg z) (by linarith : 0 ≤ radius z - z.1); linarith
  have hprod : √(radius z * (radius z + z.1) / 2) * √(radius z * (radius z - z.1) / 2) =
      radius z * z.2 / 2 := by
    rw [← Real.sqrt_mul h1, Real.sqrt_eq_iff_mul_self_eq (mul_nonneg h1 h2)
      (div_nonneg (mul_nonneg (radius_nonneg z) hz) two_pos.le)]
    linear_combination (radius z ^ 2 / 4) * sq_radius z
  have hs : quadrantSign b ^ 2 = 1 := by cases b <;> simp [quadrantSign]
  rw [doubleAngle, radius_halveAngle, halveAngle]
  refine Prod.ext ?_ ?_
  · rw [mul_pow, hs, one_mul, Real.sq_sqrt h1, Real.sq_sqrt h2]
    field_simp
    ring
  · rw [show 2 * √(radius z * (radius z + z.1) / 2) *
      (quadrantSign b * √(radius z * (radius z - z.1) / 2)) =
      2 * quadrantSign b * (√(radius z * (radius z + z.1) / 2) *
        √(radius z * (radius z - z.1) / 2)) by ring, hprod]
    field_simp

/-- Halving undoes doubling in the quadrant of the sign of the second coordinate. -/
theorem halveAngle_doubleAngle (b : Bool) {p : ℝ × ℝ} (hp : 0 ≤ p.1)
    (hb : 0 ≤ quadrantSign b * p.2) :
    halveAngle b ((doubleAngle p).1, |(doubleAngle p).2|) = p := by
  have he : radius ((doubleAngle p).1, |(doubleAngle p).2|) = radius p := by
    rw [← radius_doubleAngle p]
    simp [radius]
  rcases eq_or_ne p 0 with rfl | hne
  · simp [halveAngle, doubleAngle, radius]
  have hr : radius p ≠ 0 := radius_eq_zero_iff.not.2 hne
  have h1 : radius p * (radius p + (doubleAngle p).1) / 2 = p.1 ^ 2 := by
    simp only [doubleAngle]
    field_simp
    linear_combination sq_radius p
  have h2 : radius p * (radius p - (doubleAngle p).1) / 2 = p.2 ^ 2 := by
    simp only [doubleAngle]
    field_simp
    linear_combination sq_radius p
  rw [halveAngle, he]
  dsimp only
  rw [h1, h2, Real.sqrt_sq hp, Real.sqrt_sq_eq_abs]
  refine Prod.ext rfl ?_
  cases b
  · simp only [quadrantSign, Bool.false_eq_true, if_false] at hb ⊢
    rw [abs_of_nonpos (by linarith)]
    ring
  · simp only [quadrantSign, if_true] at hb ⊢
    rw [abs_of_nonneg (by linarith)]
    ring

theorem continuous_halveAngle (b : Bool) : Continuous (halveAngle b) := by
  have := continuous_radius
  unfold halveAngle
  fun_prop

/-- The disc reading of halving: where `r + ζ` is positive it is smooth in the signed depth. -/
def halveSigned (z : ℝ × ℝ) : ℝ × ℝ :=
  (√(radius z * (radius z + z.1) / 2),
    z.2 * radius z / (2 * √(radius z * (radius z + z.1) / 2)))

/-- The cylinder reading of halving: where `r - ζ` is positive it is smooth in the depth. -/
def halveDeep (b : Bool) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2 * radius z / (2 * √(radius z * (radius z - z.1) / 2)),
    quadrantSign b * √(radius z * (radius z - z.1) / 2))

theorem contDiffAt_halveSigned {z : ℝ × ℝ} (hz : 0 < radius z + z.1) :
    ContDiffAt ℝ ∞ halveSigned z := by
  have hne : z ≠ 0 := by rintro rfl; simp [radius] at hz
  have hr := contDiffAt_radius hne
  have hpos : 0 < radius z * (radius z + z.1) / 2 := by
    have := mul_pos (lt_of_le_of_ne (radius_nonneg z) (Ne.symm (radius_eq_zero_iff.not.2 hne))) hz
    linarith
  have hX : ContDiffAt ℝ ∞ (fun z => √(radius z * (radius z + z.1) / 2)) z :=
    ContDiffAt.sqrt ((hr.mul (hr.add contDiffAt_fst)).div_const _) hpos.ne'
  exact hX.prodMk ((contDiffAt_snd.mul hr).div (contDiffAt_const.mul hX)
    (mul_pos two_pos (Real.sqrt_pos.2 hpos)).ne')

theorem contDiffAt_halveDeep (b : Bool) {z : ℝ × ℝ} (hz : 0 < radius z - z.1) :
    ContDiffAt ℝ ∞ (halveDeep b) z := by
  have hne : z ≠ 0 := by rintro rfl; simp [radius] at hz
  have hr := contDiffAt_radius hne
  have hpos : 0 < radius z * (radius z - z.1) / 2 := by
    have := mul_pos (lt_of_le_of_ne (radius_nonneg z) (Ne.symm (radius_eq_zero_iff.not.2 hne))) hz
    linarith
  have hY : ContDiffAt ℝ ∞ (fun z => √(radius z * (radius z - z.1) / 2)) z :=
    ContDiffAt.sqrt ((hr.mul (hr.sub contDiffAt_fst)).div_const _) hpos.ne'
  exact ((contDiffAt_snd.mul hr).div (contDiffAt_const.mul hY)
    (mul_pos two_pos (Real.sqrt_pos.2 hpos)).ne').prodMk (contDiffAt_const.mul hY)

theorem halveDeep_eq (b : Bool) {z : ℝ × ℝ} (hz : 0 < radius z - z.1) (hτ : 0 ≤ z.2) :
    halveDeep b z = halveAngle b z := by
  have hne : z ≠ 0 := by rintro rfl; simp [radius] at hz
  have hr := lt_of_le_of_ne (radius_nonneg z) (Ne.symm (radius_eq_zero_iff.not.2 hne))
  have h2 : 0 < radius z * (radius z - z.1) / 2 := by have := mul_pos hr hz; linarith
  have h := abs_le.1 (abs_fst_le_radius z)
  have h1 : 0 ≤ radius z * (radius z + z.1) / 2 := by
    have := mul_nonneg hr.le (by linarith : 0 ≤ radius z + z.1); linarith
  refine Prod.ext ?_ rfl
  show z.2 * radius z / (2 * √(radius z * (radius z - z.1) / 2)) =
    √(radius z * (radius z + z.1) / 2)
  rw [div_eq_iff (mul_pos two_pos (Real.sqrt_pos.2 h2)).ne',
    mul_left_comm, ← Real.sqrt_mul h1]
  have : √(radius z * (radius z + z.1) / 2 * (radius z * (radius z - z.1) / 2)) =
      radius z * z.2 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (mul_nonneg h1 h2.le)
      (div_nonneg (mul_nonneg hr.le hτ) two_pos.le)]
    linear_combination (radius z ^ 2 / 4) * sq_radius z
  rw [this]
  ring

/-- Doubling undoes the cylinder reading at negative depths too.  As in `doubleAngle_halveAngle`
the second coordinate of `z` is a depth, and comes back with the sign of the quadrant. -/
theorem doubleAngle_halveDeep (b : Bool) {z : ℝ × ℝ} (hz : 0 < radius z - z.1) :
    doubleAngle (halveDeep b z) = (z.1, quadrantSign b * z.2) := by
  have hne : z ≠ 0 := by rintro rfl; simp [radius] at hz
  have hr := lt_of_le_of_ne (radius_nonneg z) (Ne.symm (radius_eq_zero_iff.not.2 hne))
  have h2 : 0 < radius z * (radius z - z.1) / 2 := by have := mul_pos hr hz; linarith
  have hb : quadrantSign b ^ 2 = 1 := by cases b <;> simp [quadrantSign]
  have hY := Real.sq_sqrt h2.le
  have hX : (halveDeep b z).1 ^ 2 = radius z * (radius z + z.1) / 2 := by
    rw [halveDeep, div_pow, mul_pow, mul_pow, hY, div_eq_iff (by positivity)]
    linear_combination (-radius z ^ 2) * sq_radius z
  have hY' : (halveDeep b z).2 ^ 2 = radius z * (radius z - z.1) / 2 := by
    rw [halveDeep, mul_pow, hb, one_mul, hY]
  have h : radius (halveDeep b z) = radius z := by
    rw [radius, hX, hY', Real.sqrt_eq_iff_mul_self_eq (by linarith [sq_nonneg (radius z)]) hr.le]
    ring
  rw [doubleAngle, h, hX, hY']
  refine Prod.ext ?_ ?_
  · field_simp
    ring
  · have := Real.sqrt_pos.2 h2
    simp only [halveDeep]
    field_simp

theorem halveSigned_eq (b : Bool) {z : ℝ × ℝ} (hz : 0 < radius z + z.1)
    (hb : 0 ≤ quadrantSign b * z.2) :
    halveSigned z = halveAngle b (z.1, |z.2|) := by
  have hne : z ≠ 0 := by rintro rfl; simp [radius] at hz
  have hr := lt_of_le_of_ne (radius_nonneg z) (Ne.symm (radius_eq_zero_iff.not.2 hne))
  have he : radius (z.1, |z.2|) = radius z := by simp [radius]
  have h1 : 0 < radius z * (radius z + z.1) / 2 := by have := mul_pos hr hz; linarith
  have h := abs_le.1 (abs_fst_le_radius z)
  have h2 : 0 ≤ radius z * (radius z - z.1) / 2 := by
    have := mul_nonneg hr.le (by linarith : 0 ≤ radius z - z.1); linarith
  have hs : quadrantSign b * quadrantSign b = 1 := by cases b <;> simp [quadrantSign]
  have hz2 : quadrantSign b * |z.2| = z.2 := by
    cases b
    · simp only [quadrantSign, Bool.false_eq_true, if_false] at hb ⊢
      rw [abs_of_nonpos (by linarith)]
      ring
    · simp only [quadrantSign, if_true] at hb ⊢
      rw [abs_of_nonneg (by linarith)]
      ring
  rw [halveAngle, halveSigned, he]
  refine Prod.ext rfl ?_
  dsimp only
  rw [div_eq_iff (mul_pos two_pos (Real.sqrt_pos.2 h1)).ne',
    show quadrantSign b * √(radius z * (radius z - z.1) / 2) *
      (2 * √(radius z * (radius z + z.1) / 2)) = 2 * quadrantSign b *
      (√(radius z * (radius z + z.1) / 2) * √(radius z * (radius z - z.1) / 2)) by ring,
    ← Real.sqrt_mul h1.le]
  have : √(radius z * (radius z + z.1) / 2 * (radius z * (radius z - z.1) / 2)) =
      radius z * |z.2| / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (mul_nonneg h1.le h2)
      (div_nonneg (mul_nonneg hr.le (abs_nonneg _)) two_pos.le)]
    linear_combination (radius z ^ 2 / 4) * sq_radius z - (radius z ^ 2 / 4) * sq_abs z.2
  rw [this]
  linear_combination (-(radius z)) * hz2

end DefectTQFT.FRS.HalfAngle

end
