import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith

/-!
# The planar function of the exchange of two cancellations

The function `-a ^ 3 + s * a ^ 2 + a * b` of the plane has the origin as its only critical point, a
saddle, for every `s`.  It is read in sheared coordinates, `a - 3 * s * b / 16` for `a`, so that for
`s = 1` one strip `|a| ≤ 1 / 1024` lies between the roots in `a` on both lines `b = ± 1 / 16`.
For `|s| ≤ 1` the result is far from zero for `|a| ∈ [7 / 2, 9 / 2]` and so are its critical values
in `a` for `|b| ∈ [1, 2]`: one path of configurations.  For `s = ±1` the strips
`|b| ∈ [1 / 32, 1 / 16]` and the two cuts, that at the origin and `± a ∈ [13 / 32, 7 / 16]`, cut off
a box around the saddle, where for `s = 1` it deforms to `a ^ 2 - b ^ 2` through saddles.

Adding a sum of squares with signs in further variables makes these the members which compare, in
three directions, the handle of one step with the old handle of the next.

## Main definitions

* `CobordismGeneral.Sites.ExchangePlane.time s a b`: the function.
* `CobordismGeneral.Sites.ExchangePlane.sheared s a b`: the function in sheared coordinates.
* `CobordismGeneral.Sites.ExchangePlane.bent τ a b`: its deformation inside the box at `s = 1`.

## Main results

* `eq_zero_of_critical`, `bent_eq_zero_of_critical`: the only critical point is the origin.
* `one_le_sheared_of_le`, `sheared_centre_lt`, `lt_sheared_right`, `sheared_moving`: the signs on
  strips across the first direction.
* `slope_neg_of_le`, `lt_abs_time_outer`, `lt_abs_time_inner`, `lt_abs_time_upper`,
  `bent_inner_lt`: the critical values in the first variable on strips across the second direction.
* `shearedHessianForm_pos`, `bentHessianForm_pos`: lines on which the Hessian is positive,
  constant along each path, so that one covector labels the negative direction.
-/

open Set

namespace CobordismGeneral.Sites.ExchangePlane

/-- The planar function. -/
def time (s a b : ℝ) : ℝ := -a ^ 3 + s * a ^ 2 + a * b

/-- Its derivative in the first variable; the one in the second variable is the first variable. -/
def slope (s a b : ℝ) : ℝ := -3 * a ^ 2 + 2 * s * a + b

/-- The function in sheared coordinates. -/
noncomputable def sheared (s a b : ℝ) : ℝ := time s (a - 3 / 16 * s * b) b

/-- Its Hessian at the origin as a quadratic form. -/
def hessianForm (s x y : ℝ) : ℝ := 2 * s * x ^ 2 + 2 * x * y

/-- The deformation to `a ^ 2 - b ^ 2` inside the box around the saddle at `s = 1`. -/
def bent (τ a b : ℝ) : ℝ := -(1 - τ) * a ^ 3 + a ^ 2 + (1 - τ) * a * b - τ * b ^ 2

/-- The derivative of the deformation in the first variable. -/
def bentSlope (τ a b : ℝ) : ℝ := -3 * (1 - τ) * a ^ 2 + 2 * a + (1 - τ) * b

/-- The derivative of the deformation in the second variable. -/
def bentSlopeRight (τ a b : ℝ) : ℝ := (1 - τ) * a - 2 * τ * b

/-- The Hessian of the deformation at the origin as a quadratic form. -/
def bentHessianForm (τ x y : ℝ) : ℝ := 2 * x ^ 2 + 2 * (1 - τ) * x * y - 2 * τ * y ^ 2

variable {s τ a b : ℝ}

/-- The derivative of the planar function in the first variable. -/
theorem hasDerivAt_time_left (s a b : ℝ) : HasDerivAt (fun x ↦ time s x b) (slope s a b) a := by
  have h := (((hasDerivAt_pow 3 a).neg).add ((hasDerivAt_pow 2 a).const_mul s)).add
    ((hasDerivAt_id a).mul_const b)
  exact h.congr_deriv (by unfold slope; push_cast; ring)

/-- The derivative of the deformation in the first variable. -/
theorem hasDerivAt_bent_left (τ a b : ℝ) :
    HasDerivAt (fun x ↦ bent τ x b) (bentSlope τ a b) a := by
  have h := ((((hasDerivAt_pow 3 a).const_mul (-(1 - τ))).add (hasDerivAt_pow 2 a)).add
    (((hasDerivAt_id a).const_mul (1 - τ)).mul_const b)).sub_const (τ * b ^ 2)
  exact h.congr_deriv (by unfold bentSlope; push_cast; ring)

/-- Changing the signs of the parameter and the first variable changes the sign. -/
theorem time_neg_neg (s a b : ℝ) : time (-s) (-a) b = -time s a b := by
  unfold time
  ring

/-- The derivative is then the same. -/
theorem slope_neg_neg (s a b : ℝ) : slope (-s) (-a) b = slope s a b := by
  unfold slope
  ring

/-- The deformation starts at the planar function for `s = 1`. -/
theorem bent_zero (a b : ℝ) : bent 0 a b = time 1 a b := by
  unfold bent time
  ring

/-- The deformation ends at the difference of the squares. -/
theorem bent_one (a b : ℝ) : bent 1 a b = a ^ 2 - b ^ 2 := by
  unfold bent
  ring

/-- The only critical point is the origin, for every parameter. -/
theorem eq_zero_of_critical (h : slope s a b = 0) (ha : a = 0) : b = 0 := by
  subst ha
  simpa [slope] using h

/-- Over the rectangle of the configurations the function is bounded. -/
theorem abs_time_le (hs : |s| ≤ 1) (ha : |a| ≤ 5) (hb : |b| ≤ 2) : |time s a b| ≤ 160 := by
  have h₂ : |a| ^ 2 ≤ 5 ^ 2 := pow_le_pow_left₀ (abs_nonneg a) ha 2
  have h₃ : |a| ^ 3 ≤ 5 ^ 3 := pow_le_pow_left₀ (abs_nonneg a) ha 3
  have h := abs_add_three (-a ^ 3) (s * a ^ 2) (a * b)
  rw [abs_neg, abs_pow, abs_mul, abs_pow, abs_mul] at h
  unfold time
  nlinarith [mul_le_mul hs h₂ (by positivity) zero_le_one,
    mul_le_mul ha hb (abs_nonneg b) (by norm_num)]

/-- On the left the function is positive. -/
theorem one_le_time_of_le (hs : |s| ≤ 1) (hb : |b| ≤ 2) (ha : a ≤ -3) : 1 ≤ time s a b := by
  obtain ⟨h₁, -⟩ := abs_le.1 hs
  obtain ⟨-, h₂⟩ := abs_le.1 hb
  unfold time
  nlinarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg a),
    mul_nonneg (neg_nonneg.2 (ha.trans (by norm_num))) (sub_nonneg.2 h₂),
    mul_nonneg (sub_nonneg.2 ha) (sq_nonneg a)]

/-- On the right the function is negative. -/
theorem time_le_neg_one_of_le (hs : |s| ≤ 1) (hb : |b| ≤ 2) (ha : 3 ≤ a) :
    time s a b ≤ -1 := by
  have h := one_le_time_of_le (s := -s) (a := -a) (b := b) (by rwa [abs_neg]) hb (by linarith)
  rw [time_neg_neg] at h
  linarith

/-- On the lowest strip the function falls in the first variable. -/
theorem slope_neg_of_le (hs : |s| ≤ 1) (hb : b ≤ -1) : slope s a b < 0 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hs
  unfold slope
  nlinarith [sq_nonneg (3 * a - s)]

/-- The critical values along a line of constant second variable. -/
theorem time_of_slope_eq_zero (h : slope s a b = 0) : time s a b = a ^ 2 * (2 * a - s) := by
  unfold slope at h
  unfold time
  linear_combination a * h

/-- On the highest strip the critical values are away from zero. -/
theorem lt_abs_time_outer (hs : |s| ≤ 1) (hb : 1 ≤ b) (h : slope s a b = 0) :
    1 / 10000 < |time s a b| := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hs
  rw [time_of_slope_eq_zero h, abs_mul, abs_of_nonneg (sq_nonneg a)]
  unfold slope at h
  have ha : (1 / 3) ^ 2 ≤ a ^ 2 := by rcases le_total 0 a with ha | ha <;> nlinarith
  have hd : 1 / 3 ≤ |2 * a - s| := by
    rcases le_total 0 a with ha | ha
    · exact (show 1 / 3 ≤ 2 * a - s by nlinarith).trans (le_abs_self _)
    · exact (show 1 / 3 ≤ -(2 * a - s) by nlinarith).trans (neg_le_abs _)
  nlinarith [mul_le_mul ha hd (by norm_num) (sq_nonneg a)]

/-- On the two strips of the box at `s = ±1` the critical values are away from zero. -/
theorem lt_abs_time_inner (hs : s = 1 ∨ s = -1) (hb₁ : 1 / 32 ≤ |b|) (hb₂ : |b| ≤ 1 / 16)
    (h : slope s a b = 0) : 1 / 10000 < |time s a b| := by
  suffices key : ∀ a, slope 1 a b = 0 → 1 / 10000 < |time 1 a b| by
    rcases hs with rfl | rfl
    · exact key a h
    · have h' : slope 1 (-a) b = 0 := by rwa [← slope_neg_neg, neg_neg]
      have hk := key (-a) h'
      rwa [← abs_neg, ← time_neg_neg, neg_neg] at hk
  intro a h
  rw [time_of_slope_eq_zero h, abs_mul, abs_of_nonneg (sq_nonneg a)]
  obtain ⟨hb₃, hb₄⟩ := abs_le.1 hb₂
  unfold slope at h
  rcases le_or_gt a (1 / 2) with ha | ha
  · have hsmall : a ≤ 1 / 16 := by nlinarith
    have hsq : (1 / 75) ^ 2 ≤ a ^ 2 := by
      rcases le_abs.1 hb₁ with hb | hb <;> rcases le_total 0 a with h0 | h0 <;> nlinarith
    rw [abs_of_nonpos (show 2 * a - 1 ≤ 0 by linarith)]
    nlinarith [mul_le_mul hsq (show (7 : ℝ) / 8 ≤ -(2 * a - 1) by linarith) (by norm_num)
      (sq_nonneg a)]
  · have ha' : 3 / 5 ≤ a := by nlinarith
    rw [abs_of_nonneg (show 0 ≤ 2 * a - 1 by linarith)]
    nlinarith [mul_le_mul (show (1 : ℝ) / 4 ≤ a ^ 2 by nlinarith)
      (show (1 : ℝ) / 5 ≤ 2 * a - 1 by linarith) (by norm_num) (sq_nonneg a)]

/-- Above the lower strip of the box the strip in the middle separates positively. -/
theorem lt_time_middle (ha : a ∈ Icc (3 / 8 : ℝ) (1 / 2)) (hb : -1 / 16 ≤ b) :
    1 / 10000 < time 1 a b := by
  obtain ⟨h₁, h₂⟩ := ha
  have hsq : (3 / 8) ^ 2 ≤ a ^ 2 := by nlinarith
  unfold time
  nlinarith [mul_nonneg (sub_nonneg.2 hb) (show (0 : ℝ) ≤ a by linarith),
    mul_nonneg (sub_nonneg.2 h₂) (sq_nonneg a)]

/-- Upwards from the strips of the box at `s = ±1` the critical values are away from zero. -/
theorem lt_abs_time_upper (hs : s = 1 ∨ s = -1) (hb : 1 / 32 ≤ b) (h : slope s a b = 0) :
    1 / 10000 < |time s a b| := by
  suffices key : ∀ a, slope 1 a b = 0 → 1 / 10000 < |time 1 a b| by
    rcases hs with rfl | rfl
    · exact key a h
    · have h' : slope 1 (-a) b = 0 := by rwa [← slope_neg_neg, neg_neg]
      have hk := key (-a) h'
      rwa [← abs_neg, ← time_neg_neg, neg_neg] at hk
  intro a h
  rw [time_of_slope_eq_zero h, abs_mul, abs_of_nonneg (sq_nonneg a)]
  unfold slope at h
  rcases le_total a 0 with h0 | h0
  · have ha : a ≤ -(1 / 75) := by nlinarith
    rw [abs_of_nonpos (show 2 * a - 1 ≤ 0 by linarith)]
    nlinarith [mul_le_mul (show (1 / 75 : ℝ) ^ 2 ≤ a ^ 2 by nlinarith)
      (show (1 : ℝ) ≤ -(2 * a - 1) by linarith) zero_le_one (sq_nonneg a)]
  · have ha : 2 / 3 ≤ a := by nlinarith
    rw [abs_of_nonneg (show 0 ≤ 2 * a - 1 by linarith)]
    nlinarith [mul_le_mul (show (1 : ℝ) / 4 ≤ a ^ 2 by nlinarith)
      (show (1 : ℝ) / 5 ≤ 2 * a - 1 by linarith) (by norm_num) (sq_nonneg a)]

/-- In the middle row at `s = 1` no small positive value is critical. -/
theorem time_nonpos_or_lt (hb : |b| ≤ 1 / 16) (h : slope 1 a b = 0) :
    time 1 a b ≤ 0 ∨ 1 / 10000 < time 1 a b := by
  obtain ⟨hb₁, hb₂⟩ := abs_le.1 hb
  rw [time_of_slope_eq_zero h]
  unfold slope at h
  rcases le_or_gt a (1 / 2) with ha | ha
  · exact Or.inl (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) (by linarith))
  · have ha' : 3 / 5 ≤ a := by nlinarith
    have h₂ : (1 : ℝ) / 4 ≤ a ^ 2 := by nlinarith
    refine Or.inr ?_
    nlinarith [mul_le_mul h₂ (show (1 : ℝ) / 5 ≤ 2 * a - 1 by linarith) (by norm_num)
      (sq_nonneg a)]

/-- The symmetry in sheared coordinates. -/
theorem sheared_neg_neg (s a b : ℝ) : sheared (-s) (-a) b = -sheared s a b := by
  rw [sheared, sheared, ← time_neg_neg]
  ring_nf

/-- The shear moves a point by at most three eighths. -/
theorem abs_shift_le (hs : |s| ≤ 1) (hb : |b| ≤ 2) : |3 / 16 * s * b| ≤ 3 / 8 := by
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 16)]
  nlinarith [mul_le_mul hs hb (abs_nonneg b) zero_le_one]

/-- The sheared function is bounded. -/
theorem abs_sheared_le (hs : |s| ≤ 1) (ha : |a| ≤ 9 / 2) (hb : |b| ≤ 2) :
    |sheared s a b| ≤ 160 := by
  refine abs_time_le hs ?_ hb
  linarith [abs_sub a (3 / 16 * s * b), abs_shift_le hs hb]

/-- It is positive at the left end. -/
theorem one_le_sheared_of_le (hs : |s| ≤ 1) (hb : |b| ≤ 2) (ha : a ≤ -(7 / 2)) :
    1 ≤ sheared s a b :=
  one_le_time_of_le hs hb (by linarith [(abs_le.1 (abs_shift_le hs hb)).1])

/-- It is negative at the right end. -/
theorem sheared_le_neg_one_of_le (hs : |s| ≤ 1) (hb : |b| ≤ 2) (ha : 7 / 2 ≤ a) :
    sheared s a b ≤ -1 :=
  time_le_neg_one_of_le hs hb (by linarith [(abs_le.1 (abs_shift_le hs hb)).2])

/-- The cut at the origin is negative outside the middle row. -/
theorem sheared_centre_lt (ha : |a| ≤ 1 / 1024) (hb₁ : 1 / 32 ≤ |b|) (hb₂ : |b| ≤ 2) :
    sheared 1 a b < -1 / 10000 := by
  obtain ⟨ha₁, ha₂⟩ := abs_le.1 ha
  obtain ⟨hb₃, hb₄⟩ := abs_le.1 hb₂
  unfold sheared time
  set x := a - 3 / 16 * 1 * b with hx
  rw [show -x ^ 3 + 1 * x ^ 2 + x * b = x * (x * (1 - x) + b) by ring]
  rcases le_abs.1 hb₁ with hb | hb
  · have hx₁ : x ≤ -(1 / 256) := by linarith
    have hy : 1 / 50 ≤ x * (1 - x) + b := by nlinarith
    nlinarith [mul_le_mul (show (1 : ℝ) / 256 ≤ -x by linarith) hy (by norm_num) (by linarith)]
  · have hx₁ : 1 / 256 ≤ x := by linarith
    have hy : x * (1 - x) + b ≤ -(1 / 50) := by nlinarith
    nlinarith [mul_le_mul hx₁ (show (1 : ℝ) / 50 ≤ -(x * (1 - x) + b) by linarith) (by norm_num)
      (by linarith)]

/-- In the middle row the cut at the origin is below any small positive value. -/
theorem sheared_centre_le (ha : |a| ≤ 1 / 1024) (hb : |b| ≤ 1 / 16) :
    sheared 1 a b ≤ 1 / 25000 := by
  obtain ⟨ha₁, ha₂⟩ := abs_le.1 ha
  obtain ⟨hb₁, hb₂⟩ := abs_le.1 hb
  unfold sheared time
  set x := a - 3 / 16 * 1 * b with hx
  have hx3 : -x ^ 3 ≤ (1 / 64) ^ 3 := by
    have h := pow_le_pow_left₀ (abs_nonneg x) (abs_le.2 ⟨by linarith, by linarith⟩ : |x| ≤ 1 / 64) 3
    rw [← abs_pow] at h
    linarith [neg_le_abs (x ^ 3)]
  have hq : x ^ 2 + x * b ≤ 2 * a ^ 2 := by
    rw [hx]
    nlinarith [sq_nonneg (16 * a - 5 * b)]
  nlinarith [mul_le_mul ha ha (abs_nonneg a) (by norm_num), sq_abs a]

/-- The cut beside the origin is positive from the middle row upwards. -/
theorem lt_sheared_right (ha : a ∈ Icc (13 / 32 : ℝ) (7 / 16)) (hb₁ : -1 / 16 ≤ b)
    (hb₂ : b ≤ 2) : 1 / 10000 < sheared 1 a b := by
  obtain ⟨ha₁, ha₂⟩ := ha
  unfold sheared time
  set x := a - 3 / 16 * 1 * b with hx
  rw [show -x ^ 3 + 1 * x ^ 2 + x * b = x * (x * (1 - x) + b) by ring]
  have hx₁ : 1 / 32 ≤ x := by linarith
  have hy : 1 / 50 ≤ x * (1 - x) + b := by
    rcases le_total 0 b with h0 | h0 <;> nlinarith
  nlinarith [mul_le_mul hx₁ hy (by norm_num) (by linarith)]

/-- Along the upper strip the two cuts move from one end of the path to the other without
zeros. -/
theorem sheared_moving (hs : |s| ≤ 1) (hb : b ∈ Icc (1 : ℝ) 2) :
    (a ∈ Icc ((1 - s) / 2 * (-(7 / 16)) + (1 + s) / 2 * (-(1 / 1024)))
        ((1 - s) / 2 * (-(13 / 32)) + (1 + s) / 2 * (1 / 1024)) →
      sheared s a b < -1 / 10000) ∧
    (a ∈ Icc ((1 - s) / 2 * (-(1 / 1024)) + (1 + s) / 2 * (13 / 32))
        ((1 - s) / 2 * (1 / 1024) + (1 + s) / 2 * (7 / 16)) →
      1 / 10000 < sheared s a b) := by
  obtain ⟨hs₁, hs₂⟩ := abs_le.1 hs
  obtain ⟨hb₁, hb₂⟩ := hb
  have key : ∀ x, |x| ≤ 1 / 2 → 1 / 4 ≤ x * (s - x) + b := fun x hx ↦ by
    obtain ⟨hx₁, hx₂⟩ := abs_le.1 hx
    rcases le_total 0 x with h0 | h0 <;> nlinarith
  unfold sheared time
  set x := a - 3 / 16 * s * b with hx
  rw [show -x ^ 3 + s * x ^ 2 + x * b = x * (x * (s - x) + b) by ring]
  constructor <;> rintro ⟨h₁, h₂⟩
  · have hlo : -(1 / 2) ≤ x := by nlinarith
    have hhi : x ≤ -(1 / 64) := by nlinarith
    nlinarith [mul_le_mul (show (1 : ℝ) / 64 ≤ -x by linarith)
      (key x (abs_le.2 ⟨hlo, by linarith⟩)) (by norm_num) (by linarith)]
  · have hlo : 1 / 64 ≤ x := by nlinarith
    have hhi : x ≤ 1 / 2 := by nlinarith
    nlinarith [mul_le_mul hlo (key x (abs_le.2 ⟨by linarith, hhi⟩)) (by norm_num) (by linarith)]

/-- The vector `(1, 2)` is positive for the sheared Hessian all along the path, and for `s = 1` so
are the vectors between it and `(2, 1)`. -/
theorem shearedHessianForm_pos {x y : ℝ} (hs : |s| ≤ 1) (hx : 1 ≤ x) (hy₁ : 0 < y)
    (hy₂ : y ≤ 2) (h : s = 1 ∨ x = 1 ∧ y = 2) :
    0 < hessianForm s (x - 3 / 16 * s * y) y := by
  obtain ⟨hs₁, hs₂⟩ := abs_le.1 hs
  unfold hessianForm
  rcases h with rfl | ⟨rfl, rfl⟩
  · have hx' : 0 < x - 3 / 16 * 1 * y := by linarith
    positivity
  · have hx' : 0 < 1 - 3 / 16 * s * 2 := by linarith
    have : 0 < s * (1 - 3 / 16 * s * 2) + 2 := by nlinarith
    nlinarith [mul_pos hx' this]

/-- The vector `(2, 1)` is positive for the Hessian of the deformation with its shear. -/
theorem bentHessianForm_pos (hτ : τ ∈ Icc (0 : ℝ) 1) :
    0 < bentHessianForm τ (2 - 3 / 16 * (1 - τ)) 1 := by
  obtain ⟨h0, h1⟩ := hτ
  unfold bentHessianForm
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]

/-- In the box the deformation has the origin as its only critical point. -/
theorem bent_eq_zero_of_critical (hτ : τ ∈ Icc (0 : ℝ) 1) (ha : a ≤ 1 / 2)
    (h₁ : bentSlope τ a b = 0) (h₂ : bentSlopeRight τ a b = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨h0, h1⟩ := hτ
  unfold bentSlope at h₁
  unfold bentSlopeRight at h₂
  have key : a * (2 * τ * (2 - 3 * (1 - τ) * a) + (1 - τ) ^ 2) = 0 := by
    linear_combination 2 * τ * h₁ + (1 - τ) * h₂
  have hpos : 0 < 2 * τ * (2 - 3 * (1 - τ) * a) + (1 - τ) ^ 2 := by
    rcases eq_or_lt_of_le h0 with rfl | h0
    · norm_num
    · have : 0 < 2 - 3 * (1 - τ) * a := by nlinarith
      positivity
  obtain rfl : a = 0 := (mul_eq_zero.1 key).resolve_right hpos.ne'
  refine ⟨rfl, ?_⟩
  rcases eq_or_lt_of_le h1 with rfl | h1
  · linarith
  · simpa [(sub_pos.2 h1).ne'] using h₁

/-- The deformation interpolates between the function and the difference of the squares. -/
theorem bent_eq (τ a b : ℝ) : bent τ a b = (1 - τ) * time 1 a b + τ * (a ^ 2 - b ^ 2) := by
  unfold bent time
  ring

/-- Over the box the deformation is bounded. -/
theorem abs_bent_le (hτ : τ ∈ Icc (0 : ℝ) 1) (ha : |a| ≤ 5) (hb : |b| ≤ 1 / 16) :
    |bent τ a b| ≤ 160 := by
  obtain ⟨h0, h1⟩ := hτ
  obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_time_le (s := 1) (by norm_num) ha (hb.trans (by norm_num)))
  obtain ⟨ha₁, ha₂⟩ := abs_le.1 ha
  obtain ⟨hb₁, hb₂⟩ := abs_le.1 hb
  have h₃ : -160 ≤ a ^ 2 - b ^ 2 := by nlinarith
  have h₄ : a ^ 2 - b ^ 2 ≤ 160 := by nlinarith
  rw [bent_eq, abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 h1),
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left h₃ h0,
    mul_le_mul_of_nonneg_left h₄ h0]

/-- The deformation is positive at the left end. -/
theorem bent_end_pos (hτ : τ ∈ Icc (0 : ℝ) 1) (ha : a ≤ -3) (hb : |b| ≤ 1 / 16) :
    1 / 10000 < bent τ a b := by
  obtain ⟨h0, h1⟩ := hτ
  obtain ⟨h₁, h₂⟩ := abs_le.1 hb
  have h := one_le_time_of_le (s := 1) (b := b) (by norm_num) (hb.trans (by norm_num)) ha
  have hsq : 9 - 1 / 256 ≤ a ^ 2 - b ^ 2 := by nlinarith
  rw [bent_eq]
  nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left hsq h0]

/-- The deformation is positive on the strip in the middle. -/
theorem bent_middle_pos (hτ : τ ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (3 / 8 : ℝ) (1 / 2))
    (hb : |b| ≤ 1 / 16) : 1 / 10000 < bent τ a b := by
  obtain ⟨h0, h1⟩ := hτ
  obtain ⟨h₁, h₂⟩ := abs_le.1 hb
  have h := lt_time_middle ha (b := b) (by linarith)
  have hsq : 1 / 10 ≤ a ^ 2 - b ^ 2 := by nlinarith [ha.1]
  rw [bent_eq]
  rcases eq_or_lt_of_le h0 with rfl | h0
  · simpa using h
  · nlinarith [mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 h1),
      mul_le_mul_of_nonneg_left hsq h0.le]

/-- On the upper and lower strips of the box the critical values of the deformation are negative,
away from zero. -/
theorem bent_inner_lt (hτ : τ ∈ Icc (0 : ℝ) 1) (hb₁ : 1 / 32 ≤ |b|) (hb₂ : |b| ≤ 1 / 16)
    (ha : a ≤ 1 / 2) (h : bentSlope τ a b = 0) : bent τ a b < -1 / 10000 := by
  obtain ⟨h0, h1⟩ := hτ
  obtain ⟨hb₃, hb₄⟩ := abs_le.1 hb₂
  have hval : bent τ a b = -(a ^ 2 * (1 - 2 * (1 - τ) * a)) - τ * b ^ 2 := by
    unfold bentSlope at h
    unfold bent
    linear_combination a * h
  have hb2 : (1 / 32) ^ 2 ≤ b ^ 2 := by
    rw [← sq_abs b]
    nlinarith
  unfold bentSlope at h
  have hup : a ≤ 1 / 8 := by
    rcases le_total a 0 with hn | hn
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) hn]
  rw [hval]
  have hfac : 3 / 4 ≤ 1 - 2 * (1 - τ) * a := by
    rcases le_total a 0 with hn | hn <;> nlinarith
  rcases le_or_gt (1 / 8) τ with hτ' | hτ'
  · nlinarith [mul_nonneg (sq_nonneg a) (show (0 : ℝ) ≤ 1 - 2 * (1 - τ) * a by linarith),
      mul_le_mul hτ' hb2 (by norm_num) h0]
  · have hsq : (1 / 80) ^ 2 ≤ a ^ 2 := by
      by_contra hlt
      obtain ⟨ha₁, ha₂⟩ := abs_lt_of_sq_lt_sq' (not_le.1 hlt) (by norm_num)
      have hA : (1 - τ) * a ^ 2 ≤ 1 / 6400 := by nlinarith
      rcases le_abs.1 hb₁ with hb | hb <;> nlinarith
    nlinarith [mul_le_mul hsq hfac (by norm_num) (sq_nonneg a), mul_nonneg h0 (sq_nonneg b)]

end CobordismGeneral.Sites.ExchangePlane
