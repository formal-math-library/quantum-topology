import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The last time of a saddle passing a cusp

The function `x y + r y ^ 3 + s y ^ 2` of the plane has one critical point, a saddle at the
origin, and its restrictions to the lines of constant `x` have critical points along one fold
curve, with one cusp when `r ≠ 0`. As `s` changes sign the saddle passes the cusp. In a thin strip
of values around zero the fold curve avoids the lines far to the left and to the right, for
`s = 1` also the lines near `x = 1/7`, and there the line `y = -1/2` separates the saddle from
the further sheet.

## Main definitions

* `CobordismLow.Sites.Exchange.time r s x y`, `slopeY r s x y`: the function and its derivative
  along `y`.

## Main results

* `CobordismLow.Sites.Exchange.slopeY_ne_zero_of_one_le`, `slopeY_ne_zero_of_le_neg_one`,
  `slopeY_ne_zero_of_mem_cut`: the lines without fold points in the strip.
* `CobordismLow.Sites.Exchange.separator`: the separating line.
-/

namespace CobordismLow.Sites.Exchange

/-- The last time. -/
def time (r s x y : ℝ) : ℝ := x * y + r * y ^ 3 + s * y ^ 2

/-- Its derivative along `y`. -/
def slopeY (r s x y : ℝ) : ℝ := x + 3 * r * y ^ 2 + 2 * s * y

/-- On the fold curve the value depends only on the height. -/
theorem time_of_slopeY_eq_zero {r s x y : ℝ} (h : slopeY r s x y = 0) :
    time r s x y = -(2 * r * y ^ 3 + s * y ^ 2) := by
  unfold slopeY at h
  unfold time
  linear_combination y * h

/-- The fold curve does not reach the lines on the right. -/
theorem slopeY_ne_zero_of_one_le {s x y : ℝ} (hs : |s| ≤ 1) (hx : 1 ≤ x) :
    slopeY 1 s x y ≠ 0 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hs
  unfold slopeY
  nlinarith [sq_nonneg (3 * y + s)]

/-- On the lines on the left the fold curve is outside the strip. -/
theorem slopeY_ne_zero_of_le_neg_one {s x y : ℝ} (hs : |s| ≤ 1) (hx : x ≤ -1)
    (ht : |time 1 s x y| < 1 / 400) : slopeY 1 s x y ≠ 0 := by
  intro h
  rw [time_of_slopeY_eq_zero h, abs_lt] at ht
  obtain ⟨h₁, h₂⟩ := abs_le.1 hs
  unfold slopeY at h
  rcases lt_trichotomy y 0 with hy | hy | hy
  · have hy₂ : y ≤ -1 / 3 := by nlinarith
    nlinarith [sq_nonneg (y + 1 / 3), mul_nonneg (neg_nonneg.2 hy.le) (sq_nonneg y)]
  · subst hy
    linarith
  · have hy₂ : 1 / 3 ≤ y := by nlinarith
    nlinarith [sq_nonneg (y - 1 / 3), mul_nonneg hy.le (sq_nonneg y)]

/-- The line `y = -1/2` lies outside the strip left of the cut. -/
theorem separator {r x : ℝ} (hr₁ : r ≤ 1) (hx : x ≤ 1 / 6) :
    1 / 400 ≤ time r 1 x (-1 / 2) := by
  unfold time
  nlinarith

/-- Beside the separator, on the lines on the left the fold curve is outside the strip. -/
theorem slopeY_ne_zero_of_le_neg_one_component {r x y : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (hy : -1 / 2 < y) (hx : x ≤ -1) (ht : |time r 1 x y| < 1 / 400) : slopeY r 1 x y ≠ 0 := by
  intro h
  rw [time_of_slopeY_eq_zero h, abs_lt] at ht
  unfold slopeY at h
  have hy0 : 0 < y := by nlinarith [mul_nonneg (sub_nonneg.2 hr₁) (sq_nonneg y)]
  have hy₂ : 1 / 3 ≤ y := by nlinarith [mul_nonneg (sub_nonneg.2 hr₁) (sq_nonneg y)]
  nlinarith [mul_nonneg (mul_nonneg hr₀ hy0.le) (sq_nonneg y)]

/-- Beside the separator, on the lines of the cut the fold curve is outside the strip. -/
theorem slopeY_ne_zero_of_mem_cut_component {r x y : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (hy : -1 / 2 < y) (hx₀ : 1 / 8 ≤ x) (hx₁ : x ≤ 1 / 6)
    (ht : |time r 1 x y| < 1 / 400) : slopeY r 1 x y ≠ 0 := by
  intro h
  rw [time_of_slopeY_eq_zero h, abs_lt] at ht
  unfold slopeY at h
  have hy₀ : y ≤ -1 / 16 := by nlinarith [mul_nonneg hr₀ (sq_nonneg y)]
  have hy₁ : -1 / 8 ≤ y := by
    by_contra hc
    nlinarith [mul_nonneg (sub_nonneg.2 hr₁) (sq_nonneg y)]
  nlinarith [mul_nonneg hr₀ (sq_nonneg y)]

/-- On the lines of the cut the fold curve is outside the strip. -/
theorem slopeY_ne_zero_of_mem_cut {x y : ℝ} (hx₀ : 1 / 8 ≤ x) (hx₁ : x ≤ 1 / 6)
    (ht : |time 1 1 x y| < 1 / 400) : slopeY 1 1 x y ≠ 0 := by
  rcases lt_or_ge (-1 / 2 : ℝ) y with hy | hy
  · exact slopeY_ne_zero_of_mem_cut_component zero_le_one le_rfl hy hx₀ hx₁ ht
  intro h
  rw [time_of_slopeY_eq_zero h, abs_lt] at ht
  unfold slopeY at h
  have hy₁ : -2 / 3 < y := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 hy₁.le)]

/-- The origin is the only critical point. -/
theorem eq_zero_of_slopeY_eq_zero {r s x : ℝ} (h : slopeY r s x 0 = 0) : x = 0 := by
  simpa [slopeY] using h

/-- In the strip over a bounded interval the height is bounded. -/
theorem abs_le_three {s x y : ℝ} (hs : |s| ≤ 1) (hx : |x| ≤ 2)
    (ht : |time 1 s x y| < 1 / 400) : |y| ≤ 3 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hs
  obtain ⟨h₃, h₄⟩ := abs_le.1 hx
  obtain ⟨h₅, h₆⟩ := abs_lt.1 ht
  unfold time at h₅ h₆
  refine abs_le.2 ⟨?_, ?_⟩ <;> by_contra hc
  · have h : 9 < y ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.2 h₂)]
  · have h : 9 < y ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.2 h₁)]

/-- In the strip beside the separator the height is bounded. -/
theorem abs_le_three_component {r x y : ℝ} (hr₀ : 0 ≤ r) (hy : -1 / 2 < y) (hx : |x| ≤ 2)
    (ht : |time r 1 x y| < 1 / 400) : |y| ≤ 3 := by
  obtain ⟨h₃, h₄⟩ := abs_le.1 hx
  obtain ⟨h₅, h₆⟩ := abs_lt.1 ht
  unfold time at h₅ h₆
  refine abs_le.2 ⟨by linarith, ?_⟩
  by_contra hc
  have h9 : 9 < y ^ 2 := by nlinarith
  nlinarith [mul_nonneg (mul_nonneg hr₀ (sq_nonneg y)) (show (0 : ℝ) ≤ y by linarith)]

/-- For a sign `s` the last time is that of the sign one, turned round with the height. -/
theorem time_eq_mul {r s x y : ℝ} (hs : s = 1 ∨ s = -1) :
    time r s x y = s * time r 1 x (s * y) := by
  rcases hs with rfl | rfl <;> simp only [time] <;> ring

/-- For a sign `s` the slope is that of the sign one at the height turned round. -/
theorem slopeY_eq {r s x y : ℝ} (hs : s = 1 ∨ s = -1) :
    slopeY r s x y = slopeY r 1 x (s * y) := by
  rcases hs with rfl | rfl <;> simp only [slopeY] <;> ring

end CobordismLow.Sites.Exchange
