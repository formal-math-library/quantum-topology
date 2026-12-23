import Canon.Lemmas.CobordismLow.Sites.ExchangeTime

/-!
# The sheets of the saddle passing a cusp

In the thin strip of values the points over the lines far to the left, over those of the cut and
over those to the right of the cut fall into separate sheets: heights which cannot occur separate
them.  Over the positive values the sheets stay apart from the left up to the cut, with no fold.

## Main results

* `CobordismLow.Sites.Exchange.abs_time_half`: the separators far to the left.
* `CobordismLow.Sites.Exchange.time_le_of_twentieth`: the separator from the cut on.
* `CobordismLow.Sites.Exchange.slopeY_ne_zero_of_pos`: the positive values have no fold up to
  the cut.
* `CobordismLow.Sites.Exchange.slopeY_ne_zero_of_twentieth_lt`: the last sheet has no fold from
  the cut on.
-/

namespace CobordismLow.Sites.Exchange

/-- Far to the left the heights of one half and minus one half are outside the strip. -/
theorem abs_time_half {s x y : ℝ} (hs : |s| ≤ 1) (hx : x ≤ -1) (hy : y = 1 / 2 ∨ y = -1 / 2) :
    1 / 400 ≤ |time 1 s x y| := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hs
  unfold time
  rcases hy with rfl | rfl
  · exact le_abs.2 (Or.inr (by nlinarith))
  · exact le_abs.2 (Or.inl (by nlinarith))

/-- From the cut on the height of minus one twentieth is outside the strip. -/
theorem time_le_of_twentieth {x : ℝ} (hx : 1 / 8 ≤ x) : time 1 1 x (-1 / 20) ≤ -1 / 400 := by
  unfold time
  linarith

/-- Up to the cut the positive values have no fold. -/
theorem slopeY_ne_zero_of_pos {x y : ℝ} (hx : x ≤ 1 / 6) (h₀ : 0 < time 1 1 x y)
    (ht : time 1 1 x y < 1 / 400) : slopeY 1 1 x y ≠ 0 := by
  intro h
  rw [time_of_slopeY_eq_zero h] at h₀ ht
  unfold slopeY at h
  have hy : y < -1 / 2 := by nlinarith [sq_nonneg y]
  have h₄ : 1 / 4 ≤ y ^ 2 := by nlinarith
  have hy' : -51 / 100 ≤ y := by
    nlinarith [mul_nonneg (sub_nonneg.2 h₄) (neg_nonneg.2 (by linarith : 2 * y + 1 ≤ 0))]
  nlinarith

/-- From the cut on the last sheet has no fold. -/
theorem slopeY_ne_zero_of_twentieth_lt {x y : ℝ} (hx : 1 / 8 ≤ x) (hy : -1 / 20 < y) :
    slopeY 1 1 x y ≠ 0 := by
  unfold slopeY
  intro h
  nlinarith [sq_nonneg y]

/-- Far to the left the positive values avoid the heights up to one half. -/
theorem half_lt_of_pos {x y : ℝ} (hx : x ≤ -1) (h₀ : 0 < time 1 1 x y) (hy : 0 < y) :
    1 / 2 < y := by
  unfold time at h₀
  by_contra hc
  push Not at hc
  nlinarith [mul_pos hy (show 0 < -(x + y + y ^ 2) by nlinarith)]

/-- At the cut the positive values avoid the heights between minus one twentieth and zero. -/
theorem pos_of_twentieth_lt {x y : ℝ} (hx : 1 / 8 ≤ x) (h₀ : 0 < time 1 1 x y)
    (hy : -1 / 20 < y) : 0 < y := by
  unfold time at h₀
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg (neg_nonneg.2 hc) (show 0 ≤ x + y + y ^ 2 by nlinarith)]

/-- Far to the right only the last sheet is in the strip. -/
theorem twentieth_lt_of_one_le {x y : ℝ} (hx : 1 ≤ x) (ht : |time 1 1 x y| < 1 / 400) :
    -1 / 20 < y := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 ht
  unfold time at h₁ h₂
  by_contra hc
  push Not at hc
  have h : 3 / 4 ≤ x + y + y ^ 2 := by nlinarith [sq_nonneg (y + 1 / 2)]
  nlinarith [mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ x + y + y ^ 2 by linarith)]

end CobordismLow.Sites.Exchange
