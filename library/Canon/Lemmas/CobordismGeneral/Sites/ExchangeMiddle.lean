import Canon.Lemmas.CobordismGeneral.Sites.ExchangePlane

/-!
# The middle strip of the rows of the exchange

Over the strip of half width `1 / 512` the critical values along the first variable of the
function of the exchange stay above `-1 / 20000` for parameters from zero to one, and so do they
below that strip at the parameter zero.  At the parameter one the function itself stays above that
bound over the strip left of the middle cut, and right of it its critical values are not negative.

## Main results

* `CobordismGeneral.Sites.ExchangePlane.lt_time_middle_critical`
* `CobordismGeneral.Sites.ExchangePlane.time_nonneg_of_slope`
* `CobordismGeneral.Sites.ExchangePlane.lt_sheared_middle`, with the mirrors at negative parameters
-/

namespace CobordismGeneral.Sites.ExchangePlane

variable {s a b : ℝ}

/-- **Critical values over the middle strip.** -/
theorem lt_time_middle_critical (hs : 0 ≤ s) (hb : b ≤ 1 / 512) (hb' : s = 0 ∨ -(1 / 512) ≤ b)
    (h : slope s a b = 0) : -(1 / 20000) < time s a b := by
  have e : 2 * time s a b = a * (a ^ 2 + b) := by
    simp only [slope] at h
    simp only [time]
    linear_combination a * h
  simp only [slope] at h
  rcases le_or_gt 0 a with ha | ha
  · by_contra hc
    have hneg : a * (a ^ 2 + b) ≤ -(1 / 10000) := by linarith [not_lt.1 hc]
    have hab : a ^ 2 + b < 0 := neg_of_mul_neg_right (by linarith) ha
    rcases hb' with rfl | hb'
    · nlinarith [sq_nonneg a]
    · have ha' : a ≤ 1 / 22 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left (show -(1 / 512) ≤ a ^ 2 + b by nlinarith) ha]
  · have hb₀ : 3 * a ^ 2 ≤ b := by nlinarith
    have ha' : -(1 / 39) ≤ a := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (show a ^ 2 + b ≤ 4 / 3 * (1 / 512) by nlinarith)
      (show 0 ≤ -a by linarith)]

/-- Right of the middle cut critical values at the parameter one are not negative. -/
theorem time_nonneg_of_slope (ha : 3 / 8 ≤ a) (hb : -(1 / 16) ≤ b) (h : slope 1 a b = 0) :
    0 ≤ time 1 a b := by
  rw [time_of_slope_eq_zero h]
  simp only [slope] at h
  exact mul_nonneg (sq_nonneg a) (by nlinarith)

/-- **Over the middle strip, left of the middle cut.** -/
theorem lt_sheared_middle (ha : a ≤ 7 / 16) (hb : |b| ≤ 1 / 512) :
    -(1 / 20000) < sheared 1 a b := by
  obtain ⟨hb₁, hb₂⟩ := abs_le.1 hb
  simp only [sheared, time]
  have hx : a - 3 / 16 * 1 * b ≤ 1 / 2 := by linarith
  generalize a - 3 / 16 * 1 * b = x at hx
  nlinarith [sq_nonneg (x + b), mul_nonneg (sq_nonneg x) (show (0 : ℝ) ≤ 1 / 2 - x by linarith)]

/-- The same below the middle strip on the other side. -/
theorem time_middle_critical_lt (hs : s ≤ 0) (hb : b ≤ 1 / 512) (hb' : s = 0 ∨ -(1 / 512) ≤ b)
    (h : slope s a b = 0) : time s a b < 1 / 20000 := by
  have := lt_time_middle_critical (s := -s) (a := -a) (neg_nonneg.2 hs) hb
    (hb'.imp neg_eq_zero.2 id) ((slope_neg_neg s a b).trans h)
  rw [time_neg_neg] at this
  linarith

/-- On the other side the function stays below over the middle strip. -/
theorem sheared_middle_lt (ha : -(7 / 16) ≤ a) (hb : |b| ≤ 1 / 512) :
    sheared (-1) a b < 1 / 20000 := by
  have := lt_sheared_middle (a := -a) (by linarith) hb
  rw [show sheared (-1) a b = -sheared 1 (-a) b by simpa using sheared_neg_neg 1 (-a) b]
  linarith

/-- Left of the middle cut critical values at the parameter minus one are not positive. -/
theorem time_nonpos_of_slope (ha : a ≤ -(3 / 8)) (hb : -(1 / 16) ≤ b) (h : slope (-1) a b = 0) :
    time (-1) a b ≤ 0 := by
  have := time_nonneg_of_slope (a := -a) (by linarith) hb
    (((slope_neg_neg 1 (-a) b).symm.trans (by rw [neg_neg])).trans h)
  rw [show time (-1) a b = -time 1 (-a) b by simpa using time_neg_neg 1 (-a) b]
  linarith

end CobordismGeneral.Sites.ExchangePlane
