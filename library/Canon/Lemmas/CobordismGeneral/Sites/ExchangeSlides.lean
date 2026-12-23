import Canon.Lemmas.CobordismGeneral.Sites.ExchangePlane

/-!
# Signs of the exchange along slides of its strips

At the parameter one, left of one half the critical values along the first variable are not
positive, and below the middle row far below zero; the cut at the origin stays below any value
larger than `1 / 25000` over all rows, and over the lowest row the function is negative all the
way from that cut to the right end.  The same holds with signs changed at minus one.

## Main results

* `CobordismGeneral.Sites.ExchangePlane.time_critical_nonpos`, `time_critical_lt`: the critical
  values.
* `CobordismGeneral.Sites.ExchangePlane.sheared_centre_le_all`, `sheared_low_lt`: the values.
* `CobordismGeneral.Sites.ExchangePlane.sheared_mirror`, `critical_mirror`: the side of minus one.
-/

open Set

namespace CobordismGeneral.Sites.ExchangePlane

variable {a b : ℝ}

/-- Left of one half no critical value is positive. -/
theorem time_critical_nonpos (ha : a ≤ 1 / 2) (h : slope 1 a b = 0) : time 1 a b ≤ 0 := by
  rw [time_of_slope_eq_zero h]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) (by linarith)

/-- Below the middle row, left of the middle cut, the critical values are far below zero. -/
theorem time_critical_lt (ha : a ≤ 2 / 5) (hb : b ≤ -(1 / 32)) (h : slope 1 a b = 0) :
    time 1 a b < -(1 / 10000) := by
  rw [time_of_slope_eq_zero h]
  simp only [slope] at h
  have ha₀ : 1 / 64 ≤ a := by nlinarith [sq_nonneg a]
  rcases le_total a (1 / 10) with ha₁ | ha₁
  · nlinarith [mul_le_mul (show (1 / 64 : ℝ) ^ 2 ≤ a ^ 2 by nlinarith)
      (show (4 : ℝ) / 5 ≤ 1 - 2 * a by linarith) (by norm_num) (sq_nonneg a)]
  · nlinarith [mul_le_mul (show (1 / 10 : ℝ) ^ 2 ≤ a ^ 2 by nlinarith)
      (show (1 : ℝ) / 5 ≤ 1 - 2 * a by linarith) (by norm_num) (sq_nonneg a)]

/-- The cut at the origin is below any value larger than `1 / 25000`, over all rows. -/
theorem sheared_centre_le_all (ha : |a| ≤ 1 / 1024) (hb : |b| ≤ 2) :
    sheared 1 a b ≤ 1 / 25000 := by
  rcases le_total |b| (1 / 16) with h | h
  · exact sheared_centre_le ha h
  · linarith [sheared_centre_lt ha (show 1 / 32 ≤ |b| by linarith) hb]

/-- Over the lowest row the function is negative from the cut at the origin to the right end. -/
theorem sheared_low_lt (ha : -(1 / 1024) ≤ a) (hb₂ : b ≤ -1) :
    sheared 1 a b < -(1 / 10000) := by
  simp only [sheared, time]
  set x := a - 3 / 16 * 1 * b with hx
  rw [show -x ^ 3 + 1 * x ^ 2 + x * b = x * (x * (1 - x) + b) by ring]
  have hy : x * (1 - x) + b ≤ -(3 / 4) := by nlinarith [sq_nonneg (x - 1 / 2)]
  nlinarith [mul_le_mul (show (3 : ℝ) / 32 ≤ x by linarith)
    (show (3 : ℝ) / 4 ≤ -(x * (1 - x) + b) by linarith) (by norm_num) (by linarith)]

/-- The values at minus one. -/
theorem sheared_mirror (a b : ℝ) : sheared (-1) a b = -sheared 1 (-a) b := by
  simpa using sheared_neg_neg 1 (-a) b

/-- The critical values at minus one. -/
theorem critical_mirror (h : slope (-1) a b = 0) :
    slope 1 (-a) b = 0 ∧ time (-1) a b = -time 1 (-a) b :=
  ⟨((slope_neg_neg 1 (-a) b).symm.trans (by rw [neg_neg])).trans h, by
    simpa using time_neg_neg 1 (-a) b⟩

end CobordismGeneral.Sites.ExchangePlane
