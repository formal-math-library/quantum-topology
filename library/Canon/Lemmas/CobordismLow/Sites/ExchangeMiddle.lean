import Canon.Lemmas.CobordismLow.Sites.ExchangeStrip

/-!
# The line in the middle of the cut

On the line `x = 7/48` the small values of the last time are taken below the height `-1/20` once
in each of two intervals of heights, rising in the one and falling in the other.

## Main results

* `CobordismLow.Sites.Exchange.exists_time_middle`, `mem_of_time_middle`, `eq_of_time_middle`,
  `slopeY_middle`.
-/

open Set

namespace CobordismLow.Sites.Exchange

variable {C u w : ℝ}

/-- The crossings with the middle of the cut have their turned heights in two intervals, one for
each direction of the last time. -/
theorem mem_of_time_middle (hC : |C| < 1 / 400) (hu : u < -1 / 20)
    (h : time 1 1 (7 / 48) u = C) : u < -3 / 4 ∨ -1 / 2 < u ∧ u < -1 / 10 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hC
  unfold time at h
  rcases le_or_gt u (-1 / 2) with hu' | hu'
  · left
    by_contra hc
    nlinarith [mul_nonneg (sub_nonneg.2 hu') (sub_nonneg.2 (not_lt.1 hc))]
  · right
    refine ⟨hu', ?_⟩
    by_contra hc
    nlinarith [mul_nonneg (sub_nonneg.2 hu.le) (sub_nonneg.2 (not_lt.1 hc))]

/-- Left of minus three quarters the last time rises along the line in the middle of the cut,
between minus one half and minus one tenth it falls. -/
theorem slopeY_middle : (u < -3 / 4 → 0 < slopeY 1 1 (7 / 48) u) ∧
    (-1 / 2 < u → u < -1 / 10 → slopeY 1 1 (7 / 48) u < 0) := by
  constructor <;> intros <;> unfold slopeY <;> nlinarith

/-- Two crossings in one of the intervals are equal. -/
theorem eq_of_time_middle (h : time 1 1 (7 / 48) u = time 1 1 (7 / 48) w)
    (hu : (u < -3 / 4 ∧ w < -3 / 4) ∨
      ((-1 / 2 < u ∧ u < -1 / 10) ∧ -1 / 2 < w ∧ w < -1 / 10)) : u = w := by
  unfold time at h
  have h' : (u - w) * (u ^ 2 + u * w + w ^ 2 + u + w + 7 / 48) = 0 := by linear_combination h
  refine sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_right ?_)
  rcases hu with ⟨hu, hw⟩ | ⟨⟨hu, hu'⟩, hw, hw'⟩
  · exact (show (0 : ℝ) < u ^ 2 + u * w + w ^ 2 + u + w + 7 / 48 by nlinarith).ne'
  · exact (show u ^ 2 + u * w + w ^ 2 + u + w + 7 / 48 < (0 : ℝ) by nlinarith).ne

/-- There are crossings in both intervals. -/
theorem exists_time_middle (hC : |C| < 1 / 400) :
    ∃ u w, (u < -3 / 4 ∧ time 1 1 (7 / 48) u = C) ∧
      ((-1 / 2 < w ∧ w < -1 / 10) ∧ time 1 1 (7 / 48) w = C) := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hC
  have hc : Continuous fun u : ℝ ↦ time 1 1 (7 / 48) u := by
    unfold time
    fun_prop
  obtain ⟨u, hu, e₁⟩ := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ -3 / 4)
    hc.continuousOn (show C ∈ Ioo (time 1 1 (7 / 48) (-1)) (time 1 1 (7 / 48) (-3 / 4)) by
      unfold time
      constructor <;> linarith)
  obtain ⟨w, hw, e₂⟩ := intermediate_value_Ioo' (by norm_num : (-2 / 5 : ℝ) ≤ -1 / 10)
    hc.continuousOn (show C ∈ Ioo (time 1 1 (7 / 48) (-1 / 10)) (time 1 1 (7 / 48) (-2 / 5)) by
      unfold time
      constructor <;> linarith)
  exact ⟨u, w, ⟨hu.2, e₁⟩, ⟨by linarith [hw.1], hw.2⟩, e₂⟩

end CobordismLow.Sites.Exchange
