/-
The places and depths of the ribbons of the ring column.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingSketch.Target
import Canon.Lemmas.Analysis.SmoothTransition

/-!
# The places of the ring column

Where the ribbons of the ring column are, in the units of the sketch, as far as a comparison with
another picture of the ring needs it: outside their moves they stand still in the plane of the
centres, inside they are in front of it.

## Main definitions

* `DefectTQFT.FRS.ringX r s`: the place of the ribbon `r` at the time `s`.

## Main results

* `DefectTQFT.FRS.core_cases`, `DefectTQFT.FRS.middle_cases`, `DefectTQFT.FRS.right_cases`,
  `DefectTQFT.FRS.line_cases`: the places by the height.
-/

open Set RibbonGraphB

noncomputable section

namespace DefectTQFT.FRS

/-- A step strictly inside its interval is strictly between `0` and `1`. -/
theorem smoothStep_mem_unit {a b y : ℝ} (h : y ∈ Ioo a b) :
    smoothStep a b y ∈ Ioo (0 : ℝ) 1 := by
  have hab : 0 < b - a := by linarith [h.1, h.2]
  refine ⟨Real.smoothTransition.pos_of_pos (div_pos (sub_pos.2 h.1) hab),
    Real.smoothTransition.lt_one_of_lt_one ?_⟩
  rw [div_lt_one hab]
  linarith [h.2]

/-- The lift strictly inside a move is positive. -/
theorem moveLift_pos {a b y : ℝ} (h : y ∈ Ioo a b) : 0 < moveLift a b y := by
  obtain ⟨h0, h1⟩ := smoothStep_mem_unit h
  exact div_pos (mul_pos h0 (sub_pos.2 h1)) two_pos

/-- The place of a ribbon of the column, in the units of the sketch. -/
def ringX (r : Fin 8) (s : ℝ) : ℝ :=
  (ringIndex r).place (ringColumnHeight r s) - ringColumnTurn r s

/-- The depth of a ribbon of the column. -/
def ringD (r : Fin 8) (s : ℝ) : ℝ :=
  (ringIndex r).depth (ringColumnHeight r s)

/-- The heights of the ribbons other than the line of `V'`. -/
theorem ringColumnHeight_values (s : ℝ) :
    ringColumnHeight 0 s = -1 + 73 / 4 * s ∧ ringColumnHeight 2 s = 2 + 9 * s ∧
      ringColumnHeight 3 s = 2 + 19 * s ∧ ringColumnHeight 4 s = 2 + 21 / 2 * s ∧
      ringColumnHeight 5 s = 10 + s ∧ ringColumnHeight 6 s = 10 + 11 * s ∧
      ringColumnHeight 7 s = 10 + 5 / 2 * s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [ringColumnHeight_of_ne (by decide)] <;>
    norm_num [ringIndex, RingRibbon.levels, ringStart]

theorem ringColumnHeight_rising {r : Fin 8} (hr : r ≠ 1) :
    StrictMono (ringColumnHeight r) ∧ ∀ s, 0 < deriv (ringColumnHeight r) s := by
  have h : 0 < (ringIndex r).levels.2 - ringStart r := sub_pos.2 (ringStart_mem r).2
  refine ⟨fun s t hst => ?_, fun s => by rw [deriv_height_of_ne hr]; exact h⟩
  rw [ringColumnHeight_of_ne hr, ringColumnHeight_of_ne hr]
  linarith [mul_lt_mul_of_pos_left hst h]

/-- The still ribbons. -/
theorem ringX_still (s : ℝ) :
    ringX 2 s = 3 ∧ ringX 5 s = 4 ∧ ringX 6 s = 5 ∧ ringX 7 s = 11 / 2 ∧ ringD 2 s = 1 / 2 ∧
      ringD 5 s = 1 / 2 ∧ ringD 6 s = 1 / 2 ∧ ringD 7 s = 1 / 2 ∧ ringD 0 s = 1 / 2 := by
  simp [ringX, ringD, ringIndex, RingRibbon.place, RingRibbon.depth, ringColumnTurn, Fin.ext_iff]

/-- The line of `V`. -/
theorem line_cases (s : ℝ) :
    ringX 0 s ∈ Icc (0 : ℝ) (3 / 2) ∧
      (ringX 0 s = 0 → ringColumnHeight 0 s ≤ 9 / 10) := by
  rw [ringX, ringColumnTurn_of_ne (by decide), sub_zero]
  generalize ringColumnHeight 0 s = y
  show 3 / 2 * smoothStep (1 / 2) (9 / 10) y ∈ Icc (0 : ℝ) (3 / 2) ∧ _
  have h0 := smoothStep_nonneg (1 / 2) (9 / 10) y
  have h1 := smoothStep_le_one (1 / 2) (9 / 10) y
  refine ⟨⟨by linarith, by linarith⟩, fun h => ?_⟩
  by_contra hy
  simp only [ringIndex, RingRibbon.place,
    smoothStep_of_ge (show (1 / 2 : ℝ) < 9 / 10 by norm_num) (not_le.1 hy).le] at h
  norm_num at h

/-- The right leg. -/
theorem right_cases (s : ℝ) :
    (ringX 4 s = 4 ∧ ringD 4 s = 1 / 2 ∧ ringColumnHeight 4 s ≤ 17 / 5) ∨
      (ringX 4 s ∈ Ioo (4 : ℝ) 6 ∧ 1 / 2 < ringD 4 s ∧
        ringColumnHeight 4 s ∈ Ioo (17 / 5 : ℝ) (23 / 5)) ∨
      (ringX 4 s = 6 ∧ ringD 4 s = 1 / 2 ∧ 23 / 5 ≤ ringColumnHeight 4 s) := by
  rw [ringX, ringD, ringColumnTurn_of_ne (by decide), sub_zero]
  generalize ringColumnHeight 4 s = y
  simp only [ringIndex, RingRibbon.place, RingRibbon.depth]
  rcases le_or_gt y (17 / 5) with h | h
  · refine .inl ⟨?_, ?_, h⟩ <;>
      simp [moveLift, smoothStep_of_le (show (17 / 5 : ℝ) < 23 / 5 by norm_num) h]
  rcases le_or_gt (23 / 5) y with h' | h'
  · refine .inr (.inr ⟨?_, ?_, h'⟩) <;>
      norm_num [moveLift, smoothStep_of_ge (show (17 / 5 : ℝ) < 23 / 5 by norm_num) h']
  obtain ⟨a, b⟩ := smoothStep_mem_unit (show y ∈ Ioo (17 / 5 : ℝ) (23 / 5) from ⟨h, h'⟩)
  exact .inr (.inl ⟨⟨by linarith, by linarith⟩,
    by linarith [moveLift_pos (show y ∈ Ioo (17 / 5 : ℝ) (23 / 5) from ⟨h, h'⟩)], h, h'⟩)

/-- The line of `V'`: straight, moving in front, or at the left and turning. -/
theorem core_cases {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (ringX 1 s = 5 ∧ ringD 1 s = 1 / 2 ∧ ringColumnHeight 1 s ≤ 37 / 5 ∧ s < 1 / 4) ∨
      (ringX 1 s ∈ Ioo (5 / 2 : ℝ) 5 ∧ 1 / 2 < ringD 1 s ∧
        ringColumnHeight 1 s ∈ Ioo (37 / 5 : ℝ) (43 / 5) ∧ s < 1 / 4) ∨
      (ringX 1 s = 5 / 2 - smoothStep (13 / 20) (19 / 20) s ∧ ringD 1 s = 1 / 2 ∧
        43 / 5 ≤ ringColumnHeight 1 s) := by
  rcases le_or_gt (13 / 20) s with hs' | hs'
  · have h71 := (ringColumnHeight_top hs' hs.2).1
    refine .inr (.inr ⟨?_, ?_, by linarith⟩)
    · rw [ringX]
      exact place_top hs' hs.2
    · simp [ringD, ringIndex, RingRibbon.depth,
        moveLift_of_ge (show (37 / 5 : ℝ) < 43 / 5 by norm_num)
          (show 43 / 5 ≤ ringColumnHeight 1 s by linarith)]
  have ht : smoothStep (13 / 20) (19 / 20) s = 0 := smoothStep_of_le (by norm_num) hs'.le
  have hlow : ringColumnHeight 1 s < 43 / 5 → s < 1 / 4 := fun h => by
    rw [ringColumnHeight_one] at h
    nlinarith
  rw [ringX, ringD, ringColumnTurn_one, ht, sub_zero, sub_zero]
  generalize ringColumnHeight 1 s = y at hlow
  simp only [ringIndex, RingRibbon.place, RingRibbon.depth]
  rcases le_or_gt y (37 / 5) with h | h
  · refine .inl ⟨?_, ?_, h, hlow (by linarith)⟩ <;>
      simp [moveLift, smoothStep_of_le (show (37 / 5 : ℝ) < 43 / 5 by norm_num) h]
  rcases le_or_gt (43 / 5) y with h' | h'
  · refine .inr (.inr ⟨?_, ?_, h'⟩) <;>
      norm_num [moveLift, smoothStep_of_ge (show (37 / 5 : ℝ) < 43 / 5 by norm_num) h']
  obtain ⟨a, b⟩ := smoothStep_mem_unit (show y ∈ Ioo (37 / 5 : ℝ) (43 / 5) from ⟨h, h'⟩)
  exact .inr (.inl ⟨⟨by linarith, by linarith⟩,
    by linarith [moveLift_pos (show y ∈ Ioo (37 / 5 : ℝ) (43 / 5) from ⟨h, h'⟩)], ⟨h, h'⟩,
    hlow h'⟩)

/-- Where the line of `V'` is at its left. -/
theorem core_left {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : 9 / 40 ≤ s) :
    ringX 1 s ≤ 5 / 2 ∧ (4 / 5 ≤ s → ringX 1 s ≤ 2) ∧ (4 / 5 ≤ s → s < 1 →
      71 / 4 < ringColumnHeight 1 s) := by
  have hY : 43 / 5 ≤ ringColumnHeight 1 s := by
    rw [ringColumnHeight_one]
    nlinarith [hs.2]
  rcases core_cases hs with ⟨-, -, h', -⟩ | ⟨-, -, h', -⟩ | ⟨e, -, -⟩
  · linarith
  · linarith [h'.2]
  refine ⟨by linarith [smoothStep_nonneg (13 / 20) (19 / 20) s], fun h4 => ?_, fun h4 h1 => ?_⟩
  · have := (monotone_smoothStep (show (13 / 20 : ℝ) < 19 / 20 by norm_num)) h4
    rw [show smoothStep (13 / 20 : ℝ) (19 / 20) (4 / 5) = 1 / 2 by
      rw [smoothStep, show ((4 / 5 : ℝ) - 13 / 20) / (19 / 20 - 13 / 20) = 1 / 2 by norm_num,
        Real.smoothTransition_half]] at this
    linarith
  · rw [ringColumnHeight_one]
    nlinarith

/-- The middle leg by its height. -/
theorem middle_cases (s : ℝ) :
    (ringX 3 s = 7 / 2 ∧ ringD 3 s = 1 / 2 ∧ ringColumnHeight 3 s ≤ 27 / 5) ∨
      (ringX 3 s ∈ Ioo (2 : ℝ) (7 / 2) ∧ 1 / 2 < ringD 3 s ∧
        ringColumnHeight 3 s ∈ Ioo (27 / 5 : ℝ) (33 / 5)) ∨
      (ringX 3 s = 2 ∧ ringD 3 s = 1 / 2 ∧ ringColumnHeight 3 s ∈ Icc (33 / 5 : ℝ) 14) ∨
      (ringX 3 s = 2 - 2 * smoothStep 14 15 (ringColumnHeight 3 s) ∧ 1 / 2 < ringD 3 s ∧
        ringColumnHeight 3 s ∈ Ioo (14 : ℝ) 15) ∨
      (ringX 3 s = 0 ∧ ringD 3 s = 1 / 2 ∧ 15 ≤ ringColumnHeight 3 s) := by
  rw [ringX, ringD, ringColumnTurn_of_ne (by decide), sub_zero]
  generalize ringColumnHeight 3 s = y
  simp only [ringIndex, RingRibbon.place, RingRibbon.depth]
  rcases le_or_gt y (27 / 5) with h | h
  · refine .inl ⟨?_, ?_, h⟩ <;>
      simp [moveLift, smoothStep_of_le (show (27 / 5 : ℝ) < 33 / 5 by norm_num) h,
        smoothStep_of_le (show (14 : ℝ) < 15 by norm_num) (show y ≤ 14 by linarith)]
  rcases lt_or_ge y (33 / 5) with h' | h'
  · obtain ⟨a, b⟩ := smoothStep_mem_unit (show y ∈ Ioo (27 / 5 : ℝ) (33 / 5) from ⟨h, h'⟩)
    have e := smoothStep_of_le (show (14 : ℝ) < 15 by norm_num) (show y ≤ 14 by linarith)
    refine .inr (.inl ⟨⟨by linarith, by linarith⟩, ?_, h, h'⟩)
    linarith [moveLift_pos (show y ∈ Ioo (27 / 5 : ℝ) (33 / 5) from ⟨h, h'⟩),
      moveLift_of_le (show (14 : ℝ) < 15 by norm_num) (show y ≤ 14 by linarith)]
  have e1 := smoothStep_of_ge (show (27 / 5 : ℝ) < 33 / 5 by norm_num) h'
  have e2 := moveLift_of_ge (show (27 / 5 : ℝ) < 33 / 5 by norm_num) h'
  rw [e1, e2]
  rcases le_or_gt y 14 with h2 | h2
  · refine .inr (.inr (.inl ⟨?_, ?_, h', h2⟩)) <;>
      norm_num [moveLift, smoothStep_of_le (show (14 : ℝ) < 15 by norm_num) h2]
  rcases le_or_gt 15 y with h3 | h3
  · refine .inr (.inr (.inr (.inr ⟨?_, ?_, h3⟩))) <;>
      norm_num [moveLift, smoothStep_of_ge (show (14 : ℝ) < 15 by norm_num) h3]
  exact .inr (.inr (.inr (.inl ⟨by ring,
    by linarith [moveLift_pos (show y ∈ Ioo (14 : ℝ) 15 from ⟨h2, h3⟩)], h2, h3⟩)))

theorem middle_mem (s : ℝ) : ringX 3 s ∈ Icc (0 : ℝ) (7 / 2) := by
  rw [ringX, ringColumnTurn_of_ne (by decide), sub_zero]
  exact RingRibbon.place_mem_range .middle _

theorem line_mem (s : ℝ) : ringX 0 s ∈ Icc (0 : ℝ) (3 / 2) :=
  (line_cases s).1

theorem right_mem (s : ℝ) : ringX 4 s ∈ Icc (4 : ℝ) 6 := by
  rw [ringX, ringColumnTurn_of_ne (by decide), sub_zero]
  exact RingRibbon.place_mem_range .right _

theorem core_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ringX 1 s ∈ Icc (3 / 2 : ℝ) 5 := by
  rcases core_cases hs with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
  · rw [e]; norm_num
  · exact ⟨by linarith [e.1], e.2.le⟩
  · rw [e]
    exact ⟨by linarith [smoothStep_le_one (13 / 20) (19 / 20) s],
      by linarith [smoothStep_nonneg (13 / 20) (19 / 20) s]⟩

end DefectTQFT.FRS

end
