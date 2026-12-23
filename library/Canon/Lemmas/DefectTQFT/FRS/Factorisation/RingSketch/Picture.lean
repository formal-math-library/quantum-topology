/-
Curves which lie about the ring as those of the ring column.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingSketch.TargetPlaces
import Canon.Lemmas.DefectTQFT.FRS.Sketch.Stagewise

/-!
# Pictures of the ring

Curves and upright rectangles on the graph of the ring column are a picture of the ring if their
heights, places and depths are ordered as follows.  The rectangle of the handle is lowest, then
the lower vertex, then the level of the crossing, then a level over the line of `V'`, then the
upper vertex and the two edges.  The ring is in the plane of the centres.  The line of `V'` rises
behind it to the crossing and goes on in front of it or at its left; it has one turn, where it
moves to the left.  The middle leg does likewise, with its turn in its move to the left top.

Such curves stay apart from those of the ring column in the three stages of a comparison.

## Main definitions

* `DefectTQFT.FRS.IsRingPicture γ κ Q Z P₀ M z₀`: the conditions.
-/

open Set RibbonGraphB

noncomputable section

namespace DefectTQFT.FRS

/-- The curves `γ` and the rectangles `κ` lie about each other as a picture of the ring, with the
ring right of the place `P₀`, the crossing at the height `z₀` and the line of `V'` below `M`. -/
structure IsRingPicture (γ : Fin 8 → ℝ → ℝ × ℝ × ℝ) (κ : Fin 5 → ℝ × ℝ → ℝ × ℝ × ℝ)
    (Q Z : Fin 5 → ℝ → ℝ) (P₀ M z₀ : ℝ) : Prop where
  /-- The rectangles are upright. -/
  box : ∀ c, IsUprightBox (κ c) (Q c) (Z c)
  /-- The place at the left of the ring. -/
  left_bound : P₀ ∈ Ioo (1 / 4 : ℝ) (3 / 4)
  /-- The levels of the rectangles. -/
  levels : Z 4 1 < Z 0 0 ∧ Z 0 1 < z₀ ∧ z₀ < M ∧ M ≤ Z 1 0 ∧ Z 1 1 < Z 2 0 ∧ Z 1 1 < Z 3 0
  /-- The places of the rectangles. -/
  sides : Q 4 1 < 3 / 4 ∧ P₀ ≤ Q 0 0 ∧ P₀ ≤ Q 1 0 ∧ P₀ ≤ Q 2 0 ∧ Q 2 1 < 3 / 4 ∧ 3 / 4 < Q 3 0
  /-- The straight ribbons rise. -/
  rising : ∀ r, r ≠ 1 → r ≠ 3 → ∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv (fun t => (γ r t).2.2) s
  /-- They are in the plane of the centres. -/
  flat : ∀ r, r ≠ 1 → r ≠ 3 → ∀ s ∈ Icc (0 : ℝ) 1, (γ r s).1 = 1 / 2
  /-- The line of `V` is straight and ends in the handle. -/
  line : (∀ s ∈ Icc (0 : ℝ) 1, (γ 0 s).2.1 = 1 / 4) ∧ (γ 0 1).2.2 = Z 4 0
  /-- The places in the ring. -/
  ring_places : ∀ s ∈ Icc (0 : ℝ) 1, ((γ 2 s).2.1 ∈ Ico P₀ (3 / 4) ∧
    (γ 5 s).2.1 ∈ Ico P₀ (3 / 4)) ∧ 3 / 4 < (γ 4 s).2.1 ∧ 3 / 4 < (γ 7 s).2.1 ∧
      (γ 6 s).2.1 = 3 / 4
  /-- The ribbons of the ring start and end at its rectangles. -/
  ring_ends : (γ 2 0).2.2 = Z 0 1 ∧ (γ 3 0).2.2 = Z 0 1 ∧ (γ 4 0).2.2 = Z 0 1 ∧
    (γ 5 0).2.2 = Z 1 1 ∧ (γ 6 0).2.2 = Z 1 1 ∧ (γ 7 0).2.2 = Z 1 1 ∧ (γ 2 1).2.2 = Z 2 0 ∧
      (γ 5 1).2.2 = Z 2 0 ∧ (γ 4 1).2.2 = Z 3 0 ∧ (γ 7 1).2.2 = Z 3 0
  /-- The legs from below are outside those from above and the upper vertex. -/
  outer : ∀ s ∈ Icc (0 : ℝ) 1,
    (∀ t ∈ Icc (0 : ℝ) 1, (γ 2 s).2.2 = (γ 5 t).2.2 → (γ 2 s).2.1 < (γ 5 t).2.1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, (γ 4 s).2.2 = (γ 7 t).2.2 → (γ 7 t).2.1 < (γ 4 s).2.1) ∧
    ((γ 2 s).2.2 ∈ Icc (Z 1 0) (Z 1 1) → (γ 2 s).2.1 < Q 1 0) ∧
    ((γ 4 s).2.2 ∈ Icc (Z 1 0) (Z 1 1) → Q 1 1 < (γ 4 s).2.1)
  /-- The right leg is outside above the crossing. -/
  right_high : ∀ s ∈ Icc (0 : ℝ) 1, z₀ ≤ (γ 4 s).2.2 → 23 / 5 ≤ ringColumnHeight 4 s
  /-- The line of `V'` ends in the handle and is above it in its descent. -/
  core_end : (γ 1 1).2.2 = Z 4 1 ∧ ∀ s ∈ Ico (4 / 5 : ℝ) 1, Z 4 1 < (γ 1 s).2.2
  /-- It is below `M`. -/
  core_top : ∀ s ∈ Icc (0 : ℝ) 1, (γ 1 s).2.2 < M
  /-- Up to the crossing it is behind the ring, then in front or at the left. -/
  core_zone : ∀ s ∈ Icc (0 : ℝ) 1,
    (ringColumnHeight 1 s ≤ 37 / 5 ∧ (γ 1 s).2.1 = 3 / 4 ∧ (γ 1 s).2.2 ≤ z₀ ∧
      (Z 0 0 ≤ (γ 1 s).2.2 → (γ 1 s).2.2 < z₀ → (γ 1 s).1 < 1 / 2)) ∨
    ((s ≤ 4 / 5 → z₀ < (γ 1 s).2.2) ∧
      (1 / 2 < (γ 1 s).1 ∨ ((γ 1 s).2.1 < P₀ ∧ 9 / 40 ≤ s)))
  /-- It never moves to the right. -/
  core_antitone : AntitoneOn (fun t => (γ 1 t).2.1) (Icc 0 1) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, (γ 1 s).2.1 ≤ 3 / 4
  /-- It has one turn, where it moves to the left. -/
  core_turn : (∀ s ∈ Icc (0 : ℝ) (4 / 5), 0 < deriv (fun t => (γ 1 t).2.2) s) ∧
    (∀ s ∈ Icc (4 / 5 : ℝ) (7 / 8), deriv (fun t => (γ 1 t).2.1) s < 0) ∧
    ∀ s ∈ Icc (7 / 8 : ℝ) 1, deriv (fun t => (γ 1 t).2.2) s < 0
  /-- The middle leg is above the handle and not right of the crossing. -/
  middle_mem : ∀ s ∈ Icc (0 : ℝ) 1, (γ 3 s).2.1 ≤ 3 / 4 ∧ Z 0 1 ≤ (γ 3 s).2.2 ∧
    (0 < s → Z 0 1 < (γ 3 s).2.2) ∧
      (M ≤ (γ 3 s).2.2 → (γ 3 s).2.1 = 1 / 4 ∧ 23 / 2 ≤ ringColumnHeight 3 s)
  /-- It is straight, in front, or at the left. -/
  middle_zone : ∀ s ∈ Icc (0 : ℝ) 1,
    ((γ 3 s).2.1 = 3 / 4 ∧ ringColumnHeight 3 s ≤ 147 / 25) ∨ 1 / 2 < (γ 3 s).1 ∨
      ((γ 3 s).2.1 < P₀ ∧ 6 ≤ ringColumnHeight 3 s)
  /-- It has one turn, where it moves to the left. -/
  middle_turn : AntitoneOn (fun t => (γ 3 t).2.1) (Icc 0 1) ∧
    ∃ a e : ℝ, 12 / 19 < a ∧ a < e ∧ e < 13 / 19 ∧
      (∀ s ∈ Icc 0 a, 0 < deriv (fun t => (γ 3 t).2.2) s) ∧
      (∀ s ∈ Icc a e, deriv (fun t => (γ 3 t).2.1) s < 0 ∨ 0 < deriv (fun t => (γ 3 t).2.2) s) ∧
      StrictAntiOn (fun t => (γ 3 t).2.1) (Icc a e) ∧
      ∀ s ∈ Icc e 1, 0 < deriv (fun t => (γ 3 t).2.2) s
  /-- The lower half of the middle leg is below the line of `V'`. -/
  middle_below : (∀ s ∈ Icc (1 / 5 : ℝ) (1 / 4), ∀ t ∈ Icc (0 : ℝ) 1,
      ringColumnHeight 3 t < 147 / 25 → (γ 3 t).2.2 < (γ 1 s).2.2) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ringColumnHeight 3 t ≤ 14 → (γ 3 t).2.2 < (γ 1 (4 / 5)).2.2) ∧
    ∀ s ∈ Icc (1 / 2 : ℝ) (4 / 5), ∀ t ∈ Icc (0 : ℝ) 1,
      ringColumnHeight 3 t ≤ 33 / 5 → (γ 3 t).2.2 < (γ 1 s).2.2
  /-- At one height the two are apart by place or depth. -/
  core_middle : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (γ 1 s).2.2 = (γ 3 t).2.2 →
    ((γ 3 t).2.1 < (γ 1 s).2.1 ∧ s ≤ 4 / 5 ∧
      (ringColumnHeight 1 s ≤ 37 / 5 ∨ 153 / 25 ≤ ringColumnHeight 3 t)) ∨
    ((γ 1 s).1 ≠ (γ 3 t).1 ∧
      (ringColumnHeight 1 s ≤ 37 / 5 ∨ (γ 1 s).1 < (γ 3 t).1 ∧ 43 / 5 ≤ ringColumnHeight 1 s)) ∨
    ((γ 1 s).2.1 < (γ 3 t).2.1 ∧ 5 / 6 ≤ s ∧ ringColumnHeight 3 t ≤ 71 / 5)

end DefectTQFT.FRS

end
