/-
Placements of the column of two fields.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.FieldsColumn.Models
import Canon.Lemmas.DefectTQFT.FRS.Sketch.StageRules

/-!
# Placements of the column of two fields

A placement gives each ribbon and rectangle of the column a curve and a rectangle whose heights
follow the levels of the column, by one clock left of the middle of each cap and one right of it.
The line of `U'` keeps only the order of its points.  The curves of such a placement and those of
the column with the feet `1 / 4`, `1 / 2`, `7 / 12` and `3 / 4` stay apart in the three stages.

## Main definitions

* `DefectTQFT.FRS.FieldsColumn.centredFeet`: those feet.
* `DefectTQFT.FRS.FieldsColumn.IsFieldsPlacement`: a placement.

## Main results

* `DefectTQFT.FRS.FieldsColumn.place_centred`: the column with those feet in its halves.
-/

open Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace DefectTQFT.FRS

/-- Two depths keep points apart which change their places only where the depths keep their
order. -/
theorem StageApart.of_depth {p p' q q' : ℝ × ℝ × ℝ} (h : p.1 ≠ q.1)
    (h' : p'.2.1 ≠ q'.2.1 ∨ SameOrder p.1 q.1 p'.1 q'.1) : StageApart p p' q q' :=
  ⟨Or.inr (Or.inl h), h'.imp_right Or.inl, h'.imp_right fun h => Or.inl (h.elim (fun h => h.2.ne)
    fun h => h.2.ne')⟩

namespace FieldsColumn

/-- The feet of `V` and `V'` in the middles of the halves and those of `U` and `U'` at the
middle of the square. -/
def centredFeet : Feet :=
  ⟨1 / 4, 1 / 2, 7 / 12, 3 / 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The middle of a half. -/
def middle : Bool → ℝ
  | false => 1 / 4
  | true => 3 / 4

/-- The ribbons right of the middle of a cap go by the second clock. -/
def clock : CapRibbon → Bool
  | .fanRight => true
  | .pairRight => true
  | _ => false

/-- The edge right of the middle of a cap goes by the second clock. -/
def boxClock : Option FieldsCoupon → Bool
  | some (_, .edgeRight) => true
  | _ => false

theorem capHalf_zero (b : Bool) : capHalf b 0 = middle b := by
  cases b <;> norm_num [capHalf, capHalfStart, capPlace, middle]

theorem pos_of_ne (F : Feet) {r : FieldsRibbon} (h : r ≠ (true, .left)) (s : ℝ) :
    pos F r s = r.place F (height r s) := by
  rw [pos, turn_of_ne F h, sub_zero]

/-- The place of the line of `U'`. -/
theorem pos_turning (s : ℝ) :
    pos centredFeet (true, .left) s =
      7 / 12 - 1 / 12 * (1 - smoothStep (1 / 12) (7 / 12) (5 / 4 * s)) := by
  simp only [pos, turn, FieldsRibbon.place, FieldsRibbon.shift, centredFeet, capHalf,
    capHalfStart, capPlace, CapRibbon.place, CapRibbon.ends]
  ring

/-- The height of a ribbon other than the turning line is in its span. -/
theorem height_mem_span {r : FieldsRibbon} (h : r ≠ (true, .left)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : height r s ∈ Icc (span r).1 (span r).2 := by
  have := span_lt r
  obtain ⟨h0, h1⟩ := hs
  rw [height_of_ne h]
  constructor <;> nlinarith

/-- Where the height is that of an end, so is the time. -/
theorem height_eq_end {r : FieldsRibbon} (h : r ≠ (true, .left)) {s : ℝ} :
    (height r s = (span r).1 ↔ s = 0) ∧ (height r s = (span r).2 ↔ s = 1) := by
  have := (sub_pos.2 (span_lt r)).ne'
  rw [height_of_ne h]
  refine ⟨⟨fun e => ?_, fun e => by simp [e]⟩, ⟨fun e => ?_, fun e => by simp [e]⟩⟩
  · exact (mul_eq_zero.1 (show ((span r).2 - (span r).1) * s = 0 by linarith)).resolve_left this
  · exact mul_left_cancel₀ this (by linarith)

theorem height_strictMono {r : FieldsRibbon} (h : r ≠ (true, .left)) {s t : ℝ} (hst : s < t) :
    height r s < height r t := by
  rw [height_of_ne h, height_of_ne h]
  nlinarith [mul_lt_mul_of_pos_left hst (sub_pos.2 (span_lt r))]

/-- The height of the turning line is at most that of its top. -/
theorem height_turning {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    height (true, .left) s ∈ Ioc (-11 : ℝ) 3 ∧ (s < 1 → height (true, .left) s < 3) ∧
      (s ≤ 4 / 15 → height (true, .left) s ≤ -7 ∧ (0 < s → height (true, .left) s < -7)) := by
  obtain ⟨h0, h1⟩ := hs
  simp only [height, quadHeight, mem_Ioc]
  refine ⟨⟨by nlinarith [sq_nonneg (10 * s - 3)], by nlinarith⟩, fun h => by nlinarith,
    fun h => ⟨by nlinarith, fun h' => ?_⟩⟩
  nlinarith [mul_pos h' (show 0 < 15 - 25 * s by linarith)]

/-- The places of the column with centred feet, above the crossing of the lines. -/
theorem place_high (r : FieldsRibbon) {y : ℝ} (hy : -1 ≤ y) :
    r.place centredFeet y = capHalf r.1 (r.2.place y) :=
  (FieldsRibbon.of_ge centredFeet r hy).1

/-- **The halves of the column with centred feet.** -/
theorem place_centred (y : ℝ) :
    (∀ c : CapRibbon, c ≠ .left → FieldsRibbon.place centredFeet (false, c) y < 1 / 2) ∧
    (∀ c : CapRibbon, c ≠ .left → 7 / 12 < FieldsRibbon.place centredFeet (true, c) y) ∧
    (FieldsRibbon.place centredFeet (false, .left) y ≤ 1 / 2) ∧
    (-2 < y → FieldsRibbon.place centredFeet (false, .left) y < 1 / 2) := by
  have h0 := smoothStep_nonneg (-2) (-1) y
  have h1 := smoothStep_le_one (-2) (-1) y
  have a := smoothStep_nonneg 2 (5 / 2) y
  have a' := smoothStep_le_one 2 (5 / 2) y
  refine ⟨fun c hc => ?_, fun c hc => ?_, ?_, fun h => ?_⟩
  · cases c <;> first
      | exact absurd rfl hc
      | (simp only [FieldsRibbon.place, FieldsRibbon.shift, centredFeet, capHalf, capHalfStart,
          capPlace, CapRibbon.place, CapRibbon.ends]; linarith)
  · cases c <;> first
      | exact absurd rfl hc
      | (simp only [FieldsRibbon.place, FieldsRibbon.shift, centredFeet, capHalf, capHalfStart,
          capPlace, CapRibbon.place, CapRibbon.ends]; linarith)
  · simp only [FieldsRibbon.place, FieldsRibbon.shift, centredFeet, capHalf, capHalfStart,
      capPlace, CapRibbon.place, CapRibbon.ends]
    linarith
  · have : 0 < smoothStep (-2) (-1) y := by
      have := smoothStep_lt (a := -2) (b := -1) (c := min y (-3 / 2)) (s := -2) (t := y)
        (by norm_num) ⟨lt_min h (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
        (lt_min h (by norm_num)) (min_le_left _ _)
      rwa [smoothStep_of_le (by norm_num) le_rfl] at this
    simp only [FieldsRibbon.place, FieldsRibbon.shift, centredFeet, capHalf, capHalfStart,
      capPlace, CapRibbon.place, CapRibbon.ends]
    linarith

/-- A placement of the column: the curves `P`, the sides `Q` and the heights `Z` of the
rectangles, and the clocks `Ψ`. -/
structure IsFieldsPlacement (P : FieldsRibbon → ℝ → ℝ × ℝ × ℝ)
    (Q Z : Option FieldsCoupon → ℝ → ℝ) (Ψ : Bool → ℝ → ℝ) : Prop where
  mono : ∀ b, StrictMono (Ψ b)
  agree : ∀ y ≤ (21 / 4 : ℝ), Ψ true y = Ψ false y
  height_eq : ∀ r, r ≠ (true, .left) → ∀ s ∈ Icc (0 : ℝ) 1,
    (P r s).2.2 = Ψ (clock r.2) (height r s)
  rising : ∀ r, r ≠ (true, .left) → ∀ s ∈ Icc (0 : ℝ) 1, 0 < (deriv (P r) s).2.2
  box_smooth : ∀ c, ContDiff ℝ ∞ (Q c) ∧ ContDiff ℝ ∞ (Z c)
  box_rising : ∀ c, ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv (Q c) x ∧ 0 < deriv (Z c) x
  box_eq : ∀ c, ∀ t ∈ Icc (0 : ℝ) 1, Z c t = Ψ (boxClock c)
    ((rect centredFeet c).2.1 + ((rect centredFeet c).2.2 - (rect centredFeet c).2.1) * t)
  planar : ∀ b (c : CapRibbon), c ≠ .left → c ≠ .right → ∀ s ∈ Icc (0 : ℝ) 1,
    (P (b, c) s).1 = 1 / 2
  left_front : ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ (P (b, .left) s).1 ∧
    (s < 1 → Ψ false (1 / 4) ≤ (P (b, .left) s).2.2 → 1 / 2 < (P (b, .left) s).1)
  right_back : ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, (P (b, .right) s).1 ≤ 1 / 2 ∧
    (s < 1 → -8 < height (b, .right) s → (P (b, .right) s).1 < 1 / 2)
  first_half : ∀ c : CapRibbon, c ≠ .left → ∀ s ∈ Icc (0 : ℝ) 1, (P (false, c) s).2.1 < 1 / 2
  second_half : ∀ c : CapRibbon, c ≠ .left → ∀ s ∈ Icc (0 : ℝ) 1, 1 / 2 < (P (true, c) s).2.1
  middle_lines : ∀ s ∈ Icc (0 : ℝ) 1,
    (P (false, .left) s).2.1 ≤ 1 / 2 ∧ 1 / 2 ≤ (P (true, .left) s).2.1
  box_halves : ∀ k : CapCoupon, Q (some (false, k)) 1 < 1 / 2 ∧ 1 / 2 < Q (some (true, k)) 0
  of_middle : ∀ b, ∀ s ∈ Icc (0 : ℝ) 1,
    (P (b, .pairLeft) s).2.1 < middle b ∧ (P (b, .out) s).2.1 < middle b ∧
      (P (b, .fanLeft) s).2.1 < middle b ∧ (P (b, .exit) s).2.1 = middle b ∧
        middle b < (P (b, .fanRight) s).2.1 ∧ middle b < (P (b, .pairRight) s).2.1
  box_middle : ∀ b, Q (some (b, .field)) 1 < middle b ∧ Q (some (b, .edgeLeft)) 1 < middle b ∧
    middle b < Q (some (b, .edgeRight)) 0
  out_fan : ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    height (b, .out) s = height (b, .fanLeft) t → (P (b, .out) s).2.1 < (P (b, .fanLeft) t).2.1
  fan_pair : ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    height (b, .fanRight) t = height (b, .pairRight) s →
      (P (b, .fanRight) t).2.1 < (P (b, .pairRight) s).2.1
  out_box : ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, height (b, .out) s ∈ Icc (19 / 4 : ℝ) (21 / 4) →
    (P (b, .out) s).2.1 < Q (some (b, .fan)) 0
  pair_box : ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, height (b, .pairRight) s ∈ Icc (19 / 4 : ℝ) (21 / 4) →
    Q (some (b, .fan)) 1 < (P (b, .pairRight) s).2.1
  outer_box : ∀ s ∈ Icc (0 : ℝ) 1,
    (height (false, .right) s ∈ Icc (-7 : ℝ) (-6) → (P (false, .right) s).2.1 < Q none 0) ∧
      (height (true, .right) s ∈ Icc (-7 : ℝ) (-6) → Q none 1 < (P (true, .right) s).2.1)
  top_order : ∀ b, (P (b, .left) 1).2.1 < (P (b, .pairLeft) 1).2.1 ∧
    (P (b, .pairLeft) 1).2.1 < (P (b, .right) 1).2.1 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, height (b, .pairRight) s = 3 →
        (P (b, .right) 1).2.1 < (P (b, .pairRight) s).2.1
  turn_above : ∀ s ∈ Icc (0 : ℝ) 1, Ψ false (-8) < (P (true, .left) s).2.2 ∧
    (P (true, .left) s).2.2 ≤ Ψ false 3 ∧ ((P (true, .left) s).2.2 = Ψ false 3 ↔ s = 1)
  turn_start : ∀ s ∈ Icc (0 : ℝ) 1,
    (s ≤ 1 / 15 → (P (true, .left) s).2.2 ≤ Ψ false (-7)) ∧
      ((P (true, .left) s).2.1 = 1 / 2 → (P (true, .left) s).2.2 ≤ Ψ false (-7))
  turn_box : ∀ s ∈ Icc (0 : ℝ) 1, 0 < s →
    (s ≤ 4 / 15 → (P (true, .left) s).2.2 < Ψ false (-7)) ∧
      ((P (true, .left) s).2.2 < Ψ false (-7) ∨ Q none 1 < (P (true, .left) s).2.1)
  turn_order : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s < t →
    (P (true, .left) s).2.2 = (P (true, .left) t).2.2 →
      (P (true, .left) s).2.1 < (P (true, .left) t).2.1
  turn_velocity : ∀ s ∈ Icc (0 : ℝ) 1,
    ((deriv (P (true, .left)) s).2.2 = 0 → 0 < (deriv (P (true, .left)) s).2.1) ∧
      (s ≤ 1 / 15 → (deriv (P (true, .left)) s).2.2 < 0) ∧
        (7 / 15 ≤ s → 0 < (deriv (P (true, .left)) s).2.2)
  free_ends : P (false, .right) 0 = (1 / 2, 1 / 4, 0) ∧ P (true, .right) 0 = (1 / 2, 3 / 4, 0) ∧
    P (false, .exit) 1 = (1 / 2, 1 / 4, 1) ∧ P (true, .exit) 1 = (1 / 2, 3 / 4, 1)

end FieldsColumn

end DefectTQFT.FRS

end
