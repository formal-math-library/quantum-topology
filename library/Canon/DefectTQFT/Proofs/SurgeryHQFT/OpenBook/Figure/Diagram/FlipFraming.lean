/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.StaticPlan

/-!
# The framings at the faces under the shears of a flip

At its face the framing of a leg runs along the chord of the face from the last vertex to the
first.  The table of a flip gives, stage by stage, the side on which this chord lies of the leg in
the screen.  Where the side changes, the chord less the multiple of the leg that takes away the
kept row points to the viewer.  The only exception is the leg from the middle in the first two
flips of a crossing: in the first stage, and where it turns upright at its face, it points away,
and before and after both it lies on the same side.

## Main definitions

* `Cell.faceChord`, `Cell.chordValue`, `Cell.rowCross`: the chord, its values and its sides.
* `Cell.startCross`, `Cell.rowAlign`, `Cell.faceAlign`: the same with the depth and the place
  across at the start.
* `Cell.HasFramingRules`: the conditions on a leg.

## Main results

* `Cell.rowCross_last_ne_zero`, `Cell.rowCross_keeps`: the sides of the table.
* `Cell.hasFramingRules_window`, `Cell.hasFramingRules_rest`: every flip meets the conditions.
-/

open RibbonGraphB
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Local Flip Corners lowFlip slots crossingMid corners)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (position slitDir mid halfWide peak)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open DualModel (vertex firstVertex lastVertex)

/-- The chord of the face of a leg from its last vertex to its first. -/
def faceChord (j : Fin 4) : ℝ × ℝ × ℝ :=
  vertex (firstVertex j) - vertex (lastVertex j)

/-- The chord with integer coordinates. -/
def chordDirection : Fin 4 → ℤ × ℤ × ℤ :=
  ![(2, 0, 0), (1, -1, 2), (1, -1, 2), (0, -2, 0)]

/-- The value of a row of the table along a chord. -/
def chordValue (k : Fin 9) (back : Bool) (t : ℕ) (j : Fin 4) : ℤ :=
  (planRow k back t).1 * (chordDirection j).1 + (planRow k back t).2.1 * (chordDirection j).2.1 +
    (planRow k back t).2.2 * (chordDirection j).2.2

/-- The side of the chord beside the leg in the screen after `t` of the shears, for `t` from one
to four. -/
def rowCross (k : Fin 9) (back : Bool) (t : ℕ) (j : Fin 4) : ℤ :=
  bif t % 2 == 1 then
    chordValue k back t j * planValue k back (t - 1) j -
      chordValue k back (t - 1) j * planValue k back t j
  else chordValue k back (t - 1) j * planValue k back t j -
    chordValue k back t j * planValue k back (t - 1) j

/-- The stages after the first at which the chord may change its side. -/
def turningStages : Fin 9 → Fin 4 → List ℕ :=
  let none : Fin 4 → List ℕ := ![[], [], [], []]
  ![![[2], [2], [2], [2]], ![[2, 3], [1], [2], [2, 3]], none, none, none, none, none, none, none]

/-- The side does not vanish at the last state. -/
theorem rowCross_last_ne_zero : ∀ (k : Fin 9) (back : Bool) (j : Fin 4),
    rowCross k back 4 j ≠ 0 := by
  decide +kernel

/-- **The side changes only at the tabled stages.** -/
theorem rowCross_keeps : ∀ (k : Fin 9) (back : Bool) (t : Fin 3) (j : Fin 4),
    0 < rowCross k back (t + 1) j * rowCross k back (t + 2) j ∨
      (t : ℕ) + 1 ∈ turningStages k j := by
  decide +kernel

/-- The value of the first row along the chord for one along the leg. -/
def startRatio : Fin 9 → Fin 4 → ℤ :=
  ![![-2, -2, 2, 2], ![-2, -2, 2, 2], ![2, 0, 0, -2], ![2, 0, 0, -2], ![2, 0, 0, -2],
    ![0, 2, -2, 0], ![2, 0, 0, -2], ![0, 2, -2, 0], ![2, 0, 0, -2]]

theorem chordValue_zero : ∀ (k : Fin 9) (back : Bool) (j : Fin 4),
    chordValue k back 0 j = startRatio k j * planValue k back 0 j := by
  decide +kernel

theorem dot3_realRow_chord (k : Fin 9) (back : Bool) (t : ℕ) (j : Fin 4) :
    dot3 (realRow k back t) (faceChord j) = chordValue k back t j := by
  fin_cases j <;>
    simp [dot3, realRow, chordValue, chordDirection, faceChord, vertex, firstVertex,
      lastVertex] <;> norm_num

theorem dot3_vertexForm_chord (a : Fin 4 → ℝ) (j : Fin 4) :
    dot3 (vertexForm a) (faceChord j) = a (firstVertex j) - a (lastVertex j) := by
  have h₁ := dot3_vertexForm_vertex a (firstVertex j)
  have h₂ := dot3_vertexForm_vertex a (lastVertex j)
  simp only [faceChord, dot3, Prod.fst_sub, Prod.snd_sub] at h₁ h₂ ⊢
  linarith

variable (X Y : ℝ × ℝ × ℝ) (k : Fin 9) (back : Bool) (j : Fin 4)

/-- The side of the chord at the start, the place across being read by `Y`. -/
def startCross : ℝ :=
  dot3 Y (faceChord j) * planValue k back 0 j - chordValue k back 0 j * dot3 Y (-vertex j)

/-- The depth `X` of the chord less the multiple of the leg with the same value of the row `t`. -/
def rowAlign (t : ℕ) : ℝ :=
  dot3 X (faceChord j) - chordValue k back t j / planValue k back t j * dot3 X (-vertex j)

/-- The depth of the chord less the multiple of the leg with the same place across. -/
def faceAlign : ℝ :=
  dot3 X (faceChord j) - dot3 Y (faceChord j) / dot3 Y (-vertex j) * dot3 X (-vertex j)

/-- **The start is towards the viewer**: at the first stage and on the face a change of side is. -/
def HasFrontStart : Prop :=
  (0 < startCross Y k back j * rowCross k back 1 j ∨ 0 < rowAlign X k back j 0) ∧
    (0 < startCross Y k back j * (planValue k back 0 j * dot3 Y (faceChord j)) ∨
      (0 < dot3 X (faceChord j) ∧ 0 < rowAlign X k back j 0) ∨ 0 < faceAlign X Y j)

/-- **The conditions on a leg**, the depth and the place across being read by `X` and `Y`: after
the first stage a change of side is towards the viewer; at the start either so is every one, or
there is one passage away from the viewer. -/
structure HasFramingRules : Prop where
  /-- The leg has a depth. -/
  depth_ne : dot3 X (-vertex j) ≠ 0
  /-- The leg has a place across. -/
  across_ne : dot3 Y (-vertex j) ≠ 0
  /-- The chord has a place across. -/
  chord_ne : dot3 Y (faceChord j) ≠ 0
  /-- The normal of the coupon points to the viewer. -/
  normal_pos : 0 < dot3 X (1, -1, 0)
  /-- The stages after the first. -/
  later : ∀ t : ℕ, 1 ≤ t → t < 4 →
    0 < rowCross k back t j * rowCross k back (t + 1) j ∨ 0 < rowAlign X k back j t
  /-- The first stage and the face. -/
  start : HasFrontStart X Y k back j ∨
    (rowAlign X k back j 0 < 0 ∧
      0 < (rowCross k back 1 j : ℝ) * (planValue k back 0 j * dot3 Y (faceChord j)) ∧
      faceAlign X Y j < 0)

variable {X Y k back j}

theorem rowAlign_zero : rowAlign X k back j 0 =
    dot3 X (faceChord j) - startRatio k j * dot3 X (-vertex j) := by
  rw [rowAlign, chordValue_zero, Int.cast_mul,
    mul_div_cancel_right₀ _ (Int.cast_ne_zero.2 (planValue_ne_zero k back 0 j))]

theorem HasFramingRules.of_front (h₁ : dot3 X (-vertex j) ≠ 0) (h₂ : dot3 Y (-vertex j) ≠ 0)
    (h₃ : dot3 Y (faceChord j) ≠ 0) (h₄ : 0 < dot3 X (1, -1, 0))
    (h₅ : ∀ t ∈ turningStages k j, 0 < rowAlign X k back j t)
    (h₆ : 0 < dot3 X (faceChord j)) (h₇ : 0 < rowAlign X k back j 0) :
    HasFramingRules X Y k back j :=
  ⟨h₁, h₂, h₃, h₄, fun t ht ht' => by
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    exact (rowCross_keeps k back ⟨s, by omega⟩ j).imp (fun h => h) (h₅ _),
    Or.inl ⟨Or.inr h₇, Or.inr (Or.inl ⟨h₆, h₇⟩)⟩⟩

/-! ### The flips of a crossing -/

section Window

variable {n : ℕ} (i : Fin (n - 1)) (k : Fin 9) (back : Bool) (j : Fin 4)

/-- The sign of the place across of a chord. -/
def chordAcross : Fin 9 → Fin 4 → ℝ :=
  ![![-1, -1, -1, -1], ![-1, -1, -1, -1], ![-1, -1, -1, 1], ![1, -1, -1, -1], ![-1, 1, 1, -1],
    ![-1, -1, -1, 1], ![-1, -1, -1, 1], ![1, -1, -1, -1], ![1, -1, -1, -1]]

theorem normal_window_pos : 0 < dot3 (depthForm (windowCorner i k)) (1, -1, 0) := by
  obtain ⟨ρ, hρ₁, hρ₂, hζ⟩ := exists_flipDirection k
  obtain ⟨hl₀, hr₀⟩ := corners_im i
  have hH := (corners i).high_ge
  have hl₁ := (abs_le.1 (corners i).left_im).2
  have hr₁ := (abs_le.1 (corners i).right_im).1
  simp only [depthForm, dot3_vertexForm, windowCorner_eq, hζ]
  fin_cases k <;>
    simp [Fin.sum_univ_four, MoveBall.baryRate, DualModel.bary, Corners.place, lowFlip, slitDir,
      crossingMid] <;> linarith

theorem chord_window_pos :
    0 < chordAcross k j * dot3 (acrossForm (windowCorner i k)) (faceChord j) := by
  obtain ⟨ρ, hρ₁, hρ₂, hζ⟩ := exists_flipDirection k
  obtain ⟨hl₀, hr₀⟩ := corners_im i
  have hH := (corners i).high_ge
  have hl₁ := (abs_le.1 (corners i).left_im).2
  have hr₁ := (abs_le.1 (corners i).right_im).1
  have hm := abs_le.1 (corners i).axisAt_le
  have hl := (corners i).left_re
  have hl' := (corners i).left_re_ge
  have hr := (corners i).right_re
  have hr' := (corners i).right_re_le
  simp only [acrossForm, dot3_vertexForm_chord, windowCorner_eq, hζ]
  fin_cases k <;> fin_cases j <;>
    simp [chordAcross, firstVertex, lastVertex, Corners.place, lowFlip, slitDir, crossingMid] <;>
    linarith

theorem rowAlign_later_0 :
    ∀ t ∈ turningStages 0 j, 0 < rowAlign (depthForm (windowCorner i 0)) 0 back j t := by
  obtain ⟨ρ, hρ₁, hρ₂, hζ⟩ := exists_flipDirection 0
  obtain ⟨hl₀, hr₀⟩ := corners_im i
  have hH := (corners i).high_ge
  simp only [rowAlign, depthForm, dot3_vertexForm_neg, dot3_vertexForm_chord, windowCorner_eq, hζ]
  fin_cases j <;> cases back <;>
    simp [turningStages, planValue, chordValue, planRow, firstHeight, firstAcross, flipSign,
      planFlip, Flip.back, legDirection, chordDirection, firstVertex, lastVertex,
      Fin.sum_univ_four, Corners.place, lowFlip, slitDir, crossingMid] <;>
    linarith

theorem rowAlign_later_1 :
    ∀ t ∈ turningStages 1 j, 0 < rowAlign (depthForm (windowCorner i 1)) 1 back j t := by
  obtain ⟨ρ, hρ₁, hρ₂, hζ⟩ := exists_flipDirection 1
  obtain ⟨hl₀, hr₀⟩ := corners_im i
  have hH := (corners i).high_ge
  simp only [rowAlign, depthForm, dot3_vertexForm_neg, dot3_vertexForm_chord, windowCorner_eq, hζ]
  fin_cases j <;> cases back <;>
    simp [turningStages, planValue, chordValue, planRow, firstHeight, firstAcross, flipSign,
      planFlip, Flip.back, legDirection, chordDirection, firstVertex, lastVertex,
      Fin.sum_univ_four, Corners.place, lowFlip, slitDir, crossingMid] <;>
    (try constructor) <;> linarith

theorem rowAlign_later_pos :
    ∀ t ∈ turningStages k j, 0 < rowAlign (depthForm (windowCorner i k)) k back j t := by
  by_cases h₀ : k = 0
  · subst h₀; exact rowAlign_later_0 i back j
  by_cases h₁ : k = 1
  · subst h₁; exact rowAlign_later_1 i back j
  intro t ht
  have : ∀ (k : Fin 9) (j : Fin 4), k ≠ 0 → k ≠ 1 → turningStages k j = [] := by decide
  simp [this k j h₀ h₁] at ht

/-- The first two flips of a crossing have a leg that turns away, and four legs have the chord's
depth of either sign. -/
def specialLegs : List (Fin 9 × Fin 4) :=
  [(0, 0), (1, 3), (2, 3), (3, 0), (5, 3), (7, 0)]

theorem chord_depth_pos (h : (k, j) ∉ specialLegs) :
    0 < dot3 (depthForm (windowCorner i k)) (faceChord j) := by
  obtain ⟨ρ, hρ₁, hρ₂, hζ⟩ := exists_flipDirection k
  obtain ⟨hl₀, hr₀⟩ := corners_im i
  have hH := (corners i).high_ge
  have hl₁ := (abs_le.1 (corners i).left_im).2
  have hr₁ := (abs_le.1 (corners i).right_im).1
  simp only [depthForm, dot3_vertexForm_chord, windowCorner_eq, hζ]
  fin_cases k <;> fin_cases j <;>
    first
      | exact absurd (by decide) h
      | (simp [firstVertex, lastVertex, Corners.place, lowFlip, slitDir, crossingMid] <;>
          linarith)

theorem rowAlign_start_pos (h : (k, j) ∉ specialLegs) :
    0 < rowAlign (depthForm (windowCorner i k)) k back j 0 := by
  obtain ⟨ρ, hρ₁, hρ₂, hζ⟩ := exists_flipDirection k
  obtain ⟨hl₀, hr₀⟩ := corners_im i
  have hH := (corners i).high_ge
  have hl₁ := (abs_le.1 (corners i).left_im).2
  have hr₁ := (abs_le.1 (corners i).right_im).1
  rw [rowAlign_zero]
  simp only [depthForm, dot3_vertexForm_neg, dot3_vertexForm_chord, windowCorner_eq, hζ]
  fin_cases k <;> fin_cases j <;>
    first
      | exact absurd (by decide) h
      | (simp [startRatio, firstVertex, lastVertex, Fin.sum_univ_four, Corners.place, lowFlip,
          slitDir, crossingMid]
         linarith)

/-- Before and after, that leg has its chord on one side. -/
theorem side_low_zero :
    0 < (rowCross 0 back 1 0 : ℝ) *
      (planValue 0 back 0 0 * dot3 (acrossForm (windowCorner i 0)) (faceChord 0)) := by
  have hc := chord_window_pos i 0 0
  cases back <;>
    simp [rowCross, chordAcross, planValue, chordValue, planRow, startHeight, firstAcross,
      flipSign, planFlip, Flip.back, legDirection, chordDirection] at hc ⊢ <;>
    linarith

/-- The first flip turns the leg from the middle away from the viewer. -/
theorem away_low_zero : rowAlign (depthForm (windowCorner i 0)) 0 back 0 0 < 0 ∧
      faceAlign (depthForm (windowCorner i 0))
      (acrossForm (windowCorner i 0)) 0 < 0 := by
  obtain ⟨ρ, hρ₁, hρ₂, hζ⟩ := exists_flipDirection 0
  obtain ⟨hl₀, hr₀⟩ := corners_im i
  have hH := (corners i).high_ge
  have hl₁ := (abs_le.1 (corners i).left_im).2
  have hr₁ := (abs_le.1 (corners i).right_im).1
  have hm := abs_le.1 (corners i).axisAt_le
  have hl := (corners i).left_re
  have hl' := (corners i).left_re_ge
  have hr := (corners i).right_re
  have hr' := (corners i).right_re_le
  have ha := across_leg_pos i 0 0
  have hc := chord_window_pos i 0 0
  refine ⟨?_, ?_⟩
  · cases back <;>
      simp [rowAlign, planValue, chordValue, planRow, startHeight, legDirection, chordDirection,
      depthForm, dot3_vertexForm_neg, dot3_vertexForm_chord, windowCorner_eq, hζ,
      firstVertex, lastVertex, Fin.sum_univ_four, Corners.place, lowFlip, slitDir,
          crossingMid] <;> linarith
  · simp [faceAlign, startAcross, chordAcross, depthForm, acrossForm, dot3_vertexForm_neg,
      dot3_vertexForm_chord, windowCorner_eq, hζ,
      firstVertex, lastVertex, Fin.sum_univ_four, Corners.place, lowFlip, slitDir,
          crossingMid] at ha hc ⊢
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
    linarith

/-- Before and after, that leg has its chord on one side. -/
theorem side_low_one :
    0 < (rowCross 1 back 1 3 : ℝ) *
      (planValue 1 back 0 3 * dot3 (acrossForm (windowCorner i 1)) (faceChord 3)) := by
  have hc := chord_window_pos i 1 3
  cases back <;>
    simp [rowCross, chordAcross, planValue, chordValue, planRow, startHeight, firstAcross,
      flipSign, planFlip, Flip.back, legDirection, chordDirection] at hc ⊢ <;>
    linarith

/-- The second flip turns the leg from the middle away from the viewer. -/
theorem away_low_one : rowAlign (depthForm (windowCorner i 1)) 1 back 3 0 < 0 ∧
      faceAlign (depthForm (windowCorner i 1))
      (acrossForm (windowCorner i 1)) 3 < 0 := by
  obtain ⟨ρ, hρ₁, hρ₂, hζ⟩ := exists_flipDirection 1
  obtain ⟨hl₀, hr₀⟩ := corners_im i
  have hH := (corners i).high_ge
  have hl₁ := (abs_le.1 (corners i).left_im).2
  have hr₁ := (abs_le.1 (corners i).right_im).1
  have hm := abs_le.1 (corners i).axisAt_le
  have hl := (corners i).left_re
  have hl' := (corners i).left_re_ge
  have hr := (corners i).right_re
  have hr' := (corners i).right_re_le
  have ha := across_leg_pos i 1 3
  have hc := chord_window_pos i 1 3
  refine ⟨?_, ?_⟩
  · cases back <;>
      simp [rowAlign, planValue, chordValue, planRow, startHeight, legDirection, chordDirection,
      depthForm, dot3_vertexForm_neg, dot3_vertexForm_chord, windowCorner_eq, hζ,
      firstVertex, lastVertex, Fin.sum_univ_four, Corners.place, lowFlip, slitDir,
          crossingMid] <;> linarith
  · simp [faceAlign, startAcross, chordAcross, depthForm, acrossForm, dot3_vertexForm_neg,
      dot3_vertexForm_chord, windowCorner_eq, hζ,
      firstVertex, lastVertex, Fin.sum_univ_four, Corners.place, lowFlip, slitDir,
          crossingMid] at ha hc ⊢
    rw [div_mul_eq_mul_div, lt_div_iff_of_neg (by linarith)]
    linarith

/-- The chord of this leg of the third flip is towards the viewer where it changes side. -/
theorem toward_low_two : 0 < rowAlign (depthForm (windowCorner i 2)) 2 back 3 0 ∧
      0 < faceAlign (depthForm (windowCorner i 2))
      (acrossForm (windowCorner i 2)) 3 := by
  obtain ⟨ρ, hρ₁, hρ₂, hζ⟩ := exists_flipDirection 2
  obtain ⟨hl₀, hr₀⟩ := corners_im i
  have hH := (corners i).high_ge
  have hl₁ := (abs_le.1 (corners i).left_im).2
  have hr₁ := (abs_le.1 (corners i).right_im).1
  have hm := abs_le.1 (corners i).axisAt_le
  have hl := (corners i).left_re
  have hl' := (corners i).left_re_ge
  have hr := (corners i).right_re
  have hr' := (corners i).right_re_le
  have ha := across_leg_pos i 2 3
  have hc := chord_window_pos i 2 3
  refine ⟨?_, ?_⟩
  · cases back <;>
      simp [rowAlign, planValue, chordValue, planRow, startHeight, legDirection, chordDirection,
      depthForm, dot3_vertexForm_neg, dot3_vertexForm_chord, windowCorner_eq, hζ,
      firstVertex, lastVertex, Fin.sum_univ_four, Corners.place, lowFlip, slitDir,
          crossingMid] <;> linarith
  · simp [faceAlign, startAcross, chordAcross, depthForm, acrossForm, dot3_vertexForm_neg,
      dot3_vertexForm_chord, windowCorner_eq, hζ,
      firstVertex, lastVertex, Fin.sum_univ_four, Corners.place, lowFlip, slitDir,
          crossingMid] at ha hc ⊢
    rw [div_mul_eq_mul_div, div_lt_iff_of_neg (by linarith)]
    exact (mul_neg_of_pos_of_neg (by linarith) (by linarith)).trans
      (mul_pos (by linarith) (by linarith))

/-- The chord of this leg of the fourth flip is towards the viewer where it changes side. -/
theorem toward_low_three : 0 < rowAlign (depthForm (windowCorner i 3)) 3 back 0 0 ∧
      0 < faceAlign (depthForm (windowCorner i 3))
      (acrossForm (windowCorner i 3)) 0 := by
  obtain ⟨ρ, hρ₁, hρ₂, hζ⟩ := exists_flipDirection 3
  obtain ⟨hl₀, hr₀⟩ := corners_im i
  have hH := (corners i).high_ge
  have hl₁ := (abs_le.1 (corners i).left_im).2
  have hr₁ := (abs_le.1 (corners i).right_im).1
  have hm := abs_le.1 (corners i).axisAt_le
  have hl := (corners i).left_re
  have hl' := (corners i).left_re_ge
  have hr := (corners i).right_re
  have hr' := (corners i).right_re_le
  have ha := across_leg_pos i 3 0
  have hc := chord_window_pos i 3 0
  refine ⟨?_, ?_⟩
  · cases back <;>
      simp [rowAlign, planValue, chordValue, planRow, startHeight, legDirection, chordDirection,
      depthForm, dot3_vertexForm_neg, dot3_vertexForm_chord, windowCorner_eq, hζ,
      firstVertex, lastVertex, Fin.sum_univ_four, Corners.place, lowFlip, slitDir,
          crossingMid] <;> linarith
  · simp [faceAlign, startAcross, chordAcross, depthForm, acrossForm, dot3_vertexForm_neg,
      dot3_vertexForm_chord, windowCorner_eq, hζ,
      firstVertex, lastVertex, Fin.sum_univ_four, Corners.place, lowFlip, slitDir,
          crossingMid] at ha hc ⊢
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    exact (mul_neg_of_pos_of_neg (by linarith) (by linarith)).trans
      (mul_pos (by linarith) (by linarith))

/-- The chord of this leg of the sixth flip keeps its side at the start. -/
theorem sameSide_low_five :
    0 < startCross (acrossForm (windowCorner i 5)) 5 back 3 * rowCross 5 back 1 3 ∧
      0 < startCross (acrossForm (windowCorner i 5)) 5 back 3 *
        (planValue 5 back 0 3 * dot3 (acrossForm (windowCorner i 5)) (faceChord 3)) := by
  obtain ⟨ρ, hρ₁, hρ₂, hζ⟩ := exists_flipDirection 5
  obtain ⟨hl₀, hr₀⟩ := corners_im i
  have hH := (corners i).high_ge
  have hl₁ := (abs_le.1 (corners i).left_im).2
  have hr₁ := (abs_le.1 (corners i).right_im).1
  have hm := abs_le.1 (corners i).axisAt_le
  have hl := (corners i).left_re
  have hl' := (corners i).left_re_ge
  have hr := (corners i).right_re
  have hr' := (corners i).right_re_le
  have ha := across_leg_pos i 5 3
  have hc := chord_window_pos i 5 3
  cases back <;>
    simp [startCross, rowCross, chordAcross, startAcross, planValue, chordValue, planRow,
      startHeight, firstAcross, flipSign, planFlip, Flip.back, legDirection, chordDirection,
      acrossForm, dot3_vertexForm_neg, dot3_vertexForm_chord, windowCorner_eq, hζ,
      firstVertex, lastVertex, Fin.sum_univ_four, Corners.place, lowFlip, slitDir,
          crossingMid] at ha hc ⊢ <;>
    constructor <;> nlinarith

/-- The chord of this leg of the eighth flip keeps its side at the start. -/
theorem sameSide_low_seven :
    0 < startCross (acrossForm (windowCorner i 7)) 7 back 0 * rowCross 7 back 1 0 ∧
      0 < startCross (acrossForm (windowCorner i 7)) 7 back 0 *
        (planValue 7 back 0 0 * dot3 (acrossForm (windowCorner i 7)) (faceChord 0)) := by
  obtain ⟨ρ, hρ₁, hρ₂, hζ⟩ := exists_flipDirection 7
  obtain ⟨hl₀, hr₀⟩ := corners_im i
  have hH := (corners i).high_ge
  have hl₁ := (abs_le.1 (corners i).left_im).2
  have hr₁ := (abs_le.1 (corners i).right_im).1
  have hm := abs_le.1 (corners i).axisAt_le
  have hl := (corners i).left_re
  have hl' := (corners i).left_re_ge
  have hr := (corners i).right_re
  have hr' := (corners i).right_re_le
  have ha := across_leg_pos i 7 0
  have hc := chord_window_pos i 7 0
  cases back <;>
    simp [startCross, rowCross, chordAcross, startAcross, planValue, chordValue, planRow,
      startHeight, firstAcross, flipSign, planFlip, Flip.back, legDirection, chordDirection,
      acrossForm, dot3_vertexForm_neg, dot3_vertexForm_chord, windowCorner_eq, hζ,
      firstVertex, lastVertex, Fin.sum_univ_four, Corners.place, lowFlip, slitDir,
          crossingMid] at ha hc ⊢ <;>
    constructor <;> nlinarith

/-- **Only two legs of a crossing may start away from the viewer.** -/
theorem hasFrontStart_window (h : (k, j) ≠ (0, 0) ∧ (k, j) ≠ (1, 3)) :
    HasFrontStart (depthForm (windowCorner i k)) (acrossForm (windowCorner i k)) k back j := by
  by_cases hs : (k, j) ∈ specialLegs
  · simp only [specialLegs, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff] at hs
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl h.1
    · exact absurd rfl h.2
    · exact ⟨Or.inr (toward_low_two i back).1, Or.inr (Or.inr (toward_low_two i back).2)⟩
    · exact ⟨Or.inr (toward_low_three i back).1, Or.inr (Or.inr (toward_low_three i back).2)⟩
    · exact ⟨Or.inl (sameSide_low_five i back).1, Or.inl (sameSide_low_five i back).2⟩
    · exact ⟨Or.inl (sameSide_low_seven i back).1, Or.inl (sameSide_low_seven i back).2⟩
  · exact ⟨Or.inr (rowAlign_start_pos i k back j hs),
      Or.inr (Or.inl ⟨chord_depth_pos i k j hs, rowAlign_start_pos i k back j hs⟩)⟩

/-- **Every flip of a crossing meets the conditions.** -/
theorem hasFramingRules_window :
    HasFramingRules (depthForm (windowCorner i k)) (acrossForm (windowCorner i k)) k back j := by
  have d₀ := right_ne_zero_of_mul (depth_leg_pos i k j).ne'
  have a₀ := right_ne_zero_of_mul (across_leg_pos i k j).ne'
  have c₀ := right_ne_zero_of_mul (chord_window_pos i k j).ne'
  have hn := normal_window_pos i k
  have hl := rowAlign_later_pos i k back j
  by_cases h : (k, j) ∈ specialLegs
  · have hlater : ∀ t, 1 ≤ t → t < 4 →
        0 < rowCross k back t j * rowCross k back (t + 1) j ∨
          0 < rowAlign (depthForm (windowCorner i k)) k back j t := fun t ht ht' => by
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      exact (rowCross_keeps k back ⟨s, by omega⟩ j).imp (fun h => h) (hl _)
    refine ⟨d₀, a₀, c₀, hn, hlater, ?_⟩
    simp only [specialLegs, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨(away_low_zero i back).1, side_low_zero i back, (away_low_zero i back).2⟩
    · exact Or.inr ⟨(away_low_one i back).1, side_low_one i back, (away_low_one i back).2⟩
    all_goals exact Or.inl (hasFrontStart_window i _ back _ (by decide))
  · exact HasFramingRules.of_front d₀ a₀ c₀ hn hl (chord_depth_pos i k j h)
      (rowAlign_start_pos i k back j h)

end Window

/-! ### The flips at rest -/

section Rest

variable {n : ℕ} (s : RestKind n) (back : Bool) (j : Fin 4)

/-- The sign of the place across of a chord at rest. -/
def RestKind.chordAcross : {n : ℕ} → RestKind n → Fin 4 → ℝ
  | _, .cornerLeft _ => ![-1, -1, -1, -1]
  | _, .cornerRight _ => ![-1, -1, -1, -1]
  | _, .middle => ![-1, -1, -1, -1]
  | _, .lowRight => ![1, -1, -1, -1]
  | _, .highLeft => ![-1, -1, -1, 1]
  | _, .sideLeft => ![-1, -1, -1, -1]
  | _, .lowLeft => ![-1, -1, -1, -1]
  | _, .sideRight => ![-1, -1, -1, -1]
  | _, .highRight => ![-1, -1, -1, -1]

theorem chord_rest_pos :
    0 < s.chordAcross j * dot3 (acrossForm (restCorner s)) (faceChord j) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  simp only [acrossForm, dot3_vertexForm_chord]
  cases s with
  | cornerLeft =>
    obtain ⟨hi, hhi, hlo⟩ := Stages.gapRight_mem (c := slots n) (0 : Fin (n + 1)) fun _ => rfl
    rw [abs_le] at hi
    fin_cases j <;> simp [restCorner, RestKind.chordAcross, RestKind.flip, Stages.cornerLeft,
      Stages.quadFlip, position, peak, mid, halfWide, firstVertex, lastVertex] at hi hhi hlo ⊢ <;>
      linarith
  | cornerRight =>
    obtain ⟨hi, hlo, hhi⟩ := Stages.gapLeft_mem (c := slots n) (Fin.last n) fun _ => rfl
    rw [abs_le] at hi
    fin_cases j <;> simp [restCorner, RestKind.chordAcross, RestKind.flip, Stages.cornerRight,
      Stages.quadFlip, position, peak, mid, halfWide, firstVertex, lastVertex] at hi hhi hlo ⊢ <;>
      linarith
  | middle =>
    fin_cases j <;> simp [restCorner, RestKind.chordAcross, RestKind.flip, Stages.middleFlip,
      Stages.quadFlip, position, peak, mid, halfWide, firstVertex, lastVertex] <;> norm_num
  | _ =>
    fin_cases j <;> simp [restCorner, RestKind.chordAcross, RestKind.flip, Stages.lowRightFlip,
      Stages.highLeftFlip, Stages.sideLeftFlip, Stages.lowLeftFlip, Stages.sideRightFlip,
      Stages.highRightFlip, Stages.quadFlip, Stages.position_slots_one, firstVertex,
      lastVertex] <;> norm_num

theorem normal_rest_pos : 0 < dot3 (depthForm (restCorner s)) (1, -1, 0) := by
  have h := restCorner_im_lt s
  simp only [depthForm, dot3_vertexForm]
  simp [Fin.sum_univ_four, MoveBall.baryRate, DualModel.bary]
  linarith

theorem chord_depth_rest_pos : 0 < dot3 (depthForm (restCorner s)) (faceChord j) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  simp only [depthForm, dot3_vertexForm_chord]
  cases s with
  | cornerLeft =>
    have h := abs_le.1 (Stages.gapRight_mem (c := slots n) (0 : Fin (n + 1)) fun _ => rfl).1
    fin_cases j <;> simp [restCorner, RestKind.flip, Stages.cornerLeft, Stages.quadFlip, position,
      peak, firstVertex, lastVertex] at h ⊢ <;> linarith
  | cornerRight =>
    have h := abs_le.1 (Stages.gapLeft_mem (c := slots n) (Fin.last n) fun _ => rfl).1
    fin_cases j <;> simp [restCorner, RestKind.flip, Stages.cornerRight, Stages.quadFlip, position,
      peak, firstVertex, lastVertex] at h ⊢ <;> linarith
  | middle =>
    fin_cases j <;> simp [restCorner, RestKind.flip, Stages.middleFlip, Stages.quadFlip, position,
      peak, firstVertex, lastVertex] <;> norm_num
  | _ =>
    fin_cases j <;> simp [restCorner, RestKind.flip, Stages.lowRightFlip, Stages.highLeftFlip,
      Stages.sideLeftFlip, Stages.lowLeftFlip, Stages.sideRightFlip, Stages.highRightFlip,
      Stages.quadFlip, Stages.position_slots_one, firstVertex, lastVertex] <;> norm_num

theorem rowAlign_rest_pos :
    0 < rowAlign (depthForm (restCorner s)) s.planIndex (s.planBack back) j 0 := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [rowAlign_zero]
  simp only [depthForm, dot3_vertexForm_neg, dot3_vertexForm_chord]
  cases s with
  | cornerLeft =>
    have h := abs_le.1 (Stages.gapRight_mem (c := slots n) (0 : Fin (n + 1)) fun _ => rfl).1
    fin_cases j <;> simp [restCorner, RestKind.planIndex, startRatio, RestKind.flip,
      Stages.cornerLeft, Stages.quadFlip, position, peak, Fin.sum_univ_four, firstVertex,
      lastVertex] at h ⊢ <;> linarith
  | cornerRight =>
    have h := abs_le.1 (Stages.gapLeft_mem (c := slots n) (Fin.last n) fun _ => rfl).1
    fin_cases j <;> simp [restCorner, RestKind.planIndex, startRatio, RestKind.flip,
      Stages.cornerRight, Stages.quadFlip, position, peak, Fin.sum_univ_four, firstVertex,
      lastVertex] at h ⊢ <;> linarith
  | middle =>
    fin_cases j <;> simp [restCorner, RestKind.planIndex, startRatio, RestKind.flip,
      Stages.middleFlip, Stages.quadFlip, position, peak, Fin.sum_univ_four, firstVertex,
      lastVertex] <;> norm_num
  | _ =>
    fin_cases j <;> simp [restCorner, RestKind.planIndex, startRatio, RestKind.flip,
      Stages.lowRightFlip, Stages.highLeftFlip, Stages.sideLeftFlip, Stages.lowLeftFlip,
      Stages.sideRightFlip, Stages.highRightFlip, Stages.quadFlip, Stages.position_slots_one,
      Fin.sum_univ_four, firstVertex, lastVertex] <;> norm_num

/-- **At rest every leg starts towards the viewer.** -/
theorem hasFrontStart_rest :
    HasFrontStart (depthForm (restCorner s)) (acrossForm (restCorner s)) s.planIndex
      (s.planBack back) j :=
  ⟨Or.inr (rowAlign_rest_pos s back j),
    Or.inr (Or.inl ⟨chord_depth_rest_pos s j, rowAlign_rest_pos s back j⟩)⟩

/-- **Every flip at rest meets the conditions.** -/
theorem hasFramingRules_rest :
    HasFramingRules (depthForm (restCorner s)) (acrossForm (restCorner s)) s.planIndex
      (s.planBack back) j := by
  refine HasFramingRules.of_front (right_ne_zero_of_mul (depth_rest_pos s j).ne')
    (right_ne_zero_of_mul (across_rest_pos s j).ne') (right_ne_zero_of_mul (chord_rest_pos s j).ne')
    (normal_rest_pos s) (fun t ht => ?_) (chord_depth_rest_pos s j) (rowAlign_rest_pos s back j)
  have : ∀ (k : Fin 9) (j : Fin 4), k ≠ 0 → k ≠ 1 → turningStages k j = [] := by decide
  rw [this _ j (by cases s <;> simp [RestKind.planIndex])
    (by cases s <;> simp [RestKind.planIndex])] at ht
  exact absurd ht List.not_mem_nil

end Rest

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
