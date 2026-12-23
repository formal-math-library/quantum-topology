/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LaneBlocks

/-!
# The blocks of the strands at the excursions at rest

Every stage of the excursions at rest is the row after part of one of their ways out.  With the
slits at rest the flip of a corner leaves one new triangle at its extremity, outermost in its fan,
and one without extremity, outside all slots.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.exists_walk_staticFlips`: the stages at rest.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.across_cornerLeft`, `across_cornerRight`: the places of
  the new triangles.
-/

open Function Set

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

open Cell (centroid)
open Coordinates (slant slant_re)
open Model (Vertex position mid halfWide)

variable {n : ℕ}

/-- Across the screen the corners at rest. -/
theorem slant_corner (n : ℕ) :
    (slant (position (slots n) Vertex.leftDown)).re = -41 / 20 ∧
      (slant (position (slots n) Vertex.leftUp)).re = -39 / 20 ∧
      (slant (position (slots n) Vertex.rightDown)).re = (n : ℝ) + 19 / 20 ∧
      (slant (position (slots n) Vertex.rightUp)).re = (n : ℝ) + 21 / 20 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [slant_re, position, mid, halfWide] <;> ring

/-- **The flip of the left corner**: the new triangle at the bottom is leftmost in its fan, the
other one left of all slots. -/
theorem across_cornerLeft (n : ℕ) :
    (slant (centroid (slots n) ((cornerLeft n).upper false))).re < -1 / 2 ∧
      ∀ x : Index n, isUpperIndex x = false → x ≠ .inr (.inr false) →
        x ≠ .inr (.inl (0, false)) →
        (slant (centroid (slots n) ((cornerLeft n).upper true))).re <
          (slant (centroid (slots n) (rowTable n (number n x)))).re := by
  obtain ⟨hd, hu, -, -⟩ := slant_corner n
  have e₀ : ((cornerLeft n).upper false).1 = ![.leftDown, gapRight 0, .leftUp] := by
    funext l; fin_cases l <;> rfl
  have e₁ : ((cornerLeft n).upper true).1 = ![.bottom, .leftDown, gapRight 0] := by
    funext l; fin_cases l <;> rfl
  have hg : (slant (position (slots n) (gapRight 0))).re ≤ 19 / 20 := by
    rcases (slant_gap (0 : Fin (n + 1))).2 with ⟨h, e⟩ | ⟨-, e⟩
    · simp only [Fin.val_zero] at h
      subst h
      simp [e]
    · simp only [e, Fin.val_zero, Nat.cast_zero]
      linarith
  constructor
  · rw [Cell.slant_centroid_re, e₀]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  intro x hx hc h₀
  have hfan : fanPlace (.inr (.inl (0, false)) : Index n) < fanPlace x := by
    rcases x with ⟨k, b⟩ | ⟨g, b⟩ | b <;> cases b <;>
      simp [isUpperIndex, fanPlace, column] at hx hc h₀ ⊢
    exact Nat.pos_of_ne_zero fun h => h₀ (Fin.ext h)
  have hle := rowSides_le (y := x) (by rw [hx]; rfl) hfan
  have hlt := rowSides_lt x
  have hg' : (slant (position (slots n) (gapLeft 0))).re = -39 / 20 := by
    simp [gapLeft, hu]
  have hL := rowSides_lt (.inr (.inl (0, false)) : Index n)
  rw [show rowSides (.inr (.inl (0, false)) : Index n) = (gapLeft 0, gapRight 0) from rfl] at hle hL
  rw [slant_centroid_row, Cell.slant_centroid_re, e₁, hx]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    cond_false]
  linarith

/-- **The flip of the right corner**: the new triangle at the top is rightmost in its fan, the
other one right of all slots. -/
theorem across_cornerRight (n : ℕ) :
    (n : ℝ) - 1 / 2 < (slant (centroid (slots n) ((cornerRight n).upper true))).re ∧
      ∀ x : Index n, isUpperIndex x = true → x ≠ .inr (.inr true) →
        x ≠ .inr (.inl (Fin.last n, true)) →
        (slant (centroid (slots n) (rowTable n (number n x)))).re <
          (slant (centroid (slots n) ((cornerRight n).upper false))).re := by
  obtain ⟨-, -, hd, hu⟩ := slant_corner n
  have e₀ : ((cornerRight n).upper false).1 = ![gapLeft (Fin.last n), .rightUp, .top] := by
    funext l; fin_cases l <;> rfl
  have e₁ : ((cornerRight n).upper true).1 = ![.rightDown, gapLeft (Fin.last n), .rightUp] := by
    funext l; fin_cases l <;> rfl
  have hg : (n : ℝ) - 39 / 20 ≤ (slant (position (slots n) (gapLeft (Fin.last n)))).re := by
    rcases (slant_gap (Fin.last n)).1 with ⟨h, e⟩ | ⟨-, e⟩
    · simp only [Fin.val_last] at h
      rw [e, h]
      norm_num
    · simp only [e, Fin.val_last]
      linarith
  constructor
  · rw [Cell.slant_centroid_re, e₁]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  intro x hx hc h₀
  have hfan : fanPlace x < fanPlace (.inr (.inl (Fin.last n, true)) : Index n) := by
    rcases x with ⟨k, b⟩ | ⟨g, b⟩ | b <;> cases b <;>
      simp [isUpperIndex, fanPlace, column, Fin.ext_iff] at hx hc h₀ ⊢ <;> omega
  have hle := rowSides_le (x := x) (by rw [hx]; rfl) hfan
  have hlt := rowSides_lt x
  have hL := rowSides_lt (.inr (.inl (Fin.last n, true)) : Index n)
  have hr : (slant (position (slots n) (gapRight (Fin.last n)))).re = (n : ℝ) + 19 / 20 := by
    rw [gapRight_last, hd]
  rw [show rowSides (.inr (.inl (Fin.last n, true)) : Index n) =
    (gapLeft (Fin.last n), gapRight (Fin.last n)) from rfl] at hle hL
  rw [slant_centroid_row, Cell.slant_centroid_re, e₀, hx]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    cond_true]
  linarith

/-- A way out and back passes only stages of the way out. -/
theorem exists_take_there_and_back {c : ℝ → Fin n → ℂ} {a : ℝ} {N : ℕ} :
    ∀ {l : List (Flip (Vertex n) N)} {T : Fin N → Ordered (Vertex n)}, Runs c a T l a → ∀ j,
      ∃ m ≤ l.length, after T ((l ++ l.reverse.map Flip.back).take j) = after T (l.take m)
  | [], _, _, j => ⟨0, le_rfl, by simp⟩
  | f :: l, T, h, 0 => ⟨0, Nat.zero_le _, by simp⟩
  | f :: l, T, h, j + 1 => by
    have hrev := h.reverse.2
    cases h with
    | flip hab hst hf hl =>
      rename_i x
      obtain rfl : x = a := le_antisymm hl.le hab
      by_cases hj : j ≤ 2 * l.length
      · obtain ⟨m, hm, e⟩ := exists_take_there_and_back hl j
        refine ⟨m + 1, Nat.succ_le_succ hm, ?_⟩
        rw [List.cons_append, List.take_succ_cons, after_cons, List.take_succ_cons, after_cons,
          List.reverse_cons, List.map_append, ← List.append_assoc, List.take_append_of_le_length]
        · exact e
        · simp
          omega
      · refine ⟨0, Nat.zero_le _, ?_⟩
        rw [List.take_of_length_le (by simp; omega), after_append, hrev, List.take_zero, after_nil]

/-- **The stages of the excursions at rest** are those of their ways out. -/
theorem exists_walk_staticFlips (n j : ℕ) :
    after (rowTable n) ((staticFlips n).take j) = rowTable n ∨
      ∃ E ∈ staticWalks n, ∃ m ≤ E.length,
        after (rowTable n) ((staticFlips n).take j) = after (rowTable n) (E.take m) := by
  suffices key : ∀ (L : List (List (Flip (Vertex n) (4 * (n + 1))))) (j : ℕ),
      (∀ E ∈ L, Runs (fun _ => slots n) 0 (rowTable n) E 0) →
        after (rowTable n) ((L.flatMap fun E => E ++ E.reverse.map Flip.back).take j) =
            rowTable n ∨
          ∃ E ∈ L, ∃ m ≤ E.length,
            after (rowTable n) ((L.flatMap fun E => E ++ E.reverse.map Flip.back).take j) =
              after (rowTable n) (E.take m) from
    key _ j (runs_staticWalks n)
  intro L
  induction L with
  | nil => simp
  | cons E L ih =>
    intro j hL
    rw [List.flatMap_cons, List.take_append, after_append]
    by_cases hj : j ≤ (E ++ E.reverse.map Flip.back).length
    · obtain ⟨m, hm, e⟩ := exists_take_there_and_back (hL E List.mem_cons_self) j
      exact Or.inr ⟨E, List.mem_cons_self, m, hm, by
        rw [Nat.sub_eq_zero_of_le hj, List.take_zero, after_nil, e]⟩
    · rw [List.take_of_length_le (le_of_not_ge hj), after_append,
        (hL E List.mem_cons_self).reverse.2]
      refine (ih _ fun E' hE' => hL E' (List.mem_cons_of_mem E hE')).imp_right ?_
      exact fun ⟨E', hE', h⟩ => ⟨E', List.mem_cons_of_mem E hE', h⟩

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

end
