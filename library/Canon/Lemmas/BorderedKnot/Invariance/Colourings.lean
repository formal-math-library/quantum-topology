/-
Counting colourings of the strands of a word of pieces.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Moves
import Canon.Lemmas.BorderedKnot.RowPairing
import Mathlib.Data.Fintype.BigOperators

/-!
# Colourings of the strands of a word of pieces

A colouring gives each point of each line one of two colours, the same along every strand.  For
colours given on the line below a word the number of colourings of the strands above doubles with
every closed circle.  The count is built piece by piece by an operator on functions of colours,
and each local move leaves the operator unchanged.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.colourCount`: the number of colourings above given colours.

## Main results

* `BorderedKnot.PieceMove.colourCount_eq`: local moves keep the number of colourings.
-/

namespace BorderedKnot

open Diagram

/-- The colours on the side of an extremum at `c` with its two ends: `a` and `b` at the ends, and
those of `χ` at the other points. -/
def fillEnds (c : ℕ) (a b : Bool) (χ : ℕ → Bool) (t : ℕ) : Bool :=
  if t = c then a else if t = c + 1 then b else χ (dropEnds c t)

/-- The number of colourings above the colours `χ` below a piece, from the numbers `g` for the
colours above it. -/
def Piece.colourStep : Piece → ((ℕ → Bool) → ℕ) → (ℕ → Bool) → ℕ
  | (.max, c, _), g => fun χ => if χ c = χ (c + 1) then g (χ ∘ shiftUp c) else 0
  | (.min, c, _), g => fun χ =>
      ∑ b : Bool, g (fillEnds c b b χ)
  | (.crossPos, c, _), g | (.crossNeg, c, _), g => fun χ => g (χ ∘ Equiv.swap c (c + 1))
  | (.id, _, _), g => g

/-- The number of colourings above the colours `χ` below a word, from the numbers `g` for the
colours above it. -/
def colourCount (w : List Piece) (g : (ℕ → Bool) → ℕ) : (ℕ → Bool) → ℕ :=
  w.foldl (fun h x => x.colourStep h) g

/-- The count below no pieces. -/
@[simp] theorem colourCount_nil (g : (ℕ → Bool) → ℕ) : colourCount [] g = g := rfl

/-- The count below one more piece. -/
@[simp] theorem colourCount_cons (x : Piece) (w : List Piece) (g : (ℕ → Bool) → ℕ) :
    colourCount (x :: w) g = colourCount w (x.colourStep g) := rfl

/-- The count below two words. -/
theorem colourCount_append (v w : List Piece) (g : (ℕ → Bool) → ℕ) :
    colourCount (v ++ w) g = colourCount w (colourCount v g) :=
  List.foldl_append

namespace Positions

variable {c d : ℕ} (χ : ℕ → Bool) (a b a' b' : Bool)

/-- Exchanges at a distance commute. -/
theorem swap_swap (h : c + 2 ≤ d) : (χ ∘ Equiv.swap d (d + 1)) ∘ Equiv.swap c (c + 1) =
    (χ ∘ Equiv.swap c (c + 1)) ∘ Equiv.swap d (d + 1) := by
      funext t
      simp only [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs <;> first | rfl | omega

/-- An exchange left of two new ends. -/
theorem shiftUp_swap (h : c + 2 ≤ d) : (χ ∘ shiftUp d) ∘ Equiv.swap c (c + 1) =
    (χ ∘ Equiv.swap c (c + 1)) ∘ shiftUp d := by
      funext t
      simp only [Function.comp_apply, shiftUp, Equiv.swap_apply_def]
      split_ifs <;> first | rfl | omega

/-- An exchange right of two new ends. -/
theorem swap_shiftUp (h : c + 2 ≤ d) : (χ ∘ Equiv.swap d (d + 1)) ∘ shiftUp c =
    (χ ∘ shiftUp c) ∘ Equiv.swap (d - 2) (d - 2 + 1) := by
      funext t
      simp only [Function.comp_apply, shiftUp, Equiv.swap_apply_def]
      split_ifs <;> first | rfl | omega | exact congrArg _ (by omega)

/-- Two pairs of ends at a distance. -/
theorem shiftUp_shiftUp (h : c + 2 ≤ d) :
    (χ ∘ shiftUp d) ∘ shiftUp c = (χ ∘ shiftUp c) ∘ shiftUp (d - 2) := by
      funext t
      simp only [Function.comp_apply, shiftUp]
      split_ifs <;> first | rfl | omega

/-- An exchange left of two filled ends. -/
theorem fillEnds_swap (h : c + 2 ≤ d) : fillEnds d a b χ ∘ Equiv.swap c (c + 1) =
    fillEnds d a b (χ ∘ Equiv.swap c (c + 1)) := by
      funext t
      simp only [Function.comp_apply, fillEnds, dropEnds, Equiv.swap_apply_def]
      split_ifs <;> first | rfl | omega

/-- An exchange right of two filled ends. -/
theorem swap_fillEnds (h : c ≤ d) : fillEnds c a b (χ ∘ Equiv.swap d (d + 1)) =
    fillEnds c a b χ ∘ Equiv.swap (d + 2) (d + 2 + 1) := by
      funext t
      simp only [Function.comp_apply, fillEnds, dropEnds, Equiv.swap_apply_def]
      split_ifs <;> first | rfl | omega

/-- Filled ends right of two new ones. -/
theorem fillEnds_shiftUp (h : c + 2 ≤ d) :
    fillEnds d a b χ ∘ shiftUp c = fillEnds (d - 2) a b (χ ∘ shiftUp c) := by
      funext t
      simp only [Function.comp_apply, fillEnds, shiftUp, dropEnds]
      split_ifs <;> first | rfl | omega | exact congrArg _ (by omega)

/-- Filled ends left of two new ones. -/
theorem shiftUp_fillEnds (h : c ≤ d) :
    fillEnds c a b (χ ∘ shiftUp d) = fillEnds c a b χ ∘ shiftUp (d + 2) := by
      funext t
      simp only [Function.comp_apply, fillEnds, shiftUp, dropEnds]
      split_ifs <;> first | rfl | omega | exact congrArg _ (by omega)

/-- Two pairs of filled ends at a distance. -/
theorem fillEnds_fillEnds (h : c ≤ d) :
    fillEnds c a b (fillEnds d a' b' χ) = fillEnds (d + 2) a' b' (fillEnds c a b χ) := by
  funext t
  simp only [fillEnds, dropEnds]
  split_ifs <;> first | rfl | omega

/-- Positions of pairs of ends at a distance. -/
theorem shiftUp_left (h : c + 2 ≤ d) :
    shiftUp d c = c ∧ shiftUp d (c + 1) = c + 1 ∧ shiftUp c (d - 2) = d ∧
      shiftUp c (d - 2 + 1) = d + 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold shiftUp <;> split_ifs <;> omega

/-- Points away from an exchange stay. -/
theorem swap_far (h : c + 2 ≤ d) :
    Equiv.swap c (c + 1) d = d ∧ Equiv.swap c (c + 1) (d + 1) = d + 1 ∧
      Equiv.swap d (d + 1) c = c ∧ Equiv.swap d (d + 1) (c + 1) = c + 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

/-- Filled ends leave the colours to their left. -/
theorem fillEnds_left (h : c + 2 ≤ d) :
    fillEnds d a b χ c = χ c ∧ fillEnds d a b χ (c + 1) = χ (c + 1) := by
  refine ⟨?_, ?_⟩ <;> simp only [fillEnds, dropEnds] <;> split_ifs <;> first | omega | rfl

/-- Filled ends move the colours to their right. -/
theorem fillEnds_right (h : c ≤ d) :
    fillEnds c a b χ (d + 2) = χ d ∧ fillEnds c a b χ (d + 2 + 1) = χ (d + 1) := by
  refine ⟨?_, ?_⟩ <;> simp only [fillEnds, dropEnds] <;> split_ifs <;>
    first | omega | exact congrArg χ (by omega)

end Positions

open Positions

/-- The step of a crossing does not depend on its kind. -/
@[simp] theorem colourStep_crossing (p : Bool) (c : ℕ) (g : (ℕ → Bool) → ℕ) :
    (Piece.crossing p c).colourStep g = fun χ => g (χ ∘ Equiv.swap c (c + 1)) := by
  cases p <;> rfl

/-- Two pieces at a distance commute on colourings. -/
theorem colourCount_commute (e e' : Elementary) (c d : ℕ) (u u' : Bool)
    (hd : c + e.ends false ≤ d) (he : e ≠ .id) (he' : e' ≠ .id) (g : (ℕ → Bool) → ℕ) :
    colourCount [(e, c, u), (e', d, u')] g =
      colourCount [(e', d + e.ends true - e.ends false, u'), (e, c, u)] g := by
  cases e <;> cases e' <;> simp [Elementary.ends] at he he' hd ⊢ <;> funext χ <;>
    simp only [Piece.colourStep, Fintype.sum_bool, Function.comp_apply]
  case max.max =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := shiftUp_left hd
    simp only [h₁, h₂, h₃, h₄, shiftUp_shiftUp χ hd]
    split_ifs <;> rfl
  case max.min =>
    simp only [(fillEnds_left χ _ _ hd).1, (fillEnds_left χ _ _ hd).2, fillEnds_shiftUp χ _ _ hd]
    split_ifs <;> simp
  case max.crossPos | max.crossNeg =>
    obtain ⟨-, -, h₁, h₂⟩ := swap_far hd
    simp only [h₁, h₂, swap_shiftUp χ hd]
  case min.max =>
    simp only [(fillEnds_right χ _ _ hd).1, (fillEnds_right χ _ _ hd).2, shiftUp_fillEnds χ _ _ hd]
    split_ifs <;> simp
  case min.min =>
    simp only [fillEnds_fillEnds χ _ _ _ _ hd]
    exact add_add_add_comm _ _ _ _
  case min.crossPos | min.crossNeg => simp only [swap_fillEnds χ _ _ hd]
  case crossPos.max | crossNeg.max =>
    obtain ⟨h₁, h₂, -, -⟩ := swap_far hd
    simp only [h₁, h₂, shiftUp_swap χ hd]
  case crossPos.min | crossNeg.min => simp only [fillEnds_swap χ _ _ hd]
  all_goals rw [swap_swap χ hd]

/-- A maximum and a minimum next to it cancel on colourings. -/
theorem colourCount_zig (c : ℕ) (u : Bool) (g : (ℕ → Bool) → ℕ) :
    colourCount [(.max, c + 1, u), (.min, c, false)] g = g := by
  funext χ
  have h₁ : ∀ b, fillEnds c b b χ (c + 1) = b := fun b => by simp [fillEnds]
  have h₂ : ∀ b, fillEnds c b b χ (c + 1 + 1) = χ c := fun b => by
    simp [fillEnds, dropEnds, show c + 1 + 1 ≠ c by omega, show ¬ c + 1 + 1 < c by omega]
  have h₃ : fillEnds c (χ c) (χ c) χ ∘ shiftUp (c + 1) = χ := by
    funext t
    simp only [Function.comp_apply, fillEnds, shiftUp, dropEnds]
    split_ifs <;> first | rfl | omega | exact congrArg _ (by omega)
  cases hc : χ c <;> rw [hc] at h₃ <;>
    simp [Piece.colourStep, h₁, h₂, h₃, hc]

/-- A maximum and a minimum next to it cancel on colourings, the other way round. -/
theorem colourCount_zag (c : ℕ) (u : Bool) (g : (ℕ → Bool) → ℕ) :
    colourCount [(.max, c, u), (.min, c + 1, false)] g = g := by
  funext χ
  have h₁ : ∀ b, fillEnds (c + 1) b b χ (c + 1) = b := fun b => if_pos rfl
  have h₂ : ∀ b, fillEnds (c + 1) b b χ c = χ c := fun b => by
    simp [fillEnds, dropEnds, show c ≠ c + 1 + 1 by omega]
  have h₃ : fillEnds (c + 1) (χ c) (χ c) χ ∘ shiftUp c = χ := by
    funext t
    simp only [Function.comp_apply, fillEnds, shiftUp, dropEnds]
    split_ifs <;> first | rfl | omega | exact congrArg _ (by omega)
  cases hc : χ c <;> rw [hc] at h₃ <;>
    simp [Piece.colourStep, h₁, h₂, h₃, hc]

/-- A local move keeps the number of colourings. -/
theorem PieceMove.colourCount_eq {x y : List Piece} (h : PieceMove x y)
    (g : (ℕ → Bool) → ℕ) : colourCount x g = colourCount y g := by
  cases h with
  | commute e e' c d u u' hd he he' => exact colourCount_commute e e' c d u u' hd he he' g
  | zig c u => simpa using colourCount_zig c u g
  | zag c u => simpa using colourCount_zag c u g
  | tridentMax p c u =>
    funext χ
    have h₁ : (χ ∘ Equiv.swap c (c + 1)) ∘ shiftUp (c + 1) =
        (χ ∘ Equiv.swap (c + 1) (c + 1 + 1)) ∘ shiftUp c := by
          funext t
          simp only [Function.comp_apply, shiftUp, Equiv.swap_apply_def]
          split_ifs <;> first | rfl | omega
    have h₂ : Equiv.swap c (c + 1) (c + 1 + 1) = c + 1 + 1 :=
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    have h₃ : Equiv.swap (c + 1) (c + 1 + 1) c = c :=
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    cases p <;> simp [Piece.colourStep, Piece.crossing, h₁, h₂, h₃]
  | tridentMin p c =>
    funext χ
    have h₁ : ∀ b, fillEnds (c + 1) b b χ ∘ Equiv.swap c (c + 1) =
        fillEnds c b b χ ∘ Equiv.swap (c + 1) (c + 1 + 1) := fun b => by
          funext t
          simp only [Function.comp_apply, fillEnds, dropEnds, Equiv.swap_apply_def]
          split_ifs <;> first | rfl | omega
    cases p <;> simp [Piece.colourStep, Piece.crossing, h₁]
  | curl p c u =>
    funext χ
    have h₁ : (χ ∘ Equiv.swap c (c + 1)) ∘ shiftUp c = χ ∘ shiftUp c := by
      funext t
      simp only [Function.comp_apply, shiftUp, Equiv.swap_apply_def]
      split_ifs <;> first | rfl | omega
    cases p <;> simp [Piece.colourStep, Piece.crossing, h₁, eq_comm (a := χ (c + 1))]
  | cancel p c =>
    funext χ
    simp [Function.comp_assoc, ← Equiv.coe_trans]
  | braid c =>
    funext χ
    simp only [colourCount_cons, colourCount_nil, colourStep_crossing]
    refine congrArg g (funext fun t => ?_)
    simp only [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> first | rfl | omega

end BorderedKnot
