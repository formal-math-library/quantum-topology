/-
The lines between the pieces of a word.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Moves

/-!
# Lines of a word of pieces

A word of pieces, read from the top down, takes a line of directions (upwards being `true`) to the
line below it, when every piece fits.  A word of a marked diagram takes the empty line to a line
of two opposite directions, and a chain of moves is only used through such words.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.Piece.nextLine`, `BorderedKnot.lineAfter`: the line below a piece, a word.
* `BorderedKnot.WindowEquiv`: a chain of local moves through words between two given lines.
* `BorderedKnot.IsMarkedWord`, `BorderedKnot.MarkedEquiv`: the same for words of marked diagrams.
-/

namespace BorderedKnot

open Diagram

/-- The line below a piece, if the piece fits on the line above it. -/
def Piece.nextLine : Piece → List Bool → Option (List Bool)
  | (.max, c, u), l =>
    if 1 ≤ c ∧ c ≤ l.length + 1 then some (l.take (c - 1) ++ u :: (!u) :: l.drop (c - 1)) else none
  | (.min, c, _), l =>
    match l.drop (c - 1) with
    | a :: b :: rest => if 1 ≤ c ∧ b = !a then some (l.take (c - 1) ++ rest) else none
    | _ => none
  | (.crossPos, c, _), l | (.crossNeg, c, _), l =>
    match l.drop (c - 1) with
    | a :: b :: rest => if 1 ≤ c then some (l.take (c - 1) ++ b :: a :: rest) else none
    | _ => none
  | (.id, _, _), _ => none

/-- The line below a word of pieces, if every piece fits. -/
def lineAfter (w : List Piece) (l : List Bool) : Option (List Bool) :=
  w.foldlM (fun m x => x.nextLine m) l

/-- The line below no pieces. -/
@[simp] theorem lineAfter_nil (l : List Bool) : lineAfter [] l = some l := rfl

/-- The line below one more piece. -/
theorem lineAfter_cons (x : Piece) (w : List Piece) (l : List Bool) :
    lineAfter (x :: w) l = (x.nextLine l).bind (lineAfter w) := by
  simp [lineAfter, List.foldlM_cons]
  rfl

/-- The line below two words. -/
theorem lineAfter_append (v w : List Piece) (l : List Bool) :
    lineAfter (v ++ w) l = (lineAfter v l).bind (lineAfter w) := by
  simp [lineAfter, List.foldlM_append]
  rfl

/-- A local move between words that both lead from the line `l` to the line `m`. -/
def WindowStep (l m : List Bool) (w w' : List Piece) : Prop :=
  lineAfter w l = some m ∧ lineAfter w' l = some m ∧
    ∃ before x y after, PieceMove x y ∧ w = before ++ x ++ after ∧ w' = before ++ y ++ after

/-- A chain of local moves through words that lead from the line `l` to the line `m`. -/
def WindowEquiv (l m : List Bool) : List Piece → List Piece → Prop :=
  Relation.EqvGen (WindowStep l m)

/-- A word of a marked diagram. -/
def IsMarkedWord (w : List Piece) : Prop :=
  ∃ a, lineAfter w [] = some [a, !a]

/-- A chain of moves through words of marked diagrams. -/
def MarkedEquiv : List Piece → List Piece → Prop :=
  Relation.EqvGen fun w w' => IsMarkedWord w ∧ IsMarkedWord w' ∧ WordMove w w'

/-- Chains of local moves may be read inside a larger word. -/
theorem WindowEquiv.inside {l₀ l m m₀ : List Bool} {w w' before after : List Piece}
    (hb : lineAfter before l₀ = some l) (ha : lineAfter after m = some m₀)
    (h : WindowEquiv l m w w') :
    WindowEquiv l₀ m₀ (before ++ w ++ after) (before ++ w' ++ after) := by
  induction h with
  | rel v v' hv =>
    obtain ⟨h1, h2, p, x, y, q, hxy, rfl, rfl⟩ := hv
    refine .rel _ _ ⟨?_, ?_, before ++ p, x, y, q ++ after, hxy, by simp, by simp⟩
    · rw [lineAfter_append, lineAfter_append, hb, Option.bind_some, h1, Option.bind_some, ha]
    · rw [lineAfter_append, lineAfter_append, hb, Option.bind_some, h2, Option.bind_some, ha]
  | refl v => exact .refl _
  | symm v v' _ ih => exact .symm _ _ ih
  | trans v v' v'' _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- A chain of local moves down to a line of two opposite directions is a chain of moves of
marked diagrams. -/
theorem WindowEquiv.markedEquiv {a : Bool} {w w' : List Piece}
    (h : WindowEquiv [] [a, !a] w w') : MarkedEquiv w w' := by
  induction h with
  | rel v v' hv =>
    obtain ⟨h1, h2, p, x, y, q, hxy, rfl, rfl⟩ := hv
    exact .rel _ _ ⟨⟨a, h1⟩, ⟨a, h2⟩, .inside hxy p q⟩
  | refl v => exact .refl _
  | symm v v' _ ih => exact .symm _ _ ih
  | trans v v' v'' _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- A crossing directly above the marked minimum turns it round. -/
theorem isMarkedWord_append_crossing {w : List Piece} (h : IsMarkedWord w) (p : Bool) :
    IsMarkedWord (w ++ [Piece.crossing p 1]) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨!a, ?_⟩
  rw [lineAfter_append, ha, Option.bind_some, Bool.not_not]
  cases p <;> cases a <;> rfl

end BorderedKnot
