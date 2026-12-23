/-
The moves between marked sliced diagrams of one knot, on the words of their pieces.
-/
import Canon.BorderedKnot.Complex
import Mathlib.Logic.Relation

/-!
# Moves of marked sliced diagrams

A marked sliced diagram is read as the word of its pieces above the marked minimum, each piece
with its position and, for a maximum, the direction of its left end.  The moves are the bridge
moves of Ozsváth and Szabó, the Reidemeister moves in their sliced form, and the change of the
direction of the marked minimum by a crossing directly above it.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.MarkedSlicedDiagram.partialProduct_eq_foldl_pieces`: the partial product is read
  off the word of pieces.
-/

namespace BorderedKnot

open Diagram

/-- A piece with its position and, for a maximum, whether its left end is upward. -/
abbrev Piece : Type := Elementary × ℕ × Bool

/-- A crossing of the given kind at `c`: `true` for the positive one. -/
def Piece.crossing (positive : Bool) (c : ℕ) : Piece :=
  (if positive then .crossPos else .crossNeg, c, false)

/-- The row of a piece on a line with `m` points, as far as the complex sees it. -/
def Piece.row (x : Piece) : List Elementary :=
  List.replicate (x.2.1 - 1) Elementary.id ++ [x.1]

/-- The directions below a piece, as far as the complex sees them. -/
def Piece.below (x : Piece) : List Bool :=
  List.replicate (x.2.1 - 1) false ++ [x.2.2]

/-- One more piece below a partial product. -/
noncomputable def PartialProduct.addPiece (A : PartialProduct) (x : Piece) : PartialProduct :=
  A.addRow x.row x.below

/-- The piece of a row with the directions below it. -/
def pieceOfRow (s : List Elementary) (below : List Bool) : Piece :=
  (pieceKind s, pieceIndex s,
    if pieceKind s = .max then below.getD (pieceIndex s - 1) false else false)

/-- The local moves on words of pieces, read from the top down. -/
inductive PieceMove : List Piece → List Piece → Prop
  /-- two pieces next to each other change their heights -/
  | commute (e e' : Elementary) (c d : ℕ) (u u' : Bool) (hd : c + e.ends false ≤ d)
      (he : e ≠ .id) (he' : e' ≠ .id) :
      PieceMove [(e, c, u), (e', d, u')] [(e', d + e.ends true - e.ends false, u'), (e, c, u)]
  /-- a maximum and a minimum to its left cancel -/
  | zig (c : ℕ) (u : Bool) : PieceMove [(.max, c + 1, u), (.min, c, false)] []
  /-- a maximum and a minimum to its right cancel -/
  | zag (c : ℕ) (u : Bool) : PieceMove [(.max, c, u), (.min, c + 1, false)] []
  /-- a crossing below a maximum passes to the other end -/
  | tridentMax (p : Bool) (c : ℕ) (u : Bool) :
      PieceMove [(.max, c + 1, u), Piece.crossing p c]
        [(.max, c, u), Piece.crossing (!p) (c + 1)]
  /-- a crossing above a minimum passes to the other end -/
  | tridentMin (p : Bool) (c : ℕ) :
      PieceMove [Piece.crossing p c, (.min, c + 1, false)]
        [Piece.crossing (!p) (c + 1), (.min, c, false)]
  /-- a curl at a maximum is taken away -/
  | curl (p : Bool) (c : ℕ) (u : Bool) :
      PieceMove [(.max, c, u), Piece.crossing p c] [(.max, c, !u)]
  /-- a crossing and the opposite one cancel -/
  | cancel (p : Bool) (c : ℕ) : PieceMove [Piece.crossing p c, Piece.crossing (!p) c] []
  /-- the braid relation -/
  | braid (c : ℕ) :
      PieceMove [Piece.crossing true c, Piece.crossing true (c + 1), Piece.crossing true c]
        [Piece.crossing true (c + 1), Piece.crossing true c, Piece.crossing true (c + 1)]

/-- A move somewhere in a word, or a crossing put directly above the marked minimum. -/
inductive WordMove : List Piece → List Piece → Prop
  /-- a local move in a word -/
  | inside {x y : List Piece} (h : PieceMove x y) (before after : List Piece) :
      WordMove (before ++ x ++ after) (before ++ y ++ after)
  /-- the marked minimum turns round -/
  | closing (p : Bool) (w : List Piece) : WordMove w (w ++ [Piece.crossing p 1])

namespace MarkedSlicedDiagram

variable (D : MarkedSlicedDiagram)

/-- The pieces above the marked minimum, from the top down. -/
def pieces : List Piece :=
  (D.word.dropLast.zip D.dir.tail).map fun r => pieceOfRow r.1 r.2

/-- The piece of the row of a piece. -/
theorem pieceKind_row {e : Elementary} (he : e ≠ .id) (c : ℕ) (u : Bool) :
    pieceKind (Piece.row (e, c, u)) = e := by
  simp [pieceKind, Piece.row, List.find?_append, he]

/-- The position of the row of a piece. -/
theorem pieceIndex_row {e : Elementary} (he : e ≠ .id) {c : ℕ} (hc : 1 ≤ c) (u : Bool) :
    pieceIndex (Piece.row (e, c, u)) = c := by
  have h : (List.replicate (c - 1) Elementary.id).findIdx
      (fun e => decide (e ≠ Elementary.id)) = c - 1 := by
    rw [List.findIdx_eq_length.2]
    · simp
    · simp
  simp only [pieceIndex, Piece.row, List.findIdx_append, h, List.length_replicate, lt_irrefl,
    if_false]
  simp [List.findIdx_cons, he]
  omega

/-- The direction below the left end of the row of a piece. -/
theorem getD_below (x : Piece) : x.below.getD (x.2.1 - 1) false = x.2.2 := by
  simp [Piece.below]

/-- A row acts as its piece. -/
theorem addPiece_pieceOfRow (A : PartialProduct) (s : List Elementary) (below : List Bool) :
    A.addPiece (pieceOfRow s below) = A.addRow s below := by
  by_cases he : pieceKind s = .id
  · have : pieceKind (Piece.row (pieceOfRow s below)) = .id := by
      obtain ⟨b, hb⟩ : ∃ b : Piece, b = pieceOfRow s below := ⟨_, rfl⟩
      have he' : b.1 = .id := by rw [hb]; exact he
      rw [← hb]
      simp [pieceKind, Piece.row, List.find?_append, he']
    simp only [PartialProduct.addPiece, PartialProduct.addRow, he, this]
  · have hk : pieceKind (Piece.row (pieceOfRow s below)) = pieceKind s := pieceKind_row he _ _
    have hi : pieceIndex (Piece.row (pieceOfRow s below)) = pieceIndex s :=
      pieceIndex_row he (Nat.le_add_left 1 _) _
    have hu : (pieceOfRow s below).below.getD (pieceIndex s - 1) false =
        (pieceOfRow s below).2.2 := getD_below (pieceOfRow s below)
    simp only [PartialProduct.addPiece, PartialProduct.addRow]
    rw [hk, hi, hu]
    have : pieceKind s = .max →
        (pieceOfRow s below).2.2 = below.getD (pieceIndex s - 1) false := fun h => if_pos h
    cases h : pieceKind s
    case max => rw [this h]
    all_goals rfl

/-- The partial product is read off the word of pieces. -/
theorem partialProduct_eq_foldl_pieces :
    D.partialProduct = D.pieces.foldl PartialProduct.addPiece PartialProduct.start := by
  rw [partialProduct, pieces, List.foldl_map]
  simp only [addPiece_pieceOfRow]

end MarkedSlicedDiagram

end BorderedKnot
