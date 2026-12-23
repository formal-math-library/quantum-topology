/-
The piece word of a word of slabs, and the moves of pieces behind the relations of tangles.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Lines
import Canon.Lemmas.BorderedKnot.Invariance.Topology.SlabWord

/-!
# Pieces of words of slabs

A word of slabs of the presented ribbon category is read from the bottom up and a word of pieces
from the top down.  A cup is a minimum, a cap a maximum, and an upward point of a line is a
negative letter of a sign word.  A word of slabs that is a path becomes a word of pieces between
the two lines, and every relation of the ribbon category follows from the moves of pieces: the
curls are removed, so framings are forgotten.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.lineAfter_piecesOf`: paths give words that fit.
* `BorderedKnot.pieceMove_of_basic`: a basic relation of slabs is a move of pieces.
* `BorderedKnot.windowEquiv_curlR`, `BorderedKnot.windowEquiv_cupRight` and the like: the derived
  moves, on the smallest window.
* `BorderedKnot.WindowEquiv.shift`: moves may be made between passive strands.
-/

namespace BorderedKnot

open Diagram Autonomous.WordCat TangleB

/-! ### Pieces between passive strands -/

/-- A piece moved `k` places to the right. -/
def Piece.shift (k : ℕ) (x : Piece) : Piece := (x.1, k + x.2.1, x.2.2)

private theorem take_drop_shift {A l B : List Bool} {c : ℕ} (hc : 1 ≤ c)
    (hcl : c - 1 ≤ l.length) :
    (A ++ (l ++ B)).take (A.length + c - 1) = A ++ l.take (c - 1) ∧
      (A ++ (l ++ B)).drop (A.length + c - 1) = l.drop (c - 1) ++ B := by
  rw [show A.length + c - 1 = A.length + (c - 1) by omega, List.take_length_add_append,
    List.drop_length_add_append, List.take_append_of_le_length hcl,
    List.drop_append_of_le_length hcl]
  exact ⟨rfl, rfl⟩

/-- A piece that fits on a line fits between passive strands. -/
theorem Piece.nextLine_shift {x : Piece} {l m : List Bool} (h : x.nextLine l = some m)
    (A B : List Bool) :
    (x.shift A.length).nextLine (A ++ (l ++ B)) = some (A ++ (m ++ B)) := by
  obtain ⟨e, c, u⟩ := x
  cases e with
  | id => simp [Piece.nextLine] at h
  | max =>
    simp only [Piece.nextLine, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨hc, hcl⟩, rfl⟩ := h
    obtain ⟨ht, hd⟩ := take_drop_shift (A := A) (B := B) hc (l := l) (by omega)
    simp only [Piece.shift, Piece.nextLine, ht, hd]
    rw [if_pos ⟨by omega, by simp only [List.length_append]; omega⟩]
    simp
  | min | crossPos | crossNeg =>
    simp only [Piece.nextLine] at h
    split at h
    · rename_i a b rest hr
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨hc, rfl⟩ := h
      have hlen : c - 1 ≤ l.length := by
        by_contra hlt
        rw [List.drop_eq_nil_of_le (by omega)] at hr
        simp at hr
      obtain ⟨ht, hd⟩ := take_drop_shift (A := A) (B := B) (c := c) (l := l)
        (by first | exact hc | exact hc.1) hlen
      rw [hr] at hd
      simp only [Piece.shift, Piece.nextLine, ht, hd, List.cons_append]
      rw [if_pos (by first | omega | exact ⟨by omega, hc.2⟩)]
      simp
    · simp at h

/-- A word that fits on a line fits between passive strands. -/
theorem lineAfter_shift {w : List Piece} {l m : List Bool} (h : lineAfter w l = some m)
    (A B : List Bool) :
    lineAfter (w.map (Piece.shift A.length)) (A ++ (l ++ B)) = some (A ++ (m ++ B)) := by
  induction w generalizing l with
  | nil =>
    obtain rfl : l = m := by simpa using h
    rfl
  | cons x w ih =>
    rw [lineAfter_cons, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, hw⟩ := h
    rw [List.map_cons, lineAfter_cons, Piece.nextLine_shift hn, Option.bind_some, ih hw]

/-- Moves may be moved to the right. -/
theorem PieceMove.shift (k : ℕ) {x y : List Piece} (h : PieceMove x y) :
    PieceMove (x.map (Piece.shift k)) (y.map (Piece.shift k)) := by
  cases h with
  | commute e e' c d u u' hd he he' =>
    have hk : k + (d + e.ends true - e.ends false) = k + d + e.ends true - e.ends false := by
      omega
    simp only [List.map_cons, List.map_nil, Piece.shift, hk]
    exact .commute e e' (k + c) (k + d) u u' (by omega) he he'
  | zig c u => exact .zig (k + c) u
  | zag c u => exact .zag (k + c) u
  | tridentMax p c u => exact .tridentMax p (k + c) u
  | tridentMin p c => exact .tridentMin p (k + c)
  | curl p c u => exact .curl p (k + c) u
  | cancel p c => exact .cancel p (k + c)
  | braid c => exact .braid (k + c)

/-- Chains of moves may be made between passive strands. -/
theorem WindowEquiv.shift {l m : List Bool} {w w' : List Piece} (h : WindowEquiv l m w w')
    (A B : List Bool) :
    WindowEquiv (A ++ (l ++ B)) (A ++ (m ++ B)) (w.map (Piece.shift A.length))
      (w'.map (Piece.shift A.length)) := by
  induction h with
  | rel v v' hv =>
    obtain ⟨h1, h2, p, x, y, q, hxy, rfl, rfl⟩ := hv
    exact .rel _ _ ⟨lineAfter_shift h1 A B, lineAfter_shift h2 A B,
      p.map (Piece.shift A.length), _, _, q.map (Piece.shift A.length), hxy.shift A.length,
      by simp only [List.map_append], by simp only [List.map_append]⟩
  | refl v => exact .refl _
  | symm v v' _ ih => exact .symm _ _ ih
  | trans v v' v'' _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- A move is a step between two lines when both sides fit. -/
theorem PieceMove.windowEquiv {x y : List Piece} (h : PieceMove x y) (l m : List Bool)
    (before after : List Piece) (h1 : lineAfter (before ++ x ++ after) l = some m)
    (h2 : lineAfter (before ++ y ++ after) l = some m) :
    WindowEquiv l m (before ++ x ++ after) (before ++ y ++ after) :=
  .rel _ _ ⟨h1, h2, before, x, y, after, h, rfl, rfl⟩

/-! ### The pieces of slabs -/

/-- The pieces of a word of slabs, from the top down. -/
def piecesOf (W : List (Slab RibbonCat.sig)) : List Piece := (W.map slabPiece).reverse

/-- The line of a sign word: an upward point is a negative letter. -/
def lineOf (v : List Bool) : List Bool := v.map (! ·)

/-- The line of two words side by side. -/
theorem lineOf_append (v w : List Bool) : lineOf (v ++ w) = lineOf v ++ lineOf w :=
  List.map_append

/-- The pieces of the empty word. -/
@[simp] theorem piecesOf_nil : piecesOf [] = [] := rfl

/-- The pieces of a word with one slab below it. -/
theorem piecesOf_cons (s : Slab RibbonCat.sig) (W : List (Slab RibbonCat.sig)) :
    piecesOf (s :: W) = piecesOf W ++ [slabPiece s] := by
  simp [piecesOf]

/-- The pieces of two words. -/
theorem piecesOf_append (W W' : List (Slab RibbonCat.sig)) :
    piecesOf (W ++ W') = piecesOf W' ++ piecesOf W := by
  simp [piecesOf]

/-- A slab has a piece at the place after its passive strands on the left. -/
theorem exists_slabPiece_eq (g : Gen RibbonCat.sig) :
    ∃ e u, e ≠ Elementary.id ∧ e.ends false = g.dom.length ∧ e.ends true = g.cod.length ∧
      ∀ l r, slabPiece ⟨l, g, r⟩ = (e, l.length + 1, u) := by
  rcases g with ⟨p, s, t⟩ | s | s
  · cases p
    · exact ⟨.crossNeg, false, by simp, rfl, rfl, fun _ _ => rfl⟩
    · exact ⟨.crossPos, false, by simp, rfl, rfl, fun _ _ => rfl⟩
  · exact ⟨.min, false, by simp, rfl, rfl, fun _ _ => rfl⟩
  · exact ⟨.max, s, by simp, rfl, rfl, fun _ _ => rfl⟩

/-- Strands on the left move the piece of a slab to the right. -/
theorem slabPiece_addLeft (Z : List Bool) (s : Slab RibbonCat.sig) :
    slabPiece (s.addLeft Z) = (slabPiece s).shift Z.length := by
  obtain ⟨l, g, r⟩ := s
  obtain ⟨e, u, -, -, -, h⟩ := exists_slabPiece_eq g
  simp [Slab.addLeft, h, Piece.shift, Nat.add_assoc]

/-- Strands on the left move the pieces to the right. -/
theorem piecesOf_map_addLeft (Z : List Bool) (W : List (Slab RibbonCat.sig)) :
    piecesOf (W.map (Slab.addLeft Z)) = (piecesOf W).map (Piece.shift Z.length) := by
  simp [piecesOf, Function.comp_def, slabPiece_addLeft, List.map_reverse]

/-- Strands on the right do not matter for the pieces. -/
theorem piecesOf_map_addRight (Z : List Bool) (W : List (Slab RibbonCat.sig)) :
    piecesOf (W.map (Slab.addRight Z)) = piecesOf W := by
  have h : ∀ s : Slab RibbonCat.sig, slabPiece (s.addRight Z) = slabPiece s := by
    rintro ⟨l, g, r⟩
    cases g <;> rfl
  simp [piecesOf, Function.comp_def, h]

private theorem nextLine_gen (g : Gen RibbonCat.sig) :
    (slabPiece ⟨[], g, []⟩).nextLine (lineOf g.cod) = some (lineOf g.dom) := by
  rcases g with ⟨p, s, t⟩ | s | s
  · cases p <;> cases s <;> cases t <;> rfl
  · cases s <;> rfl
  · cases s <;> rfl

/-- The piece of a slab leads from the line of its target to the line of its source. -/
theorem nextLine_slabPiece (s : Slab RibbonCat.sig) :
    (slabPiece s).nextLine (lineOf s.tgt) = some (lineOf s.src) := by
  obtain ⟨l, g, r⟩ := s
  obtain ⟨e, u, -, -, -, hp⟩ := exists_slabPiece_eq g
  have := Piece.nextLine_shift (nextLine_gen g) (lineOf l) (lineOf r)
  simpa [Piece.shift, hp, lineOf, Slab.src, Slab.tgt] using this

/-- A path gives a word of pieces that fits. -/
theorem lineAfter_piecesOf {v w : List Bool} {W : List (Slab RibbonCat.sig)}
    (h : IsPath v W w) : lineAfter (piecesOf W) (lineOf w) = some (lineOf v) := by
  induction W generalizing v with
  | nil => obtain rfl : v = w := h; rfl
  | cons s W ih =>
    obtain ⟨rfl, h2⟩ := h
    simp [piecesOf_cons, lineAfter_append, ih h2, lineAfter_cons, nextLine_slabPiece]

/-- A basic relation of slabs is one move of pieces, in one of the two directions. -/
theorem pieceMove_of_basic {W W' : List (Slab RibbonCat.sig)} (h : Basic W W') :
    PieceMove (piecesOf W) (piecesOf W') ∨ PieceMove (piecesOf W') (piecesOf W) := by
  cases h with
  | interchange l m r g g' =>
    right
    obtain ⟨e, u, he, hdom, hcod, hp⟩ := exists_slabPiece_eq g
    obtain ⟨e', u', he', -, -, hp'⟩ := exists_slabPiece_eq g'
    have hm := PieceMove.commute e e' (l.length + 1)
      (l.length + g.dom.length + m.length + 1) u u' (by omega) he he'
    rw [show l.length + g.dom.length + m.length + 1 + e.ends true - e.ends false =
      l.length + g.cod.length + m.length + 1 by omega] at hm
    simpa [piecesOf, hp, hp', List.length_append, Nat.add_assoc] using hm
  | zig l r x =>
    left
    simpa [piecesOf, slabPiece] using PieceMove.zig (l.length + 1) x
  | zag l r x =>
    left
    simpa [piecesOf, slabPiece] using PieceMove.zag (l.length + 1) x

/-! ### The derived moves on the smallest windows -/

/-- A crossing and the opposite one, as they come from the ribbon category. -/
theorem windowEquiv_inv (p a b : Bool) :
    WindowEquiv [a, b] [a, b] [Piece.crossing (!p) 1, Piece.crossing p 1] [] := by
  have := (PieceMove.cancel (!p) 1).windowEquiv [a, b] [a, b] [] []
    (by cases p <;> cases a <;> cases b <;> rfl) rfl
  simpa using this

/-- The braid relation between three strands. -/
theorem windowEquiv_braid (a b c : Bool) :
    WindowEquiv [a, b, c] [c, b, a]
      [Piece.crossing true 1, Piece.crossing true 2, Piece.crossing true 1]
      [Piece.crossing true 2, Piece.crossing true 1, Piece.crossing true 2] :=
  (PieceMove.braid 1).windowEquiv [a, b, c] [c, b, a] [] []
    (by cases a <;> cases b <;> cases c <;> rfl)
    (by cases a <;> cases b <;> cases c <;> rfl)

/-- A strand on the left of a minimum passes to its right. -/
theorem windowEquiv_cupRight (a b : Bool) :
    WindowEquiv [a, !a, b] [b]
      [Piece.crossing true 2, Piece.crossing true 1, (Elementary.min, 2, false)]
      [(Elementary.min, 1, false)] :=
  .trans _ [Piece.crossing true 2, Piece.crossing false 2, (Elementary.min, 1, false)] _
    ((PieceMove.tridentMin true 1).windowEquiv [a, !a, b] [b] [Piece.crossing true 2] []
      (by cases a <;> cases b <;> rfl) (by cases a <;> cases b <;> rfl))
    ((PieceMove.cancel true 2).windowEquiv [a, !a, b] [b] [] [(Elementary.min, 1, false)]
      (by cases a <;> cases b <;> rfl) (by cases a <;> cases b <;> rfl))

/-- A strand on the right of a minimum passes to its left. -/
theorem windowEquiv_cupLeft (a b : Bool) :
    WindowEquiv [b, a, !a] [b]
      [Piece.crossing true 1, Piece.crossing true 2, (Elementary.min, 1, false)]
      [(Elementary.min, 2, false)] :=
  .trans _ [Piece.crossing true 1, Piece.crossing false 1, (Elementary.min, 2, false)] _
    (.symm _ _ ((PieceMove.tridentMin false 1).windowEquiv [b, a, !a] [b] [Piece.crossing true 1] []
      (by cases a <;> cases b <;> rfl) (by cases a <;> cases b <;> rfl)))
    ((PieceMove.cancel true 1).windowEquiv [b, a, !a] [b] [] [(Elementary.min, 2, false)]
      (by cases a <;> cases b <;> rfl) (by cases a <;> cases b <;> rfl))

/-- A strand on the left of a maximum passes to its right. -/
theorem windowEquiv_capRight (a b : Bool) :
    WindowEquiv [b] [b, a, !a]
      [(Elementary.max, 1, a), Piece.crossing true 2, Piece.crossing true 1]
      [(Elementary.max, 2, a)] :=
  .trans _ [(Elementary.max, 2, a), Piece.crossing false 1, Piece.crossing true 1] _
    (.symm _ _ ((PieceMove.tridentMax false 1 a).windowEquiv [b] [b, a, !a] []
      [Piece.crossing true 1]
      (by cases a <;> cases b <;> rfl) (by cases a <;> cases b <;> rfl)))
    ((PieceMove.cancel false 1).windowEquiv [b] [b, a, !a] [(Elementary.max, 2, a)] []
      (by cases a <;> cases b <;> rfl) (by cases a <;> cases b <;> rfl))

/-- A strand on the right of a maximum passes to its left. -/
theorem windowEquiv_capLeft (a b : Bool) :
    WindowEquiv [b] [a, !a, b]
      [(Elementary.max, 2, a), Piece.crossing true 1, Piece.crossing true 2]
      [(Elementary.max, 1, a)] :=
  .trans _ [(Elementary.max, 1, a), Piece.crossing false 2, Piece.crossing true 2] _
    ((PieceMove.tridentMax true 1 a).windowEquiv [b] [a, !a, b] [] [Piece.crossing true 2]
      (by cases a <;> cases b <;> rfl) (by cases a <;> cases b <;> rfl))
    ((PieceMove.cancel false 2).windowEquiv [b] [a, !a, b] [(Elementary.max, 1, a)] []
      (by cases a <;> cases b <;> rfl) (by cases a <;> cases b <;> rfl))

/-- A curl to the right is taken away. -/
theorem windowEquiv_curlR (p a : Bool) :
    WindowEquiv [a] [a] [(Elementary.max, 2, a), Piece.crossing p 1, (Elementary.min, 2, false)]
      [] :=
  .trans _ [(Elementary.max, 2, a), Piece.crossing (!p) 2, (Elementary.min, 1, false)] _
    ((PieceMove.tridentMin p 1).windowEquiv [a] [a] [(Elementary.max, 2, a)] []
      (by cases p <;> cases a <;> rfl) (by cases p <;> cases a <;> rfl))
    (.trans _ [(Elementary.max, 2, !a), (Elementary.min, 1, false)] _
      ((PieceMove.curl (!p) 2 a).windowEquiv [a] [a] [] [(Elementary.min, 1, false)]
        (by cases p <;> cases a <;> rfl) (by cases p <;> cases a <;> rfl))
      ((PieceMove.zig 1 (!a)).windowEquiv [a] [a] [] []
        (by cases p <;> cases a <;> rfl) (by cases p <;> cases a <;> rfl)))

/-- A curl to the left is taken away. -/
theorem windowEquiv_curlL (p a : Bool) :
    WindowEquiv [a] [a] [(Elementary.max, 1, !a), Piece.crossing p 2, (Elementary.min, 1, false)]
      [] := by
  have h : WindowEquiv [a] [a]
      [(Elementary.max, 1, !a), Piece.crossing (!p) 1, (Elementary.min, 2, false)]
      [(Elementary.max, 1, !a), Piece.crossing p 2, (Elementary.min, 1, false)] := by
    have := (PieceMove.tridentMin (!p) 1).windowEquiv [a] [a] [(Elementary.max, 1, !a)] []
      (by cases p <;> cases a <;> rfl) (by cases p <;> cases a <;> rfl)
    simpa using this
  have h' : WindowEquiv [a] [a] [(Elementary.max, 1, !a), Piece.crossing (!p) 1,
      (Elementary.min, 2, false)] [(Elementary.max, 1, a), (Elementary.min, 2, false)] := by
    have := (PieceMove.curl (!p) 1 (!a)).windowEquiv [a] [a] [] [(Elementary.min, 2, false)]
      (by cases p <;> cases a <;> rfl) (by cases p <;> cases a <;> rfl)
    simpa using this
  exact .trans _ _ _ (.symm _ _ h) (.trans _ _ _ h'
    ((PieceMove.zag 1 a).windowEquiv [a] [a] [] []
      (by cases p <;> cases a <;> rfl) (by cases p <;> cases a <;> rfl)))

end BorderedKnot
