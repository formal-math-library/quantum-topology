/-
Stendhal diagrams up to isotopy, after Webster, Knot invariants and higher representation
theory, §4.
-/
import Canon.KLR.StendhalBlocks

/-!
# Stendhal diagrams

A Stendhal diagram is a finite collection of curves in the strip `ℝ × [0, 1]`, each running from
the top line to the bottom line: red strands, labelled by dominant weights, which never cross,
and black strands, labelled by nodes of the Dynkin diagram, which may carry dots and may cross
each other and the red strands transversally.  Diagrams are taken up to isotopy.  Reading the
ends of the strands along the bottom or along the top from the left gives a Stendhal triple,
and the red strands cut its sequence of black labels into the black blocks.

A diagram in general position is a stack of generating pieces, each of them with all its
strands straight except for a single dot or a single crossing of two strands that are next to
each other, and an isotopy changes the stack by exchanging the heights of pieces on different
strands.  This file defines the diagrams in this form.

## Main definitions

* `KLR.StendhalDiagram.Neighbours s a`: the black strands `a` and `a + 1` of the triple `s` are
  consecutive members of one black block.
* `KLR.StendhalDiagram.Piece lam ν`: the generating pieces, with `Piece.IsValid`,
  `Piece.bottom` and `Piece.top`.
* `KLR.StendhalDiagram.IsStack w s t`: the list `w` of pieces is a stack from the triple `s` at
  its bottom to the triple `t` at its top.
* `KLR.StendhalDiagram.Exchange`, `KLR.StendhalDiagram.Slide`: two stacks differ by exchanging
  the heights of two successive pieces on different strands.
* `KLR.StendhalDiagram lam s t`: the Stendhal diagrams up to isotopy with the triple `s` at the
  bottom and the triple `t` at the top, and `StendhalDiagram.mk`, the diagram of a stack.
-/

universe u

namespace KLR

open KLRAlgebra (Seq lo hi)

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

namespace StendhalDiagram

/-- The black strands `a` and `a + 1` of the triple `s` are neighbours: they are consecutive
members of one black block, the strand `a` being the `j`-th member of the block `m` and not
its last one, so that no red strand stands between them. -/
def Neighbours (s : StendhalTriple lam ν) (a : Fin (Multiset.card ν - 1)) : Prop :=
  ∃ (m : Fin (l + 1)) (j : ℕ), j + 1 < (s.blackBlock m).length ∧ (a : ℕ) = s.blockStart m + j

/-- The generating pieces of the Stendhal diagrams with red weights `lam` and black labels `ν`,
in this order: a dot on a black strand of the triple `s`; a crossing of the black strands `a`
and `a + 1` of the triple `s`; the crossing in which a black strand passes from the right of
the `m`-th red strand to its left, leading from the triple `s` at the bottom to the triple `t`
at the top; and the crossing in which it passes back from the left to the right, leading from
`t` at the bottom to `s` at the top. All the other strands of a piece are straight. -/
abbrev Piece (lam : Fin l → I → ℕ) (ν : Multiset I) : Type u :=
  (Fin (Multiset.card ν) × StendhalTriple lam ν) ⊕
    (Fin (Multiset.card ν - 1) × StendhalTriple lam ν) ⊕
    (Fin l × StendhalTriple lam ν × StendhalTriple lam ν) ⊕
    (Fin l × StendhalTriple lam ν × StendhalTriple lam ν)

/-- The piece with a dot on the black strand `a` of the triple `s`. -/
def dot (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) : Piece lam ν :=
  Sum.inl (a, s)

/-- The piece with a crossing of the black strands `a` and `a + 1` of the triple `s`. -/
def cross (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν) : Piece lam ν :=
  Sum.inr (Sum.inl (a, s))

/-- The piece from the triple `s` at the bottom to the triple `t` at the top in which a black
strand passes from the right of the `m`-th red strand to its left. -/
def left (m : Fin l) (s t : StendhalTriple lam ν) : Piece lam ν :=
  Sum.inr (Sum.inr (Sum.inl (m, s, t)))

/-- The piece from the triple `t` at the bottom to the triple `s` at the top in which a black
strand passes from the left of the `m`-th red strand to its right. -/
def right (m : Fin l) (s t : StendhalTriple lam ν) : Piece lam ν :=
  Sum.inr (Sum.inr (Sum.inr (m, s, t)))

/-- A piece is one of the local pictures of a Stendhal diagram: a dot on a black strand; a
crossing of two black strands that are neighbours; a crossing of a red strand with the black
strand next to it, where `t` arises from `s` by moving the first black strand on the right of
the red strand to its left. -/
def Piece.IsValid : Piece lam ν → Prop
  | Sum.inl _ => True
  | Sum.inr (Sum.inl x) => Neighbours x.2 x.1
  | Sum.inr (Sum.inr (Sum.inl x)) => x.2.1.Step x.1 x.2.2
  | Sum.inr (Sum.inr (Sum.inr x)) => x.2.1.Step x.1 x.2.2

/-- The Stendhal triple read along the bottom of a piece. -/
def Piece.bottom : Piece lam ν → StendhalTriple lam ν
  | Sum.inl x => x.2
  | Sum.inr (Sum.inl x) => x.2
  | Sum.inr (Sum.inr (Sum.inl x)) => x.2.1
  | Sum.inr (Sum.inr (Sum.inr x)) => x.2.2

/-- The Stendhal triple read along the top of a piece: a dot keeps the triple, a crossing of
two black strands exchanges their labels. -/
def Piece.top : Piece lam ν → StendhalTriple lam ν
  | Sum.inl x => x.2
  | Sum.inr (Sum.inl x) => x.2.swap x.1
  | Sum.inr (Sum.inr (Sum.inl x)) => x.2.2
  | Sum.inr (Sum.inr (Sum.inr x)) => x.2.1

/-- The list `w` of pieces, the first of them on top, is a stack from the triple `s` at its
bottom to the triple `t` at its top: its pieces are local pictures of a Stendhal diagram, the
triple at the bottom of each piece is the triple at the top of the next one, the first piece
has `t` at its top and the last one has `s` at its bottom. The empty list is the stack with
straight strands, from `s` to `s`. -/
def IsStack : List (Piece lam ν) → StendhalTriple lam ν → StendhalTriple lam ν → Prop
  | [], s, t => s = t
  | p :: w, s, t => p.IsValid ∧ p.top = t ∧ IsStack w s p.bottom

/-- The lists `p` and `q` of two pieces differ by exchanging the heights of a dot or crossing
and of another dot or crossing, on different strands. In this order: two dots on different
black strands; a dot and a crossing of two other black strands; two crossings of four different
black strands; a dot and a crossing of another black strand with a red strand, towards its left
and towards its right; a crossing of two black strands and a crossing of a red strand with a
black strand, towards its left and towards its right; two crossings of different red strands
with black strands, both towards the left, both towards the right, and one each way. -/
def Exchange (p q : List (Piece lam ν)) : Prop :=
  (∃ a b, ∃ s : StendhalTriple lam ν, a ≠ b ∧ p = [dot a s, dot b s] ∧ q = [dot b s, dot a s]) ∨
  (∃ a b, ∃ s : StendhalTriple lam ν, b ≠ lo a ∧ b ≠ hi a ∧
    p = [cross a s, dot b s] ∧ q = [dot b (s.swap a), cross a s]) ∨
  (∃ a b, ∃ s : StendhalTriple lam ν, a ≠ b ∧ hi a ≠ lo b ∧ hi b ≠ lo a ∧
    p = [cross a (s.swap b), cross b s] ∧ q = [cross b (s.swap a), cross a s]) ∨
  (∃ (b : Fin (Multiset.card ν)) (m : Fin l), ∃ s t : StendhalTriple lam ν,
    (b : ℕ) ≠ s.kappa m ∧ p = [left m s t, dot b s] ∧ q = [dot b t, left m s t]) ∨
  (∃ (b : Fin (Multiset.card ν)) (m : Fin l), ∃ s t : StendhalTriple lam ν,
    (b : ℕ) ≠ s.kappa m ∧ p = [right m s t, dot b t] ∧ q = [dot b s, right m s t]) ∨
  (∃ a m, ∃ s t : StendhalTriple lam ν,
    p = [cross a t, left m s t] ∧ q = [left m (s.swap a) (t.swap a), cross a s]) ∨
  (∃ a m, ∃ s t : StendhalTriple lam ν,
    p = [cross a s, right m s t] ∧ q = [right m (s.swap a) (t.swap a), cross a t]) ∨
  (∃ m m', ∃ s t t' u : StendhalTriple lam ν, m ≠ m' ∧
    p = [left m' t u, left m s t] ∧ q = [left m t' u, left m' s t']) ∨
  (∃ m m', ∃ s t t' u : StendhalTriple lam ν, m ≠ m' ∧
    p = [right m s t, right m' t u] ∧ q = [right m' s t', right m t' u]) ∨
  (∃ m m', ∃ s t t' u : StendhalTriple lam ν, m ≠ m' ∧
    p = [right m' u t, left m s t] ∧ q = [left m t' u, right m' t' s])

/-- The list `w'` of pieces arises from the list `w` by exchanging the heights of two
successive pieces on different strands, the pieces above and below them staying in place. -/
def Slide (w w' : List (Piece lam ν)) : Prop :=
  ∃ u v p q : List (Piece lam ν), Exchange p q ∧ w = u ++ p ++ v ∧ w' = u ++ q ++ v

end StendhalDiagram

/-- The Stendhal diagrams of Webster, taken up to isotopy, with the Stendhal triple `s` read
along the bottom and the Stendhal triple `t` read along the top. A Stendhal diagram is a finite
collection of curves in the strip `ℝ × [0, 1]`, oriented downwards, each running from the top
line `y = 1` to the bottom line `y = 0`: red strands, labelled by dominant weights, which never
cross, and black strands, labelled by nodes `i` of the Dynkin diagram, which may carry finitely
many dots; near each point the diagram is a single strand, a dot on a black strand, a
transverse crossing of two black strands or a transverse crossing of a black strand with a red
one, and different strands end at different points. Reading the ends of the strands along the
bottom or along the top from the left gives a Stendhal triple `(i, λ, κ)`: the sequence `i` of
the labels of the black strands, the list `λ` of the labels of the red strands, and the number
`κ m` of black strands on the left of each red strand; the black blocks of the triple are the
consecutive pieces of `i` cut out by the red strands.

Such a diagram is a stack of generating pieces, each with a single dot or a single crossing of
two strands that are next to each other, two black strands of one black block or a red strand
and a black one; isotopic diagrams are stacks that differ by exchanging, any number of times,
the heights of two successive pieces on different strands.

Convention: a diagram is given by a stack of generating pieces, listed from the top, each with one dot or one crossing; isotopic diagrams are the stacks related by exchanging heights of pieces on different strands; the red labels `lam` and the multiset `ν` of black labels are parameters.

See more: webster-knot-invariants-higher-rep p.29
See more: webster-knot-invariants-higher-rep p.29 -/
def StendhalDiagram (lam : Fin l → I → ℕ) {ν : Multiset I} (s t : StendhalTriple lam ν) :
    Type u :=
  Quot fun w w' : {w : List (StendhalDiagram.Piece lam ν) // StendhalDiagram.IsStack w s t} =>
    StendhalDiagram.Slide w.1 w'.1

/-- The Stendhal diagram, up to isotopy, of a stack of generating pieces. -/
def StendhalDiagram.mk {s t : StendhalTriple lam ν} (w : List (StendhalDiagram.Piece lam ν))
    (hw : StendhalDiagram.IsStack w s t) : StendhalDiagram lam s t :=
  Quot.mk _ ⟨w, hw⟩

end KLR
