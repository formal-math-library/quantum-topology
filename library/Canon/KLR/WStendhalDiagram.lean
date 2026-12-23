/-
Diagrams of red and black strands in which the red strands trace a permutation, after Webster,
Knot invariants and higher representation theory, §6.1.
-/
import Canon.KLR.StendhalDiagram
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Sign

/-!
# `w`-Stendhal diagrams

For a permutation `w` of the red strands, a `w`-Stendhal diagram differs from a Stendhal diagram
in that its red strands cross each other, tracing from the top to the bottom a reduced string
diagram of `w`. As for `KLR.StendhalDiagram`, a diagram is a stack of pieces, each with a single
dot or crossing, and isotopic diagrams differ by exchanging the heights of pieces on different
strands.

## Main definitions

* `KLR.StendhalTriple.relabel lam' s`: the triple `s`, read for other red labels.
* `KLR.WStendhalDiagram.Piece lam ν`: the pieces of Stendhal diagrams and, in addition, the
  crossings of two neighbouring red strands.
* `KLR.WStendhalDiagram.redPerm D`, `KLR.WStendhalDiagram.IsReducedFor w D`: the permutation
  traced by the red strands of a stack, and the condition that they trace a reduced diagram
  of `w`.
* `KLR.WStendhalDiagram lam w s t`: the `w`-Stendhal diagrams up to isotopy with `s` at the
  bottom and `t` at the top.
-/

universe u

namespace KLR

open KLRAlgebra (Seq lo hi)

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- The arrangement of strands `s`, with the red strands labelled by `lam'`: the labels of the
red strands are not part of the data of a triple. -/
abbrev StendhalTriple.relabel (lam' : Fin l → I → ℕ) (s : StendhalTriple lam ν) :
    StendhalTriple lam' ν :=
  ⟨s.seq, s.kappa⟩

namespace WStendhalDiagram

/-- The pieces of a `w`-Stendhal diagram: the pieces of Stendhal diagrams, and the crossing of
the red strands in the places `m` and `m + 1` of the arrangement `s`, which is the same below
and above it. The red strands are numbered by their places, so `lam` only fixes their number. -/
abbrev Piece (lam : Fin l → I → ℕ) (ν : Multiset I) : Type u :=
  StendhalDiagram.Piece lam ν ⊕ (Fin (l - 1) × StendhalTriple lam ν)

/-- The piece in which the red strands in the places `m` and `m + 1` of the arrangement `s`
cross. -/
def redCross (m : Fin (l - 1)) (s : StendhalTriple lam ν) : Piece lam ν :=
  Sum.inr (m, s)

/-- A piece is a local picture: a piece of a Stendhal diagram that is one, or a crossing of two
red strands that have no black strand between them. -/
def Piece.IsValid : Piece lam ν → Prop :=
  Sum.elim StendhalDiagram.Piece.IsValid fun x => x.2.kappa (lo x.1) = x.2.kappa (hi x.1)

/-- The arrangement of the strands along the bottom of a piece. -/
def Piece.bottom : Piece lam ν → StendhalTriple lam ν :=
  Sum.elim StendhalDiagram.Piece.bottom Prod.snd

/-- The arrangement of the strands along the top of a piece. -/
def Piece.top : Piece lam ν → StendhalTriple lam ν :=
  Sum.elim StendhalDiagram.Piece.top Prod.snd

/-- The list `D` of pieces, from the top, is a stack from the arrangement `s` at its bottom to
the arrangement `t` at its top. -/
def IsStack : List (Piece lam ν) → StendhalTriple lam ν → StendhalTriple lam ν → Prop
  | [], s, t => s = t
  | p :: D, s, t => p.IsValid ∧ p.top = t ∧ IsStack D s p.bottom

/-- The transposition of the places that a piece applies to the red strands. -/
def Piece.redPerm : Piece lam ν → Equiv.Perm (Fin l) :=
  Sum.elim (fun _ => 1) fun x => Equiv.swap (lo x.1) (hi x.1)

/-- The number of crossings of two red strands in a piece. -/
def Piece.redCount : Piece lam ν → ℕ :=
  Sum.elim (fun _ => 0) fun _ => 1

/-- The permutation that a stack applies to the red strands: the strand in the place `p` at the
bottom is the strand in the place `redPerm D p` at the top. -/
def redPerm (D : List (Piece lam ν)) : Equiv.Perm (Fin l) :=
  (D.map Piece.redPerm).prod

/-- The number of inversions of a permutation: the pairs `a < b` with `w b < w a`. -/
def inversions (w : Equiv.Perm (Fin l)) : ℕ :=
  (Finset.univ.filter fun x : Fin l × Fin l => x.1 < x.2 ∧ w x.2 < w x.1).card

/-- The red strands of the stack `D`, read from top to bottom, trace a reduced string diagram
of `w`: the strand in the place `m` at the top ends in the place `w m` at the bottom, and the red
strands cross as often as `w` has inversions, that is, no two of them cross twice. -/
def IsReducedFor (w : Equiv.Perm (Fin l)) (D : List (Piece lam ν)) : Prop :=
  redPerm D = w⁻¹ ∧ (D.map Piece.redCount).sum = inversions w

/-- The lists `p` and `q` of two pieces differ by exchanging their heights, the pieces being on
different strands. In this order: two pieces of Stendhal diagrams; a red crossing and a dot; a
red crossing and a crossing of black strands; a red crossing and a crossing of another red
strand with a black strand, towards its left and towards its right; two red crossings of four
different red strands. -/
def Exchange (p q : List (Piece lam ν)) : Prop :=
  (∃ p' q', StendhalDiagram.Exchange p' q' ∧ p = p'.map Sum.inl ∧ q = q'.map Sum.inl) ∨
  (∃ m b, ∃ s : StendhalTriple lam ν,
    p = [redCross m s, Sum.inl (StendhalDiagram.dot b s)] ∧
      q = [Sum.inl (StendhalDiagram.dot b s), redCross m s]) ∨
  (∃ m a, ∃ s : StendhalTriple lam ν,
    p = [redCross m (s.swap a), Sum.inl (StendhalDiagram.cross a s)] ∧
      q = [Sum.inl (StendhalDiagram.cross a s), redCross m s]) ∨
  (∃ m m', ∃ s t : StendhalTriple lam ν, m' ≠ lo m ∧ m' ≠ hi m ∧
    p = [redCross m t, Sum.inl (StendhalDiagram.left m' s t)] ∧
      q = [Sum.inl (StendhalDiagram.left m' s t), redCross m s]) ∨
  (∃ m m', ∃ s t : StendhalTriple lam ν, m' ≠ lo m ∧ m' ≠ hi m ∧
    p = [redCross m s, Sum.inl (StendhalDiagram.right m' s t)] ∧
      q = [Sum.inl (StendhalDiagram.right m' s t), redCross m t]) ∨
  (∃ m m', ∃ s : StendhalTriple lam ν, m ≠ m' ∧ hi m ≠ lo m' ∧ hi m' ≠ lo m ∧
    p = [redCross m s, redCross m' s] ∧ q = [redCross m' s, redCross m s])

/-- The list `D'` arises from the list `D` by exchanging the heights of two successive pieces on
different strands. -/
def Slide (D D' : List (Piece lam ν)) : Prop :=
  ∃ u v p q : List (Piece lam ν), Exchange p q ∧ D = u ++ p ++ v ∧ D' = u ++ q ++ v

end WStendhalDiagram

/-- The **`w`-Stendhal diagrams**, up to isotopy, for a permutation `w` of the `l` red strands,
with the Stendhal triple `s` along the bottom and `t` along the top. The red labels are `lam`
along the top; along the bottom they are `w · lam = lam ∘ w⁻¹`.

Such a diagram is made of red and black strands subject to the rules for a Stendhal diagram,
except that red strands may cross one another, as long as from top to bottom they draw a
reduced string diagram of `w`. It is a stack of pieces, each with one dot or one crossing of two
strands that are next to each other; isotopy exchanges the heights of successive pieces on
different strands.

Convention: a diagram is a stack of generating pieces listed from the top, up to exchanging heights of pieces on different strands, as for KLR.StendhalDiagram; the strand at place m of the top ends at place w m of the bottom; reduced means that the number of red crossings is the number of inversions of w; the multiset ν of black labels is a parameter.

See more: webster-knot-invariants-higher-rep p.62
See more: webster-knot-invariants-higher-rep p.62 -/
def WStendhalDiagram (lam : Fin l → I → ℕ) (w : Equiv.Perm (Fin l)) {ν : Multiset I}
    (s : StendhalTriple (lam ∘ ⇑w⁻¹) ν) (t : StendhalTriple lam ν) : Type u :=
  Quot fun D D' : {D : List (WStendhalDiagram.Piece lam ν) //
      WStendhalDiagram.IsStack D (s.relabel lam) t ∧ WStendhalDiagram.IsReducedFor w D} =>
    WStendhalDiagram.Slide D.1 D'.1

/-- The `w`-Stendhal diagram of a stack of pieces. -/
def WStendhalDiagram.mk {w : Equiv.Perm (Fin l)} {s : StendhalTriple (lam ∘ ⇑w⁻¹) ν}
    {t : StendhalTriple lam ν} (D : List (WStendhalDiagram.Piece lam ν))
    (hD : WStendhalDiagram.IsStack D (s.relabel lam) t)
    (hw : WStendhalDiagram.IsReducedFor w D) : WStendhalDiagram lam w s t :=
  Quot.mk _ ⟨D, hD, hw⟩

end KLR
