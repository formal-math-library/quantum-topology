/-
The spaces of tangle diagrams and of tangles in a based disk.
-/
import Canon.BarNatan.OrientedTangle
import Canon.BarNatan.TangleAct

/-!
# Spaces of tangle diagrams and tangles in a based disk

A tangle diagram with `k` ends in a based disk is given by a record, `BarNatan.TangleDiagram k`,
and an oriented one, whose ends are incoming or outgoing as a string `s` of in and out symbols
prescribes, by a record `BarNatan.OrientedTangleDiagram s`.  Bar-Natan attaches four spaces to
these: the diagrams with `k` ends and the oriented diagrams with ends as in `s`, both up to planar
isotopy of the based disk, and the tangles and oriented tangles, which are the diagrams up to
Reidemeister moves.  This file defines the four spaces as one family.

## Main definitions

* `BarNatan.TangleDiagram.RMove`: one Reidemeister move performed inside a tangle diagram
  without directions; for oriented tangle diagrams the moves are
  `BarNatan.OrientedTangleDiagram.RMove`.
* `BarNatan.TangleSpace`: the spaces of tangle diagrams (`moves = false`) and of tangles
  (`moves = true`) in a based disk, without directions (`Sum.inl k`) or with the directions at
  the ends prescribed (`Sum.inr s`).
* `BarNatan.TangleSpace.mk`, `BarNatan.TangleSpace.mkOriented`: the point of a space drawn by a
  diagram.
-/

namespace BarNatan

/-- The tangle diagram `T'` is obtained from the tangle diagram `T`, both without directions, by
one Reidemeister move inside the disk, which leaves the ends where they are.  Each of the three
moves replaces a picture in a small disk by another picture with the same ends: the first takes
a strand with a curl to the strand without it, whichever of the two passages through the
crossing of the curl is on top; the second takes two strands of which one passes over the other
and back to two strands that do not meet; the third takes a strand that passes on one side of
the crossing of two other strands to the strand on the other side, the three strands being at
three different heights, in any order.  A move can be run backwards.  A move can be made in a
part of a diagram: the small disk is then a hole of a planar arc diagram, the other holes
contain the rest of the diagram, which stays as it is, and the two diagrams are the results of
placing the pieces into the holes before and after.  A move between two diagrams is a move
between any other records of them.

See more: bar-natan-tangles-cobordisms p.22
Convention: a single move, forwards or backwards, not the equivalence relation that the moves generate; each picture is drawn in one position, and the other positions, such as the curl on the other side of its strand, are the pictures in a hole of a planar arc diagram that places the small disk there. -/
inductive TangleDiagram.RMove : ∀ {k : ℕ}, TangleDiagram k → TangleDiagram k → Prop
  | r1 (b : Bool) : RMove (kink b) strand
  | r2 : RMove bigon parallel
  | r3 (h : Equiv.Perm (Fin 3)) : RMove (triangle h) (triangle' h)
  | symm {k : ℕ} {T T' : TangleDiagram k} : RMove T T' → RMove T' T
  | relabel {k : ℕ} {T T' T'' : TangleDiagram k} : RMove T T' → T'.Iso T'' → RMove T T''
  | act {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcCode (Fin d) ks k)
      (T T' : ∀ i, TangleDiagram (ks i)) (i : Fin d) (U U' : TangleDiagram k) :
      D.IsPlacement T U → D.IsPlacement T' U' → RMove (T i) (T' i) → (∀ j, j ≠ i → T j = T' j) →
      RMove U U'

/-- The spaces of tangle diagrams and of tangles in a based disk, a disk with a base point on its
boundary circle.  There are four of them, for a number `k` of ends and for a string `s` of the
symbols in and out:

* `TangleSpace false (Sum.inl k)` is the set `T⁰(k)` of the tangle diagrams without directions in
  the based disk that have exactly `k` ends, all on the boundary of the disk;
* `TangleSpace false (Sum.inr s)` is the set `T⁰(s)` of the oriented tangle diagrams in the based
  disk whose ends, read counterclockwise from the base point, are incoming or outgoing as the
  symbols of `s` say;
* `TangleSpace true (Sum.inl k)` is the set `T(k)` of the tangles with `k` ends: the quotient of
  `T⁰(k)` by the equivalence relation that the three Reidemeister moves generate;
* `TangleSpace true (Sum.inr s)` is the set `T(s)` of the oriented tangles: the quotient of
  `T⁰(s)` by the equivalence relation that the three Reidemeister moves generate.

In all four, diagrams are taken up to planar isotopy of the based disk: a diagram is given by a
record, and two records of one diagram give the same point.  With `moves = true` two diagrams
give the same point exactly if a finite sequence of Reidemeister moves and of changes of the
record leads from one to the other.

See more: bar-natan-tangles-cobordisms p.22
See more: bar-natan-tangles-cobordisms p.22
Convention: `moves = false` gives the spaces of diagrams T⁰ and `moves = true` the spaces of tangles T; `Sum.inl k` is for k ends without directions and `Sum.inr s` for ends directed as the string s says, `true` being the symbol in; a diagram up to planar isotopy is a record up to its choices of numbering. -/
def TangleSpace (moves : Bool) : ℕ ⊕ List Bool → Type
  | .inl k => Quot fun T T' : TangleDiagram k => T.Iso T' ∨ (moves = true ∧ T.RMove T')
  | .inr s => Quot fun T T' : OrientedTangleDiagram s => T.Iso T' ∨ (moves = true ∧ T.RMove T')

/-- The point of the space of diagrams, or of tangles, with `k` ends drawn by a tangle
diagram. -/
def TangleSpace.mk (moves : Bool) {k : ℕ} (T : TangleDiagram k) : TangleSpace moves (.inl k) :=
  Quot.mk _ T

/-- The point of the space of oriented diagrams, or of oriented tangles, with ends as in `s`
drawn by an oriented tangle diagram. -/
def TangleSpace.mkOriented (moves : Bool) {s : List Bool} (T : OrientedTangleDiagram s) :
    TangleSpace moves (.inr s) :=
  Quot.mk _ T

end BarNatan
