/-
Framed Reidemeister moves between oriented tangle diagrams in a disk.
-/
import Canon.BarNatan.OrientedTangle

/-!
# Framed Reidemeister moves

A diagram of a tangle in a disk gives each strand the blackboard framing.  The second and the third
Reidemeister move keep this framing, the first move changes it by a full twist.  The framed first
move removes two curls at a time, whose twists cancel.

## Main definitions

* `FurtherTheorems.FramedTangle.FramedMove`: one framed move performed inside a tangle diagram.
* `FurtherTheorems.FramedTangle.FramedReidemeisterEquivalent`: diagrams of one framed tangle.
-/

open BarNatan BarNatan.OrientedTangleDiagram

namespace FurtherTheorems.FramedTangle

/-- The diagram `T'` arises from the diagram `T` by a single **framed Reidemeister move**, performed
in a small disk.  The framed first move removes two curls of opposite signs from a strand: the
diagram `P` has one positive and one negative crossing, and two Reidemeister moves turn it into the
strand without crossings.  The second and the third move are as in
`BarNatan.OrientedTangleDiagram.RMove`, and so is the small disk: it is a hole of an oriented planar
arc diagram whose other holes contain the rest of the diagram.

See more: cdm-vassiliev-book p.33 -/
inductive FramedMove : ∀ {s : List Bool}, OrientedTangleDiagram s → OrientedTangleDiagram s → Prop
  | r1 {a : Bool} {P Q : OrientedTangleDiagram [a, !a]} (h : RMove P Q) (h' : RMove Q (strand a))
      (hp : P.numPositive = 1) (hn : P.numNegative = 1) : FramedMove P (strand a)
  | r2 (a c : Bool) : FramedMove (bigon a c) (parallel a c)
  | r3 (h : Equiv.Perm (Fin 3)) (a b c : Bool) : FramedMove (triangle h a b c) (triangle' h a b c)
  | act {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
      (D : OrientedPlanarArcCode (Fin d) ss s) (T T' : ∀ i, OrientedTangleDiagram (ss i))
      (i : Fin d) {m m' : ℕ} (J : D.PieceRegion T → Fin m)
      (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J)
      (J' : D.PieceRegion T' → Fin m')
      (ν' : Fin (Fintype.card (D.SeamLoop T')) ≃ D.SeamLoop T') (hJ' : D.IsRegionGluing T' J') :
      FramedMove (T i) (T' i) → (∀ j, j ≠ i → T j = T' j) →
      FramedMove (D.composite T J ν hJ) (D.composite T' J' ν' hJ')

/-- Two oriented tangle diagrams with fixed ends are diagrams of one **framed tangle**, which has
the blackboard framing: a sequence of framed Reidemeister moves, applied in either direction, leads
from one to the other, records of one diagram not being distinguished.

See more: cdm-vassiliev-book p.33
See more: cooper-krushkal-categorification-jones-wenzl-projectors p.16
Convention: framed isotopy as defined on diagrams; the framed first move removes two curls of opposite signs. -/
def FramedReidemeisterEquivalent {s : List Bool} (T T' : OrientedTangleDiagram s) : Prop :=
  Relation.EqvGen (fun U U' => U.Iso U' ∨ FramedMove U U') T T'

end FurtherTheorems.FramedTangle
