/-
The arcs of the blackboard cables of combinatorial link diagrams.
-/
import Canon.Diagram.Component
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The arcs of a blackboard cable

In a blackboard cable of a link diagram every component is replaced by a number of parallel
copies of itself, so that every arc of the diagram becomes a band of parallel arcs and every
crossing a grid of crossings.  This file describes the crossings of such a cable and the arcs
between them; the cable itself is `Diagram.PD.cable` in `Canon/Diagram/Cable.lean`.

## Main definitions

* `Diagram.PD.cableArc`: the arcs of the cable, on the darts of its numbered crossings.

## Implementation notes

The crossings of the cable are named by triples `(c, a, b)`, where `c` is a crossing of the
diagram and `a`, `b` number the copies of its two strands; the arcs are first described on these
triples (`Diagram.PD.cableEdge`) and then carried to the numbering of the crossings by
`Diagram.PD.cableCode` (`Diagram.PD.cableArc`).  When a component is removed, the strands that
used to cross it run straight through: `Diagram.PD.nextInCable` follows a strand to the next
crossing that is kept.  That the arcs so described pair the darts of the cable, and that they are
the arcs of a diagram in the plane, is proved in `Canon/Lemmas/Diagram/CableArc.lean` and
`Canon/Lemmas/Diagram/CablePlanarGeneral.lean`.
-/

namespace Diagram

namespace PD

/-- The number of parallel copies drawn of the strand through the dart `d`, when the component
`i` of the diagram is drawn `m i` times. -/
def strandMult (D : PD) (m : D.Component → ℕ) (d : D.Dart) : ℕ := m (D.componentOf d)

/-- A crossing of the diagram is kept in the cable when each of its two strands is drawn at least
once. -/
def InCable (D : PD) (m : D.Component → ℕ) (c : D.Crossing) : Prop :=
  0 < D.strandMult m (c, 0) ∧ 0 < D.strandMult m (c, 1)

instance instDecidableInCable (D : PD) (m : D.Component → ℕ) (c : D.Crossing) :
    Decidable (D.InCable m c) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The search for the next crossing kept in the cable along a strand, with a bound on the number
of crossings passed. -/
def nextInCableAux (D : PD) (m : D.Component → ℕ) : ℕ → D.Dart → D.Dart
  | 0, d => D.edge d
  | f + 1, d =>
    if D.InCable m (D.edge d).1 then D.edge d else nextInCableAux D m f (D.opp (D.edge d))

/-- The dart at which the strand that leaves its crossing at the dart `d` first arrives at a
crossing kept in the cable: it follows the arc at `d` and runs straight across every crossing that
is not kept. -/
def nextInCable (D : PD) (m : D.Component → ℕ) (d : D.Dart) : D.Dart :=
  D.nextInCableAux m (4 * D.numCrossings) d

/-- The dart of the cable at the position `p`, counted counterclockwise, on the side `d.2` of the
grid of crossings that replaces the crossing `d.1`.  A crossing of the cable is written
`(c, a, b)`: the crossing of the `a`-th copy of the strand through the darts `1` and `3` of `c`
with the `b`-th copy of the strand through the darts `0` and `2`. -/
def cableEntry (D : PD) (m : D.Component → ℕ) (d : D.Dart) (p : ℕ) :
    (D.Crossing × ℕ × ℕ) × ZMod 4 :=
  if d.2 = 0 then ((d.1, 0, p), 0)
  else if d.2 = 1 then ((d.1, p, D.strandMult m (d.1, 0) - 1), 1)
  else if d.2 = 2 then
    ((d.1, D.strandMult m (d.1, 1) - 1, D.strandMult m (d.1, 0) - 1 - p), 2)
  else ((d.1, D.strandMult m (d.1, 1) - 1 - p, 0), 3)

/-- The end of the arc of the cable that leaves the grid of the crossing `d.1` at the position
`p`, counted counterclockwise, of its side `d.2`: the arc runs beside the strand of the diagram
that leaves at `d`, up to the next crossing that is kept, where the order of the parallel arcs,
counted counterclockwise, is reversed. -/
def cableExit (D : PD) (m : D.Component → ℕ) (d : D.Dart) (p : ℕ) :
    (D.Crossing × ℕ × ℕ) × ZMod 4 :=
  D.cableEntry m (D.nextInCable m d) (D.strandMult m d - 1 - p)

/-- The arcs of the cable, on the darts of the crossings `(c, a, b)`.  Inside the grid of `c` the
dart `0` of `(c, a, b)` is joined to the dart `2` of `(c, a - 1, b)` and the dart `1` of
`(c, a, b)` to the dart `3` of `(c, a, b + 1)`; the darts on the four sides of the grid are joined
to the grids of the next crossings that are kept along the strands of the diagram. -/
def cableEdge (D : PD) (m : D.Component → ℕ) (x : (D.Crossing × ℕ × ℕ) × ZMod 4) :
    (D.Crossing × ℕ × ℕ) × ZMod 4 :=
  if x.2 = 0 then
    if 0 < x.1.2.1 then ((x.1.1, x.1.2.1 - 1, x.1.2.2), 2)
    else D.cableExit m (x.1.1, 0) x.1.2.2
  else if x.2 = 1 then
    if x.1.2.2 + 1 < D.strandMult m (x.1.1, 0) then ((x.1.1, x.1.2.1, x.1.2.2 + 1), 3)
    else D.cableExit m (x.1.1, 1) x.1.2.1
  else if x.2 = 2 then
    if x.1.2.1 + 1 < D.strandMult m (x.1.1, 1) then ((x.1.1, x.1.2.1 + 1, x.1.2.2), 0)
    else D.cableExit m (x.1.1, 2) (D.strandMult m (x.1.1, 0) - 1 - x.1.2.2)
  else
    if 0 < x.1.2.2 then ((x.1.1, x.1.2.1, x.1.2.2 - 1), 1)
    else D.cableExit m (x.1.1, 3) (D.strandMult m (x.1.1, 1) - 1 - x.1.2.1)

/-- The triples `(c, a, b)` that name crossings of the cable: `a` is smaller than the number of
copies of the strand through the darts `1` and `3` of `c`, and `b` smaller than the number of
copies of the strand through the darts `0` and `2`. -/
def CableValid (D : PD) (m : D.Component → ℕ) (t : D.Crossing × ℕ × ℕ) : Prop :=
  t.2.1 < D.strandMult m (t.1, 1) ∧ t.2.2 < D.strandMult m (t.1, 0)

instance instDecidableCableValid (D : PD) (m : D.Component → ℕ) (t : D.Crossing × ℕ × ℕ) :
    Decidable (D.CableValid m t) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The numbering of the crossings of the cable: the crossing with the number `x` is the crossing
`(c, a, b)` of the grid that replaces the crossing `c` of the diagram. -/
def cableCode (D : PD) (m : D.Component → ℕ) :
    Fin (∑ c : D.Crossing, D.strandMult m (c, 1) * D.strandMult m (c, 0)) ≃
      (c : D.Crossing) × (Fin (D.strandMult m (c, 1)) × Fin (D.strandMult m (c, 0))) :=
  finSigmaFinEquiv.symm.trans (Equiv.sigmaCongrRight fun _ => finProdFinEquiv.symm)

/-- The triple `(c, a, b)` of the crossing of the cable with the number `x`. -/
def cableTriple (D : PD) (m : D.Component → ℕ)
    (x : Fin (∑ c : D.Crossing, D.strandMult m (c, 1) * D.strandMult m (c, 0))) :
    D.Crossing × ℕ × ℕ :=
  ((D.cableCode m x).1, ((D.cableCode m x).2.1 : ℕ), ((D.cableCode m x).2.2 : ℕ))

/-- The number of the crossing `(c, a, b)` of the cable; a triple that does not name a crossing
is given the number `x₀`. -/
def cableLabel (D : PD) (m : D.Component → ℕ)
    (x₀ : Fin (∑ c : D.Crossing, D.strandMult m (c, 1) * D.strandMult m (c, 0)))
    (t : D.Crossing × ℕ × ℕ) :
    Fin (∑ c : D.Crossing, D.strandMult m (c, 1) * D.strandMult m (c, 0)) :=
  if h : D.CableValid m t then
    (D.cableCode m).symm ⟨t.1, ⟨t.2.1, h.1⟩, ⟨t.2.2, h.2⟩⟩
  else x₀

/-- The arcs of the cable on the darts of its numbered crossings: the dart `d.2` of the crossing
with the number `d.1` is joined to the dart that `Diagram.PD.cableEdge` gives for the triple of
that crossing. -/
def cableArc (D : PD) (m : D.Component → ℕ)
    (d : Fin (∑ c : D.Crossing, D.strandMult m (c, 1) * D.strandMult m (c, 0)) × ZMod 4) :
    Fin (∑ c : D.Crossing, D.strandMult m (c, 1) * D.strandMult m (c, 0)) × ZMod 4 :=
  (D.cableLabel m d.1 (D.cableEdge m (D.cableTriple m d.1, d.2)).1,
    (D.cableEdge m (D.cableTriple m d.1, d.2)).2)

end PD

end Diagram
