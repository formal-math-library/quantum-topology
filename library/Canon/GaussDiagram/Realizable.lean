/-
Realizable Gauss diagrams, and chains of Reidemeister moves through realizable Gauss diagrams.
-/
import Canon.GaussDiagram.Reidemeister
import Canon.Virtual.GaussDiagramOf

/-!
# Realizable Gauss diagrams

A Gauss diagram is realizable if it is a Gauss diagram of a plane diagram.  The Reidemeister moves
on Gauss diagrams make sense for all Gauss diagrams, so a chain of moves between two realizable
Gauss diagrams may pass through Gauss diagrams that are not realizable.  The relation
`GaussDiagramB.RealizableEquiv` holds between two Gauss diagrams that are joined by a chain of
moves all of whose diagrams are realizable.

## Main definitions

* `GaussDiagramB.IsRealizable`: the Gauss diagram comes from a plane diagram.
* `GaussDiagramB.RealizableEquiv.ChainThrough`: two Gauss diagrams are joined by a chain of
  Reidemeister moves on Gauss diagrams that goes only through diagrams with a given property.
* `GaussDiagramB.RealizableEquiv`: two Gauss diagrams are joined by a chain of Reidemeister moves
  on Gauss diagrams that goes only through realizable diagrams.
-/

namespace GaussDiagramB

variable {n : ℕ}

/-- A Gauss diagram is realizable: it is a Gauss diagram of some plane diagram.  A realizable
Gauss diagram on one circle comes from a plane knot diagram.

See more: cdm-vassiliev-book p.34
Convention: a realizable Gauss diagram on `n` circles comes from a plane diagram with `n` components, its circle `i` being the parametrizing circle of the component `i`; the knot case of the source is `n = 1`. -/
def IsRealizable (G : GaussDiagramB n) : Prop :=
  ∃ D : Diagram.PlaneDiagram n, D.HasGaussDiagram G

/-- The Gauss diagrams `D` and `D'` are joined by a finite chain of renumberings and Reidemeister
moves on Gauss diagrams, each applied in either direction, that goes only through diagrams with
the property `P`: the two ends of the chain and all the diagrams between them have it. -/
def RealizableEquiv.ChainThrough (P : GaussDiagramB n → Prop) (D D' : GaussDiagramB n) : Prop :=
  P D ∧ P D' ∧ Relation.EqvGen (fun A B => P A ∧ P B ∧ VirtualEquiv.Step A B) D D'

/-- The Gauss diagrams `D` and `D'` are joined by a finite chain of renumberings and Reidemeister
moves on Gauss diagrams, each applied in either direction, that goes only through realizable
diagrams: the two ends of the chain and all the diagrams between them are realizable.

See more: cdm-vassiliev-book p.35
Convention: the chain is one of the chains that define `GaussDiagramB.VirtualEquiv`, with the same renumberings and oriented versions of the moves. -/
def RealizableEquiv (D D' : GaussDiagramB n) : Prop :=
  RealizableEquiv.ChainThrough IsRealizable D D'

end GaussDiagramB
