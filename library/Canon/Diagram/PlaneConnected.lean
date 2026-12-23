/-
Connected plane diagrams and the trivial knot diagram.
-/
import Canon.Diagram.Plane
import Mathlib.Topology.Connected.Basic

/-!
# Connected diagrams and trivial diagrams

## Main definitions

* `Diagram.PlaneDiagram.IsConnected`: the curves of the diagram form a connected subset of the
  plane.
* `Diagram.PlaneDiagram.IsTrivial`: a knot diagram without crossings.
-/

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-- A plane diagram is connected if the union of its curves is a connected subset of the plane.

See more: coward-lackenby-upper-bound p.1
Convention: a connected set is nonempty, so the empty diagram is not connected. -/
def IsConnected (D : PlaneDiagram n) : Prop :=
  _root_.IsConnected (⋃ i, Set.range (D i))

/-- A knot diagram is trivial if it has no crossings: its curve is a simple closed curve in the
plane.

See more: lackenby-polynomial-reidemeister p.1 -/
def IsTrivial (D : PlaneDiagram 1) : Prop :=
  D.crossings = ∅

end PlaneDiagram

end Diagram
