/-
The crossing measure of a combinatorial link diagram.
-/
import Canon.Diagram.Basic

/-!
# The crossing measure of a link diagram

The crossing measure is the size of a link diagram used when diagrams are inputs of algorithms:
it counts the crossings and, so that diagrams with many separate parts are not small, the
connected components of the diagram as well.

## Main definitions

* `Diagram.PD.crossingMeasure`: the number of crossings plus the number of connected components
  of the diagram minus one, an integer.
-/

namespace Diagram

namespace PD

/-- The crossing measure of a link diagram: the number of its crossings, plus the number of
connected components of the diagram, minus one, as an integer.  Here the diagram is regarded as a
graph with the crossings as vertices and the arcs as edges: its connected components are the
connected pieces made of crossings and arcs, together with the loops without crossings; these are
not the components of the link.  The diagram made of one loop has crossing measure `0`, and the
empty diagram, with no crossing and no component, has crossing measure `-1`.

See more: hass-lagarias-pippenger-complexity p.8
Convention: the value is an integer, so that the formula also holds on the empty diagram (no crossings, no loops), where it gives -1. -/
def crossingMeasure (D : PD) : ℤ := D.numCrossings + (D.numPieces + D.loops) - 1

end PD

end Diagram
