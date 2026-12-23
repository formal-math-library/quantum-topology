/-
The unknotting problem: is a link diagram a knot diagram, and unknotted?
-/
import Canon.Diagram.CrossingMeasure
import Canon.Diagram.KnotDiagram
import Canon.Diagram.Unknotted

/-!
# The unknotting problem

The unknotting problem is the decision problem on link diagrams that asks whether the diagram is
a knot diagram and is unknotted; the size of a diagram is its crossing measure.  An instance is a
link diagram, given by its code: a term `D` of `Diagram.PD`.  The problem is recorded by the set
of its instances with answer yes together with its size function.

## Main definitions

* `Diagram.unknottingProblem`: the pair of the set of the link diagrams that are unknotted knot
  diagrams and of the function sending a link diagram to its crossing measure.
-/

namespace Diagram

/-- The unknotting problem, as the pair of the set of its instances with answer yes and of its
size function.  The instances are the link diagrams, given by their codes.  The answer on a link
diagram `D` is yes when `D` is a knot diagram and is unknotted.  The size of `D` is its crossing
measure: the number of crossings plus the number of connected components of the diagram minus
one.

See more: hass-lagarias-pippenger-complexity p.4
See more: hass-lagarias-pippenger-complexity p.5
See more: hass-lagarias-pippenger-complexity p.4
See more: hass-lagarias-pippenger-complexity p.5
Convention: a decision problem is recorded by the type of its instances, the set of the instances with answer yes and the size function; an instance is a code `D : Diagram.PD`; the size is an integer, which is -1 on the empty diagram. -/
def unknottingProblem : Set PD × (PD → ℤ) :=
  ({D | D.IsKnotDiagram ∧ D.IsUnknotted}, fun D => D.crossingMeasure)

end Diagram
