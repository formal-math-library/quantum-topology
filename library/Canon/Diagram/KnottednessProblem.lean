/-
The knottedness problem: does a knot diagram represent a non-trivial knot?
-/
import Canon.Diagram.KnotDiagram
import Canon.Diagram.Unknotted

/-!
# The knottedness problem

The knottedness problem is the decision problem on knot diagrams that asks whether the knot drawn
by the diagram is knotted.  An instance is a knot diagram, given by its code: a term `D` of
`Diagram.PD` with `D.IsKnotDiagram`.  The problem is recorded by the set of its instances with
answer yes.

## Main definitions

* `Diagram.knottednessProblem`: the set of the knot diagrams that are not unknotted.
-/

namespace Diagram

/-- The knottedness problem, as the set of its instances with answer yes.  The instances are the
knot diagrams, given by their codes, and the answer on a knot diagram `D` is yes when `D` is not
unknotted, and no when it is unknotted.

See more: lackenby-certification-knottedness p.1
See more: lackenby-certification-knottedness p.1
Convention: a decision problem is recorded by the type of its instances and the set of the instances with answer yes; an instance is a code `D : Diagram.PD` with `D.IsKnotDiagram`. -/
def knottednessProblem : Set {D : PD // D.IsKnotDiagram} :=
  {D | ¬ D.1.IsUnknotted}

end Diagram
