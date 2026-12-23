import Canon.Jacobi.MixedDiagram

/-!
# The legs of a mixed diagram

In a mixed tangle Jacobi diagram the univalent vertices that hang free, off the skeleton, are
called its legs; they are the vertices that carry a label.

## Main definitions

* `Jacobi.MixedDiagram.IsLeg D l`: the end `l` of the mixed diagram `D` is a leg.
-/

namespace Jacobi

/-- A leg of a mixed tangle Jacobi diagram `D`: a univalent vertex of `D` that does not lie on
the skeleton. The ends `l : L` of the part of `D` off the skeleton are of two sorts: an end
placed on a component of the skeleton, an interval or a circle, is a vertex of `D` on that
component, where an edge meets the skeleton, and an end placed at a label `y` is a univalent
vertex off the skeleton, which carries the label `y`. The legs are the ends of the second sort.

See more: cdm-vassiliev-book p.156
See more: cdm-vassiliev-book p.156
Convention: the boundary points of the skeleton, which are univalent vertices on the skeleton, are not recorded in `Jacobi.MixedDiagram`; so the univalent vertices off the skeleton are exactly the ends that carry a label. -/
def MixedDiagram.IsLeg {I C Y V L : Type*} (D : MixedDiagram I C Y V L) (l : L) : Prop :=
  ∃ y : Y, D.place l = Sum.inr y

end Jacobi
