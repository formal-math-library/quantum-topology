/-
Reduced Khovanov homology of an oriented link diagram with a marked point, over the integers.
-/
import Canon.Khovanov.Reduced

/-!
# Reduced Khovanov homology with integer coefficients

For an oriented link diagram with a point marked on one of its arcs, the Khovanov complex over
the integers has two smaller models, cut out by the label of the circle through the marked
point in each smoothing: the enhanced states in which that circle carries the label of degree
`-1` span a subcomplex, and the enhanced states in which it carries the label of degree `+1`
give a basis of the quotient by that subcomplex.  The two are isomorphic as complexes, by a map
that moves the quantum degree by two, and the reduced Khovanov complex is either of them with
the quantum grading placed half way between.  Its cohomology is the reduced Khovanov homology.

`KhovanovB.reducedKhovanovHomology D o p i j` is the group of bidegree `(i, j)`, taken from the
quotient model: it is `KhovanovB.reducedHomology` with integer coefficients.  The tests compute
it for the round circle, for diagrams of the unknot with a crossing, for the Hopf link and for
both trefoils, and they prove that the subcomplex model, with quantum degrees raised by one,
has the same homology.
-/

namespace KhovanovB

open Diagram

/-- The reduced Khovanov homology, with integer coefficients, of the link diagram `D` with the
orientation `o` and a marked point on the arc `p`, in homological degree `i` and quantum degree
`j`.  In every smoothing of `D` one circle passes through the marked point.  The reduced complex
is the Khovanov complex of `D` over the integers divided by the subcomplex spanned by the
enhanced states in which this circle carries the label of degree `-1`; it is free on the
enhanced states in which this circle carries the label of degree `+1`, and each of them is
placed in its bidegree in the Khovanov complex of the oriented diagram with the quantum degree
lowered by one.  The group is the cohomology of this complex in bidegree `(i, j)`, the cycles
modulo the boundaries: it is `KhovanovB.reducedHomology` over the ring of integers.  The
subcomplex itself, with quantum degrees raised by one, is an isomorphic complex and gives the
same groups; with this grading the round circle has its reduced homology in bidegree `(0, 0)`.

See more: lipshitz-sarkar-khovanov-homotopy-type p.56
See more: lipshitz-sarkar-khovanov-homotopy-type p.57
Convention: the marked point is given by the arc `p` on which it lies; of the two isomorphic models the quotient is used. -/
def reducedKhovanovHomology (D : PD) (o : D.Orientation) (p : D.Edge) (i j : ℤ) : Type :=
  reducedHomology ℤ D o p i j
deriving AddCommGroup, Module ℤ

end KhovanovB
