/-
The Jones unknot conjecture and its verification for knots with few crossings: statements.
-/
import Canon.Diagram.Presents
import Canon.Knot.CrossingNumber
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.LinkPoly.Jones

/-!
# The Jones polynomial and the unknot

The Jones unknot conjecture says that a knot in the 3-sphere whose Jones polynomial is `1` is the
unknot.  It is known for knots with at most `22` crossings.

The Jones polynomial of a knot is computed from a diagram of the knot, so both statements speak of
an arbitrary diagram: if some diagram of `K` has Jones polynomial `1`, then `K` is trivial.  A
diagram is an oriented code `(P, o)` with `P.IsDiagramOfSphere o K`, and the unknot of the
3-sphere is the image `Knot.unknot.toSphere` of the round plane circle.
-/

open scoped Manifold

namespace JonesUnknot

/-- The Jones unknot conjecture.  Let `K` be a knot in the 3-sphere.  If the Jones polynomial of
`K`, computed from any diagram `(P, o)` of `K`, is the constant Laurent polynomial `1`, then `K`
is the unknot: it is isotopic to the standard unknotted circle of the 3-sphere.  The knot has
diagrams, and they all have the same Jones polynomial (`JonesUnknot.existsUnique_jones`).

First proved or stated (we believe): Lickorish, Millett (1987), A polynomial invariant of oriented links [posed as a question]; Anstee, Przytycki, Rolfsen (1989), Knot polynomials and generalized mutation [posed as a question]; Jones (2000), Ten problems [listed as a problem].
Catalogue: qt-thm-newst-070 -/
theorem isotopic_unknot_of_jones_eq_one
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K)
    (hV : LinkPoly.jones P o = 1) :
    K.IsotopicB Knot.unknot.toSphere :=
  sorry

/-- The Jones polynomial detects the unknot among the knots with at most `22` crossings.  Let `K`
be a knot in the 3-sphere whose crossing number is at most `22`; the crossing number is that of a
knot `L` in `ℝ³` which represents `K`, that is whose image in the sphere is isotopic to `K`.  If
the Jones polynomial of `K`, computed from any diagram `(P, o)` of `K`, is the constant `1`, then
`K` is the unknot.  The crossing number of `L` is the least number of crossings of a diagram of `K`
(`JonesUnknot.isLeast_crossingNumber`), and all diagrams of `K` have the same Jones polynomial
(`JonesUnknot.existsUnique_jones`).

First proved or stated (we believe): Tuzun, Sikora (2016), Verification of the Jones unknot conjecture up to 22 crossings.
Catalogue: qt-thm-jones-unknot-conjecture-up-to-22-crossings -/
theorem isotopic_unknot_of_jones_eq_one_of_crossingNumber_le
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hL : K.IsotopicB L.toSphere) (hc : Knot.crossingNumber L ≤ 22)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K)
    (hV : LinkPoly.jones P o = 1) :
    K.IsotopicB Knot.unknot.toSphere :=
  sorry

end JonesUnknot
