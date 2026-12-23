/-
The coloured Jones polynomials and the unknot: statement.
-/
import Canon.Diagram.Presents
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.LinkPoly.ColoredJones

/-!
# The coloured Jones polynomials and the unknot

It is conjectured that the coloured Jones polynomials together detect the unknot: a knot in the
3-sphere is trivial if and only if each of its coloured Jones polynomials is that of the unknot.

The coloured Jones polynomials of a knot are computed from a diagram of the knot, an oriented code
`(P, o)` with `P.IsDiagramOfSphere o K`.  Every knot has a diagram, and the statement says so for
`K` and for the unknot `Knot.unknot.toSphere`.  The two directions of the equivalence are stated
apart.  If `K` is the unknot, then for every `N ≥ 1` the `N`-th polynomial of every diagram of
`K` equals the `N`-th polynomial of every diagram of the unknot.  And if for every `N ≥ 1` the
`N`-th polynomial of some diagram of `K` equals the `N`-th polynomial of some diagram of the
unknot, then `K` is the unknot.
-/

open scoped Manifold

namespace JonesUnknot

/-- The coloured Jones polynomials detect the unknot (a conjecture).  Let `K` be a knot in the
3-sphere.  Both `K` and the unknot have diagrams.  If `K` is the unknot, that is isotopic to the
standard unknotted circle of the 3-sphere, then for every `N ≥ 1` the `N`-th coloured Jones
polynomial of `K` is that of the unknot: the polynomial computed from any diagram of `K` is the
polynomial computed from any diagram of the unknot.  Conversely, if for every `N ≥ 1` the `N`-th
coloured Jones polynomial computed from some diagram of `K` is the one computed from some diagram
of the unknot, then `K` is the unknot.

First proved or stated (we believe): Murakami, Murakami (2001), The colored Jones polynomials and the simplicial volume of a knot [Vaintrob, Bar-Natan: from the volume conjecture].
Catalogue: qt-cor-a-knot-is-trivial-iff-all-its-colored-jones-polynomials-are -/
theorem isotopic_unknot_iff_coloredJones_eq
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOfSphere o K) ∧
      (∃ (P' : Diagram.PD) (o' : P'.Orientation),
        P'.IsDiagramOfSphere o' Knot.unknot.toSphere) ∧
      (K.IsotopicB Knot.unknot.toSphere →
        ∀ N : ℕ, 1 ≤ N → ∀ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOfSphere o K →
          ∀ (P' : Diagram.PD) (o' : P'.Orientation),
            P'.IsDiagramOfSphere o' Knot.unknot.toSphere →
              LinkPoly.coloredJones P o N = LinkPoly.coloredJones P' o' N) ∧
      ((∀ N : ℕ, 1 ≤ N → ∃ (P : Diagram.PD) (o : P.Orientation) (P' : Diagram.PD)
          (o' : P'.Orientation), P.IsDiagramOfSphere o K ∧
            P'.IsDiagramOfSphere o' Knot.unknot.toSphere ∧
              LinkPoly.coloredJones P o N = LinkPoly.coloredJones P' o' N) →
        K.IsotopicB Knot.unknot.toSphere) :=
  sorry

end JonesUnknot
