/-
Reduced Khovanov cohomology detects the unknot: statement.
-/
import Canon.Diagram.Presents
import Canon.Khovanov.Reduced
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Mathlib.Algebra.DirectSum.Basic

/-!
# Khovanov cohomology detects the unknot

Kronheimer and Mrowka proved that a knot in the 3-sphere is trivial exactly when its reduced
Khovanov cohomology, an abelian group, is infinite cyclic.

The reduced Khovanov cohomology of a knot is computed from a diagram of the knot with a marked
point.  Accordingly the statement says that the knot has a diagram, and it speaks of every diagram
and every marked arc: a diagram is an oriented code `(P, o)` with `P.IsDiagramOfSphere o K`, the
marked point lies on an arc `p : P.Edge`, and the group is the direct sum of the bigraded groups
`KhovanovB.reducedHomology ℤ P o p i j` over all bidegrees `(i, j)`.  The unknot of the 3-sphere is
the image `Knot.unknot.toSphere` of the round plane circle.
-/

open scoped Manifold

namespace KhovanovB

/-- **Reduced Khovanov cohomology detects the unknot** (Kronheimer and Mrowka).  Let `K` be a knot
in the 3-sphere.  Then `K` has a diagram, and for every diagram `(P, o)` of `K` and every arc `p`
of the diagram, on which the marked point is placed: `K` is the unknot, that is, isotopic to the
standard unknotted circle of the 3-sphere, if and only if the reduced Khovanov cohomology of the
marked diagram with integer coefficients, the direct sum of its groups over all bidegrees, is
isomorphic to the group of integers.

Catalogue: qt-thm-khovanov-cohomology-detects-the-unknot
First proved or stated (we believe): Kronheimer, Mrowka (2011), Khovanov homology is an unknot-detector. -/
theorem isotopic_unknot_iff_reducedHomology_addEquiv_int
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOfSphere o K) ∧
      ∀ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOfSphere o K → ∀ p : P.Edge,
        (K.IsotopicB Knot.unknot.toSphere ↔
          Nonempty ((DirectSum (ℤ × ℤ) fun ij => reducedHomology ℤ P o p ij.1 ij.2) ≃+ ℤ)) :=
  sorry

end KhovanovB
