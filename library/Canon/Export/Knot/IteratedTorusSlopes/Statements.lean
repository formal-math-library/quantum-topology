import Canon.Knot.Cable
import Canon.Knot.SphereMirror
import Canon.Slope.SlopeConjecture
import Canon.Slope.StrongSlopeConjectureBranchwise

/-!
# The slope conjectures for iterated torus knots
-/

open scoped Manifold

namespace Export

/-- An iterated torus knot satisfies the slope conjecture, and both it and its mirror image
satisfy the strong slope conjecture for every branch of the degree of the coloured Jones
polynomials.

Catalogue: qt-thm-w-export-knot-isiteratedtorusknot-slopeconjectures
Convention: each cabling winds more than once along the knot, and the strong conjecture is taken for both extreme degrees, the lowest being that of the mirror image with the sign changed. -/
theorem slopeConjectures_of_isIteratedTorusKnot
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : Knot.IsIteratedTorusKnot K) :
    Knot.SatisfiesSlopeConjecture K ∧ Knot.SatisfiesStrongSlopeConjectureBranchwise K ∧
      Knot.SatisfiesStrongSlopeConjectureBranchwise K.sphereMirror := sorry

end Export
