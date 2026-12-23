import Canon.Bridge.Proofs.Export.Knot.IteratedTorusBranches
import Canon.Export.Knot.IteratedTorusSlopes.Statements

/-!
# The slope conjectures for iterated torus knots: proof
-/

open scoped Manifold

namespace Export

/-- An iterated torus knot satisfies the slope conjecture, and it and its mirror image satisfy
the strong slope conjecture branch by branch.

Route: the knot becomes an iterated torus knot of the older definitions
(`Knot.IsIteratedTorusKnot.toOther`), whose branches are all realised by surfaces by induction
along the cablings (`Canon.Knot.IsIteratedTorusKnot.isRealizedEverywhere`, the core of the older
theorem on slope conjectures); `Canon.Knot.IsRealizedEverywhere.slopeConjectures` deduces the slope conjectures from this. The mirror image gets the surfaces of the lowest degree by reflection
(`Knot.HasMinDegreeSurfaces.hasMaxDegreeSurfaces_sphereMirror`). -/
theorem slopeConjectures_of_isIteratedTorusKnot_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : Knot.IsIteratedTorusKnot K) :
    Knot.SatisfiesSlopeConjecture K ∧ Knot.SatisfiesStrongSlopeConjectureBranchwise K ∧
      Knot.SatisfiesStrongSlopeConjectureBranchwise K.sphereMirror :=
  iteratedTorusKnot_slopeConjectures h

end Export
