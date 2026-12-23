import Canon.Bridge.Proofs.Knot.Cable
import Canon.Bridge.Proofs.Slope.MirrorBranches
import Canon.Bridge.Proofs.Slope.RealizedConjectures

/-!
# The branchwise strong slope conjecture for iterated torus knots and their mirror images

The surfaces that realise the branches of the lowest degree of an iterated torus knot are carried to
its mirror image by the reflection of the 3-sphere.

## Main results

* `Export.iteratedTorusKnot_slopeConjectures`: both conjectures, for the knot and its mirror.
-/

open scoped Manifold

namespace Export

/-- An iterated torus knot satisfies the slope conjecture, and it and its mirror image satisfy
the strong slope conjecture on every branch. -/
theorem iteratedTorusKnot_slopeConjectures
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : Knot.IsIteratedTorusKnot K) :
    Knot.SatisfiesSlopeConjecture K ∧ Knot.SatisfiesStrongSlopeConjectureBranchwise K ∧
      Knot.SatisfiesStrongSlopeConjectureBranchwise K.sphereMirror := by
  obtain ⟨L, hL⟩ := Knot.Link.exists_isotopic_toSphere K
  obtain ⟨hslope, hmax, hmin⟩ := Canon.Knot.IsRealizedEverywhere.slopeConjectures
    (hK.toOther hL).isRealizedEverywhere hL
  exact ⟨hslope, hmax, hmin.hasMaxDegreeSurfaces_sphereMirror⟩

end Export
