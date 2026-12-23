/-
Properly embedded discs in the exterior of a knot.
-/
import Canon.Bridge.Proofs.Knot.ExteriorInjective
import Canon.Bridge.Proofs.Knot.SphereUnknot
import Canon.Lemmas.Knot.UnknotEssentialDisc
import Canon.Lemmas.Manifold3.Compressible
import Canon.Lemmas.Manifold3.EssentialDiscTorus
import Canon.Lemmas.Manifold3.IncompressibleExclusions

/-!
# Properly embedded discs in the exterior of a knot

Hass, Lagarias and Pippenger (p. 9) define properly embedded surfaces and essential discs in order
to recognise the unknot: their Lemma 4.1 says that the exterior of a knot of the 3-sphere contains
an essential disc exactly when the knot is unknotted.  This is proved here for
`Manifold3.IsProperDisc` and `Manifold3.IsEssentialDisc`.

## Main results

* `Checks.KnottedDisc.boundsDisk_of_isProperDisc`: in the exterior of a knotted knot the boundary
  of every properly embedded disc bounds a disc on the boundary torus.
* `Checks.KnottedDisc.exists_isEssentialDisc_iff`: there is an essential disc exactly when the
  knot is isotopic to the unknot.
-/

open Metric Manifold3
open scoped Manifold

namespace Checks.KnottedDisc

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (N : Knot.Tube K)

/-- **The exterior of a knotted knot has no essential disc**: the boundary of every properly
embedded disc bounds a disc on the boundary torus of the exterior. -/
theorem boundsDisk_of_isProperDisc (hK : ¬ K.IsotopicB Knot.unknot.toSphere) {D : Set N.exterior}
    (hD : IsProperDisc D) :
    Surface.BoundsDisk (X := ↥(TopManifold.boundary 3 N.exterior)) (Subtype.val ⁻¹' D) := by
  have hinj := N.isPi1Injective_boundary_exterior_of_not_isUnknot
    fun h => hK (Knot.Link.isotopicB_unknot_toSphere_iff_isUnknotInSphere.2 h)
  have hloop := hinj.isLoopContractible.isLoopIncompressible_of_torus
    N.nonempty_homeomorph_boundary_exterior_knot
  by_contra hb
  exact isLoopIncompressible_boundary_iff_not_exists_isEssentialDisc.1 hloop ⟨D, hD, hb⟩

/-- **The exterior of a knot contains an essential disc exactly when the knot is unknotted.** -/
theorem exists_isEssentialDisc_iff :
    (∃ D : Set N.exterior, IsEssentialDisc D) ↔ K.IsotopicB Knot.unknot.toSphere :=
  ⟨fun ⟨_, hD, hb⟩ => by_contra fun hK => hb (boundsDisk_of_isProperDisc N hK hD),
    N.exists_isEssentialDisc_exterior_of_isotopic_unknot⟩

end Checks.KnottedDisc
