/-
A smooth knot of the 3-sphere is knotted exactly when its genus is positive.
-/
import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Bridge.Proofs.Knot.Satellite
import Canon.Bridge.Proofs.Knot.SphereUnknot
import Canon.Lemmas.Knot.OpenBookSeifert
import Canon.Lemmas.Knot.SeifertDisc
import Canon.Lemmas.Knot.SeifertExistence
import Canon.Lemmas.Knot.SeifertIsotopy

/-!
# Knotted curves, orientation and genus

A tame curve of the 3-sphere is knotted when no homeomorphism of the sphere maps it onto a round
circle.  In the classical definition the homeomorphism has to preserve the orientation, and the
trivial knot is the only knot of genus zero.  Both agree with the definition of the library.

## Main results

* `Checks.KnottedGenus.isKnotted_iff_not_ambientIsotopic`
* `Checks.KnottedGenus.isKnotted_carrier_iff_genus_ne_zero`
-/

open Knot Metric Set
open scoped Manifold

namespace Checks.KnottedGenus

/-- **Orientation does not matter.** A tame curve is knotted exactly when no homeomorphism of the
sphere that is isotopic to the identity maps it onto the round circle. -/
theorem isKnotted_iff_not_ambientIsotopic {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    IsKnotted C ↔ IsTame C ∧ ¬ AmbientIsotopic sphereUnknot C := by
  rw [isKnotted_iff_not_isUnknotInSphere, isTame_iff_isTameKnot, isUnknotInSphere_iff]

/-- The image of a smooth knot of the sphere is tame. -/
theorem isTame_carrier (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsTame K.carrier := by
  obtain ⟨T⟩ := Tube.nonempty_sphere K
  refine IsTame.of_isEmbedding ((T.isOpenEmbedding_circleTube 0).isEmbedding.comp
    (Topology.IsEmbedding.id.prodMap Topology.IsEmbedding.subtypeVal)) ?_
  have h : K.carrier = range fun w => T.circleTube 0 (w, 0) :=
    (iSup_unique _).trans (T.range_circleTube_core 0).symm
  rw [h]
  ext x
  exact ⟨fun ⟨p, hp, hx⟩ => ⟨p.1, by rw [← hx]; exact congrArg _ (Prod.ext rfl hp.symm)⟩,
    fun ⟨w, hw⟩ => ⟨(w, ⟨0, by simp⟩), rfl, hw⟩⟩

/-- **The trivial knot is the only knot of genus zero.** A smooth knot of the sphere is knotted
exactly when its genus is positive. -/
theorem isKnotted_carrier_iff_genus_ne_zero
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsKnotted K.carrier ↔ genus K ≠ 0 := by
  refine ⟨fun h hg => ?_, fun hg => ?_⟩
  · obtain ⟨F, hF⟩ := exists_isSeifertSurface_sphere K
    have h' := coarseEquivalent_unknot_toSphere_of_genus_eq_zero hF hg
    rw [OpenBook.carrier_unknot_toSphere_eq_sphereUnknot] at h'
    exact h.2 h'
  · refine isKnotted_iff_not_ambientIsotopic.2 ⟨isTame_carrier K, fun h => hg ?_⟩
    rw [genus_eq_of_isotopic_sphere (Link.isotopicB_unknot_toSphere_iff_isUnknotInSphere.2
      (isUnknotInSphere_iff.2 h)), OpenBook.genus_unknot_toSphere]

end Checks.KnottedGenus
