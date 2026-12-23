/-
Knotted curves of the 3-sphere and orientation-preserving homeomorphisms.
-/
import Canon.Knot.OrientationPreservingEquivalence
import Canon.Knot.Satellite
import Canon.Lemmas.Topology.LocalDegreeDichotomy
import Canon.Lemmas.Topology.SphereOrientationHomotopy

/-!
# Trivial knots and the orientation of the sphere

Two knots of the 3-sphere count as equivalent when a homeomorphism that keeps the orientation of
the sphere maps one onto the other, while `Knot.IsKnotted` admits every homeomorphism.  The
trivial knots are the same.  A homeomorphism of the sphere keeps the orientation, or it does so
after a reflection, and the reflection that changes the sign of the last coordinate leaves the
round circle in place.

## Main results

* `Checks.preservesSphereOrientation_or_trans_reflection`: the alternative for homeomorphisms of
  the 3-sphere.
* `Checks.orientationPreservingEquivalent_sphereUnknot_iff`: the two relations have the same
  trivial knots.
* `Checks.isKnotted_iff_orientationPreserving`: a tame knot is knotted exactly when no homeomorphism
  that keeps the orientation maps it onto the round circle.
-/

open Metric Module Knot

namespace Checks

/-- A homeomorphism of the 3-sphere keeps the orientation, or its composite with a given reflection
does. -/
theorem preservesSphereOrientation_or_trans_reflection
    (g r : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {v : EuclideanSpace ℝ (Fin 4)} (hv : v ≠ 0)
    (hr : ∀ x, (r x : EuclideanSpace ℝ (Fin 4)) =
      (ℝ ∙ v)ᗮ.reflection (x : EuclideanSpace ℝ (Fin 4))) :
    PreservesSphereOrientation g ∨ PreservesSphereOrientation (g.trans r) := by
  have hE : 2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by simp
  set F := Sphere.radialExtension g
  have hc : ContinuousOn F Set.univ := (Sphere.continuous_radialExtension g.continuous).continuousOn
  have hi : Set.InjOn F Set.univ := (Sphere.radialExtension_injective g.injective).injOn
  set R := (ℝ ∙ v)ᗮ.reflection
  have hR : LinearMap.det (R.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _) = -1 :=
    SphereDegree.det_reflection_orthogonal_singleton hv
  refine (LocalDegree.isOrientationPreservingAt_or_comp hE isOpen_univ hc hi (Set.mem_univ 0)
    R hR).imp (fun h => ⟨F, fun p s hs => Sphere.radialExtension_smul g p hs, fun x _ => ?_⟩)
    fun h => ⟨R ∘ F, fun p s hs => ?_, fun x _ => ?_⟩
  · exact LocalDegree.isOrientationPreservingAt_of_isPreconnected hE isOpen_univ hc hi
      isPreconnected_univ subset_rfl (Set.mem_univ _) (Set.mem_univ _) h
  · have h1 : F (s • ((p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))) =
        s • (g p : EuclideanSpace ℝ (Fin 4)) := Sphere.radialExtension_smul g p hs
    exact (congrArg R h1).trans ((map_smul R s _).trans (congrArg _ (hr _).symm))
  · exact LocalDegree.isOrientationPreservingAt_of_isPreconnected hE isOpen_univ
      (R.continuous.comp_continuousOn hc) (fun a ha b hb e => hi ha hb (R.injective e))
      isPreconnected_univ subset_rfl (Set.mem_univ _) (Set.mem_univ _) h

/-- Changing the sign of the last coordinate is a reflection that restricts to a homeomorphism of
the 3-sphere, and this homeomorphism maps the round circle onto itself. -/
theorem exists_lastReflection :
    ∃ r : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ x, (r x : EuclideanSpace ℝ (Fin 4)) =
        (ℝ ∙ EuclideanSpace.single 3 (1 : ℝ))ᗮ.reflection (x : EuclideanSpace ℝ (Fin 4))) ∧
      r '' sphereUnknot = sphereUnknot := by
  set R := (ℝ ∙ EuclideanSpace.single (3 : Fin 4) (1 : ℝ))ᗮ.reflection
  refine ⟨R.toHomeomorph.subtype fun x => ?_, fun x => rfl, ?_⟩
  · simp only [mem_sphere_zero_iff_norm]
    exact (R.norm_map x).symm ▸ Iff.rfl
  · refine (Set.image_congr fun x hx => Subtype.ext ?_).trans (Set.image_id _)
    refine Submodule.reflection_mem_subspace_eq_self ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, EuclideanSpace.inner_single_left]
    simpa using hx.2

/-- A subset of the 3-sphere is mapped onto the round circle by a homeomorphism exactly when it is
mapped onto it by one that keeps the orientation of the sphere. -/
theorem orientationPreservingEquivalent_sphereUnknot_iff
    {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    OrientationPreservingEquivalent C sphereUnknot ↔ CoarseEquivalent C sphereUnknot := by
  refine ⟨fun ⟨g, _, hg⟩ => ⟨g, hg⟩, fun ⟨g, hg⟩ => ?_⟩
  obtain ⟨r, hr, hrU⟩ := exists_lastReflection
  rcases preservesSphereOrientation_or_trans_reflection g r (by simp) hr with h | h
  · exact ⟨g, h, hg⟩
  · exact ⟨g.trans r, h, (Set.image_comp r g C).trans ((congrArg _ hg).trans hrU)⟩

/-- **The trivial knots are those of the oriented sphere.**  A subset of the 3-sphere is knotted
exactly when it is a tame knot that no orientation-preserving homeomorphism of the sphere maps onto
the round circle. -/
theorem isKnotted_iff_orientationPreserving
    {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    IsKnotted C ↔ IsTame C ∧ ¬ OrientationPreservingEquivalent C sphereUnknot := by
  rw [orientationPreservingEquivalent_sphereUnknot_iff]
  rfl

end Checks
