import Canon.Knot.Exterior
import Canon.Bridge.Proofs.Manifold3.EssentialTorus
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.TubeExteriorCusped
import Canon.Other.Proofs.Lemmas.Knot.CompositeExterior.Model
import Canon.Other.Proofs.Knot.Hyperbolization.Proofs

/-!
# Knot exteriors in the two parts of the library

An exterior in the sense of `Knot.IsExterior` is the exterior of a tube of the other part of the library, so
its essential tori are those of a companion torus theorem.

## Main results

* `Knot.IsExterior.exists_isTube`: an exterior is `Canon.knotExterior` of a tube.
* `Knot.IsExterior.exists_isEssentialTorus_iff_other`: an exterior has an essential torus exactly
  when the knot is a satellite knot of the other part of the library.
-/

open Set Topology

namespace Knot

/-- An exterior of a knot is the exterior of a tube of the other part of the library about the knot. -/
theorem IsExterior.exists_isTube {K E : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hE : IsExterior K E) :
    ∃ τ : Canon.SolidTorus → Canon.SphereThree,
      Canon.IsTube τ ∧ Canon.tubeCore τ = K ∧ E = Canon.knotExterior τ := by
  obtain ⟨ν, hν, hK, rfl⟩ := hE
  refine ⟨fun p => ν (p.1, p.2), ⟨ν, hν, fun p => rfl⟩, ?_, ?_⟩
  · rw [← hK]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, rfl, rfl⟩
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      exact ⟨z, by simp [Canon.SolidTorus.core, show w = 0 from hw]⟩
  · simp only [Canon.tubeExterior, iUnion_const, compl_inj_iff]
    ext x
    constructor
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      exact ⟨(z, ⟨w, mem_closedBall_zero_iff.2 hw.le⟩), hw, rfl⟩
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      exact ⟨(z, w), hw, rfl⟩

/-- An exterior of a knot contains an essential torus exactly when the knot is a satellite knot in
the sense of the other part of the library. -/
theorem IsExterior.exists_isEssentialTorus_iff_other
    {K E : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hE : IsExterior K E) :
    (∃ T : Set E, Manifold3.IsEssentialTorus T) ↔ Canon.IsSatelliteKnot K := by
  obtain ⟨τ, hτ, hK, rfl⟩ := hE.exists_isTube
  have := hτ.compactSpace_knotExterior
  have hM := hτ.isTopologicalManifoldWithBoundary_knotExterior Canon.manifoldInterior_sphereThree
  rw [← Canon.exists_essentialTorus_iff_isSatelliteKnot_proved hτ hK]
  exact exists_congr fun T =>
    Manifold3.isEssentialTorus_iff_isEssentialTorus (TopManifold.IsTopologicalManifold.ofOther hM)

end Knot
