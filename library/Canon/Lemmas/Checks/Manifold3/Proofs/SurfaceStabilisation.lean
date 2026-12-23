/-
Stabilisation of a Heegaard surface raises its genus by one.
-/
import Canon.Bridge.Proofs.Heegaard.Stabilise
import Canon.Lemmas.Checks.HeegaardSurface

/-!
# Stabilisation of Heegaard surfaces

A stabilisation of the surface of a Heegaard splitting is the surface of a stabilisation of this
splitting, where the solid torus is drilled from one of the two handlebodies.  Every Heegaard
surface has a stabilisation, and each of them is a Heegaard surface of the next genus.

## Main results

* `Checks.SurfaceStabilisation.iff_of_splitting`: stabilisations in terms of a given splitting.
* `Checks.SurfaceStabilisation.exists_of_isHeegaardSurface`: they exist.
* `Checks.SurfaceStabilisation.isHeegaardSurface_succ`: they raise the genus by one.
-/

open Set
open scoped Manifold ContDiff

namespace Checks.SurfaceStabilisation

open Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {g : ℕ} {H₁ H₂ S T : Set M}

/-- **Stabilisation of a splitting.**  The stabilisations of the surface of a splitting are the
surfaces of the splittings which arise when a solid torus is drilled out of one of the two
handlebodies and attached to the other. -/
theorem iff_of_splitting (h : IsSmoothHeegaardSplitting g H₁ H₂) :
    IsSurfaceStabilisation (H₁ ∩ H₂) T ↔ ∃ K₁ K₂ : Set M,
      (IsStabilisation H₁ H₂ K₁ K₂ ∨ IsStabilisation H₂ H₁ K₁ K₂) ∧ K₁ ∩ K₂ = T := by
  constructor
  · rintro ⟨g', A₁, A₂, K₁, K₂, hA, hS, hK, hT⟩
    refine ⟨K₁, K₂, ?_, hT⟩
    rcases HeegaardSurface.eq_or_eq h hA hS.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl hK, Or.inr hK]
  · rintro ⟨K₁, K₂, hK | hK, hT⟩
    exacts [⟨g, H₁, H₂, K₁, K₂, h, rfl, hK, hT⟩,
      ⟨g, H₂, H₁, K₁, K₂, h.symm, inter_comm H₂ H₁, hK, hT⟩]

/-- Every Heegaard surface has a stabilisation. -/
theorem exists_of_isHeegaardSurface (h : IsHeegaardSurface g S) :
    ∃ T, IsSurfaceStabilisation S T := by
  obtain ⟨H₁, H₂, h, rfl⟩ := h
  obtain ⟨K₁, K₂, hK⟩ := Bridge.exists_isStabilisation h
  exact ⟨K₁ ∩ K₂, g, H₁, H₂, K₁, K₂, h, rfl, hK, rfl⟩

/-- **The genus.**  In a closed connected orientable three-manifold, a stabilisation of a Heegaard
surface of genus `g` is a Heegaard surface of genus `g + 1`. -/
theorem isHeegaardSurface_succ [CompactSpace M] [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡 3) M) (h : IsHeegaardSurface g S)
    (hT : IsSurfaceStabilisation S T) : IsHeegaardSurface (g + 1) T := by
  obtain ⟨H₁, H₂, h, rfl⟩ := h
  obtain ⟨K₁, K₂, hK | hK, rfl⟩ := (iff_of_splitting h).1 hT
  exacts [⟨K₁, K₂, Bridge.isSmoothHeegaardSplitting_of_isStabilisation o h hK, rfl⟩,
    ⟨K₁, K₂, Bridge.isSmoothHeegaardSplitting_of_isStabilisation o h.symm hK, rfl⟩]

end Checks.SurfaceStabilisation
