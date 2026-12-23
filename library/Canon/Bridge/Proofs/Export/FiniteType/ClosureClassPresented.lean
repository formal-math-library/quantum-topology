import Canon.Bridge.Proofs.Export.FiniteType.ClosureSurgery.Basic
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.ClosureClassMoves

/-!
# Classes of closed braids through the manifolds that they present

A braid with numbers presents a class of homology spheres exactly when it presents, among all
closed oriented manifolds, a homology sphere of that class.

## Main results

* `Export.isClosureClass_iff_presented`
-/

noncomputable section

open Canon Canon.BraidGroup

namespace Export

variable {n : ℕ} {β : Canon.BraidGroup n} {φ : Fin n → ℤ} {c : HomologySphereClass}

/-- The classes of a braid with numbers are those of the homology spheres that it presents. -/
theorem isClosureClass_iff_presented :
    IsClosureClass β φ c ↔ ∃ (X : ClosedOrientedManifold 3)
      (h : IsIntegralHomologySphere X.carrier),
        X ∈ ClosureSurgery.presented β φ ∧ (⟨X, h⟩ : OrientedHomologySphere).toClass = c := by
  constructor
  · rintro ⟨L, ν, hν, v, hv, f, M, hc, hφ, hM, rfl⟩
    exact ⟨M.toClosedOrientedManifold, M.isIntegralHomologySphere,
      ⟨L, ν, hν, v, hv, f, hc, hφ, _, hM, .refl _⟩, rfl⟩
  · rintro ⟨X, h, ⟨L, ν, hν, v, hv, f, hc, hφ, hX⟩, rfl⟩
    have hdet := ClosedOrientedManifold.IsPresentedBy.isUnit_det (M := X) hX h
    obtain ⟨N, hN, hNX⟩ := hX
    obtain ⟨τ, hτ⟩ := SpatialFramedLink.exists_hasTubeFramings ⟨L, v, hv⟩
    obtain ⟨M, ψ, σ, g⟩ := hτ.1.exists_isSurgeryGluing
    have hM : SpatialFramedLink.IsSurgeryPresentation ⟨L, v, hv⟩ M.orientation :=
      ⟨_, SpatialFramedLink.isIsotopicUnoriented_refl _, τ, ψ, σ, hτ, g⟩
    have hHS : IsIntegralHomologySphere M.carrier :=
      SpatialFramedLink.isIntegralHomologySphere_of_isUnit_det hτ g hdet
    refine ⟨L, ν, hν, v, hv, f, ⟨M, hHS⟩, hc, hφ, hM, Quot.sound ?_⟩
    exact (hM.areOrientedHomeomorphic_of_isIsotopicUnoriented hN
      (SpatialFramedLink.isIsotopicUnoriented_refl _)).trans hNX

end Export
