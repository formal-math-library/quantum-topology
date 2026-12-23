/-
Maximal cut systems from smooth circles.
-/
import Canon.Bridge.Proofs.Export.Surgery.SideExtension
import Canon.Lemmas.Manifold.ConnectedSum.BallChart

/-!
# Maximal cut systems from smooth circles

Disjoint smooth circles with connected complement on a closed surface, as many as the genus, are
the curves of a cut system that cannot be extended.

## Main result

* `Surface.exists_cutVertex_of_circles`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ}

/-- Smooth circles with connected complement, as many as the genus, are the curves of a maximal cut
system on a diffeomorphic surface. -/
theorem exists_cutVertex_of_circles {T : Canon.ClosedOrientedManifold 2} [ConnectedSpace T.carrier]
    (hT : Canon.IsSurfaceOfType g 0 T.carrier) (Φ : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.carrier)
    {α : Fin g → Circle → S} (hα : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (α i))
    (hd : Pairwise fun i j => Disjoint (range (α i)) (range (α j)))
    (hc : IsConnected (⋃ i, range (α i))ᶜ) :
    ∃ a : Canon.CutVertex g T.carrier, ∀ i, (a.curve i).range = Φ '' range (α i) := by
  have hemb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (Φ ∘ α i) := fun i =>
    (hα i).diffeomorph_comp Φ
  let c : Fin g → Canon.SimpleClosedCurve (𝓡 2) T.carrier := fun i =>
    Canon.SimpleClosedCurve.ofCircle (Φ ∘ α i) (hemb i)
  have hr : ∀ i, (c i).range = Φ '' range (α i) := fun i =>
    (Canon.SimpleClosedCurve.range_ofCircle (hemb i)).trans (range_comp _ _)
  have hcut : Canon.IsCutSystem c := by
    refine ⟨fun i j hij => ?_, ?_⟩
    · show Disjoint (c i).range (c j).range
      rw [hr, hr]
      exact disjoint_image_of_injective Φ.injective (hd hij)
    · simp only [hr, ← image_iUnion]
      have h := hc.image _ Φ.continuous.continuousOn
      exact (image_compl_eq Φ.bijective (s := ⋃ i, range (α i))) ▸ h
  obtain ⟨Ψ, -⟩ := Canon.StandardSurface.exists_diffeomorph_of_isSurfaceOfType T hT
  have hχ := (Canon.StandardSurface.hasEulerChar_surface g).of_homeomorph Ψ.toHomeomorph.symm
  exact ⟨⟨c, hcut, hcut.not_isPreconnected_compl_sdiff hχ⟩, hr⟩

end Surface
