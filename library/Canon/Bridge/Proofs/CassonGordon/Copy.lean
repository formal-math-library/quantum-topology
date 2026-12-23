/-
Discs, weak reducibility and incompressible surfaces carried along diffeomorphisms.
-/
import Canon.Lemmas.Surface.DiscType
import Canon.Manifold3.WeakReducibility
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The notions of the theorem of Casson and Gordon along diffeomorphisms

A diffeomorphism, possibly between universes, carries essential discs, reducible and weakly
reducible pairs of pieces and closed incompressible surfaces to the same.

## Main results

* `Manifold3.IsReducibleSplitting.image`, `Manifold3.IsWeaklyReducibleSplitting.image`
* `Manifold3.IsClosedIncompressibleSurface.image`
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A smooth disc goes to one. -/
theorem IsSmoothDisc.image {D C : Set M} (h : IsSmoothDisc D C) (e : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) :
    IsSmoothDisc (e '' D) (e '' C) := by
  obtain ⟨f, ⟨U, hUo, hU, hf⟩, hi, hd, hD, hC⟩ := h
  refine ⟨e ∘ f, ⟨U, hUo, hU, e.contMDiff.comp_contMDiffOn hf⟩,
    e.injective.comp_injOn hi, fun z hz => ?_, by rw [image_comp, hD], by rw [image_comp, hC]⟩
  rw [mfderiv_comp z (e.mdifferentiable (by simp) _)
    ((hf.contMDiffAt (hUo.mem_nhds (hU hz))).mdifferentiableAt (by simp))]
  exact (e.mfderivToContinuousLinearEquiv (by simp) (f z)).injective.comp (hd z hz)

/-- A subset of a part bounds a disc there exactly when its image does. -/
theorem boundsDisk_image_iff (e : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (S D : Set M) :
    Surface.BoundsDisk (X := ↥(e '' S)) (Subtype.val ⁻¹' (e '' D)) ↔
      Surface.BoundsDisk (X := ↥S) (Subtype.val ⁻¹' D) := by
  let φ : ↥S ≃ₜ ↥(e '' S) := e.toHomeomorph.image S
  have hφ : φ '' (Subtype.val ⁻¹' D) = Subtype.val ⁻¹' (e '' D) := by
    ext ⟨_, y, hy, rfl⟩
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x, hx, congrArg Subtype.val hxy⟩
    · rintro ⟨x, hx, hxy⟩
      obtain rfl : x = y := e.injective hxy
      exact ⟨⟨x, hy⟩, hx, rfl⟩
  constructor
  · rintro ⟨f, hf, hrim⟩
    exact ⟨φ.symm ∘ f, φ.symm.isEmbedding.comp hf, by
      rw [image_comp, hrim, ← hφ, ← image_comp, φ.symm_comp_self, image_id]⟩
  · rintro ⟨f, hf, hrim⟩
    exact ⟨φ ∘ f, φ.isEmbedding.comp hf, by rw [image_comp, hrim, hφ]⟩

/-- An essential disc goes to one. -/
theorem IsEssentialDiscIn.image {H D : Set M} (h : IsEssentialDiscIn H D)
    (e : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) : IsEssentialDiscIn (e '' H) (e '' D) := by
  have hinj : Function.Injective e := e.injective
  have hfr : e '' frontier H = frontier (e '' H) := e.toHomeomorph.image_frontier H
  refine ⟨?_, image_mono h.2.1, ?_⟩
  · rw [← hfr, ← image_inter hinj]
    exact h.1.image e
  · rw [← hfr, boundsDisk_image_iff]
    exact h.2.2

/-- A reducible pair of pieces goes to one. -/
theorem IsReducibleSplitting.image {H₁ H₂ : Set M} (h : IsReducibleSplitting H₁ H₂)
    (e : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) : IsReducibleSplitting (e '' H₁) (e '' H₂) := by
  obtain ⟨D, E, hD, hE, heq⟩ := h
  refine ⟨_, _, hD.image e, hE.image e, ?_⟩
  have hinj : Function.Injective e := e.injective
  have h₁ : e '' frontier H₁ = frontier (e '' H₁) := e.toHomeomorph.image_frontier H₁
  have h₂ : e '' frontier H₂ = frontier (e '' H₂) := e.toHomeomorph.image_frontier H₂
  rw [← h₁, ← h₂, ← image_inter hinj, ← image_inter hinj, heq]

/-- A weakly reducible pair of pieces goes to one. -/
theorem IsWeaklyReducibleSplitting.image {H₁ H₂ : Set M} (h : IsWeaklyReducibleSplitting H₁ H₂)
    (e : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) : IsWeaklyReducibleSplitting (e '' H₁) (e '' H₂) := by
  obtain ⟨D, E, hD, hE, hdisj⟩ := h
  refine ⟨_, _, hD.image e, hE.image e, ?_⟩
  have hinj : Function.Injective e := e.injective
  have h₁ : e '' frontier H₁ = frontier (e '' H₁) := e.toHomeomorph.image_frontier H₁
  have h₂ : e '' frontier H₂ = frontier (e '' H₂) := e.toHomeomorph.image_frontier H₂
  rw [← h₁, ← h₂, ← image_inter hinj, ← image_inter hinj]
  exact (disjoint_image_iff hinj).2 hdisj

/-- A closed incompressible surface goes to one. -/
theorem IsClosedIncompressibleSurface.image {S : Set M} (h : IsClosedIncompressibleSurface S)
    (e : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) : IsClosedIncompressibleSurface (e '' S) := by
  obtain ⟨hS, ⟨g, hg, htype⟩, hno⟩ := h
  refine ⟨?_, ⟨g, hg, htype.of_homeomorph (e.toHomeomorph.image S)⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Φ, hxΦ, hΦ⟩ := hS x hx
    have hse : ∀ z, e.symm (e z) = z := e.symm_apply_apply
    refine ⟨e.symm.toPartialDiffeomorph.trans Φ,
      ⟨trivial, show e.symm (e x) ∈ Φ.source by rwa [hse]⟩, ?_⟩
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, ⟨⟨-, hys⟩, z, hz, rfl⟩, rfl⟩
      have hys' : e.symm (e z) ∈ Φ.source := hys
      have hzs : z ∈ Φ.source := by rwa [hse] at hys'
      refine ⟨⟨Φ.toPartialEquiv.map_source hys, trivial⟩, ?_⟩
      have := (hΦ.subset ⟨z, ⟨hzs, hz⟩, rfl⟩).2
      show Φ.toPartialEquiv (e.symm (e z)) ∈ _
      rwa [hse]
    · rintro p ⟨⟨hp, -⟩, hp2⟩
      obtain ⟨z, ⟨hzs, hz⟩, rfl⟩ := hΦ.superset ⟨hp, hp2⟩
      exact ⟨e z, ⟨⟨trivial, show e.symm (e z) ∈ Φ.source by rwa [hse]⟩, mem_image_of_mem e hz⟩,
        show Φ.toPartialEquiv (e.symm (e z)) = _ by rw [hse]⟩
  · rintro D ⟨hD, hess⟩
    have hback : e.symm '' (e '' S) = S := e.toHomeomorph.symm_image_image (s := S)
    refine hno (e.symm '' D) ⟨?_, fun hb => hess ?_⟩
    · have h2 := hD.image e.symm
      rwa [image_inter (show Function.Injective e.symm from e.symm.injective), hback] at h2
    · have h2 := (boundsDisk_image_iff e S (e.symm '' D)).2 hb
      rwa [show e '' (e.symm '' D) = D from e.toHomeomorph.image_symm_image (s := D)] at h2

end Manifold3
