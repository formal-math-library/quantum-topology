/-
A diagram of one decomposition gives a diagram of every decomposition along the same surface.
-/
import Canon.Bridge.Proofs.Sutured.DecomposedDiagram.BandUniqueness
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.PushforwardBetween

/-!
# Diagrams of decompositions

All decompositions along one surface are diffeomorphic by maps that are standard near the annuli,
so a balanced diagram of one of them gives a diagram of any other with the same surface and
circles.

## Main results

* `Sutured.DecomposingSurface.exists_diagram_of_isDecomposition`
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.DecomposingSurface

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o' : Manifold.Orientation (𝓡∂ 3) M'} {γ' : SuturedManifold o'}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N] [T2Space N] {oN : Manifold.Orientation (𝓡∂ 3) N}
  {γN : SuturedManifold oN}

/-- **A diagram of one decomposition is carried to every other one.** -/
theorem exists_diagram_of_isDecomposition (S : DecomposingSurface γ) (hT : γ.tori = ∅)
    (h : S.IsDecomposition γ') (hγ' : γ'.IsBalanced) (hN : S.IsDecomposition γN)
    (D : BalancedDiagram γN) :
    ∃ (D' : BalancedDiagram γ') (hd : D'.size = D.size) (e : D'.Surface ≃ₜ D.Surface),
      MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e ∧
      (∀ k, e '' range (D'.lower k) = range (D.lower (Fin.cast hd k))) ∧
      ∀ k, e '' range (D'.upper k) = range (D.upper (Fin.cast hd k)) := by
  obtain ⟨p, -, -⟩ := BandUniqueness.exists_picture h
  have hT' : γ'.tori = ∅ := p.tori_eq_empty hT
  obtain ⟨F, hA, hP, hM, hor⟩ := S.exists_homeomorph_of_isDecomposition hT hN h
  have hb : F '' (𝓡∂ 3).boundary N = (𝓡∂ 3).boundary M' := by
    rw [SuturedManifold.boundary_eq_union_annuli γN D.tori_eq_empty,
      SuturedManifold.boundary_eq_union_annuli γ' hT', image_union, image_union, hP, hM, hA]
  -- every boundary component of the model meets an annulus
  have hB : ∀ x ∈ (𝓡∂ 3).boundary N,
      (connectedComponentIn ((𝓡∂ 3).boundary N) x ∩ γN.annuli).Nonempty := fun x hx => by
    obtain ⟨y, hy, hyA⟩ := hγ'.2.2 (F x) (hb.subset (mem_image_of_mem F hx))
    rw [← hb, ← F.image_connectedComponentIn hx] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [← hA, F.injective.mem_set_image] at hyA
    exact ⟨z, hz, hyA⟩
  obtain ⟨Φ, π, ρ, hπ, ho, hP', hM', hA', hstd⟩ :=
    SuturedManifold.exists_diffeomorph_of_homeomorph D.tori_eq_empty hT' hB F hA hP hM hor
  obtain ⟨D', hd, e, he, -, hl, hu⟩ := D.exists_transported Φ ho hP' hM' hA' hT' hπ.2
    (fun i => (ρ i).surjective) hstd
  exact ⟨D', hd, e, he, hl, hu⟩

end Sutured.DecomposingSurface
