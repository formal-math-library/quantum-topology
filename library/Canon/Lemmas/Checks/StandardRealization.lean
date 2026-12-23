/-
The standard realisation of a simplicial complex and the realisations by vertex embeddings.
-/
import Canon.AlgebraicTopology.SimplicialComplex.VertexEmbedding
import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Canon.Topology.PiecewiseLinear.Triangulated

/-!
# The standard realisation of a simplicial complex

The standard realisation of a finite simplicial complex is the union, in the coordinate space on
its vertices, of the convex hulls of the basis vectors of its simplices (`image_space_realization`).
More generally a complex is realised by an embedding of its vertices in a real vector space for
which the simplices meet in common faces. The linear map that extends such an embedding carries the
standard realisation bijectively onto this one, simplex by simplex
(`image_convexHull_single`, `bijOn_linearCombination`).
-/

open Set Geometry.SimplicialComplex

namespace Checks.Realization

variable {V : Type*}

/-- The standard realisation is the union of the convex hulls of the basis vectors of the
simplices. -/
theorem space_realization [DecidableEq V] (K : PreAbstractSimplicialComplex V) :
    K.realization.space =
      ⋃ σ ∈ K.faces, convexHull ℝ ((fun v => Finsupp.single v (1 : ℝ)) '' (σ : Set V)) := by
  ext x
  simp only [mem_space_iff, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨σ, hσ, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hs
    exact ⟨σ, hσ, by rwa [Finset.coe_image] at hx⟩
  · rintro ⟨σ, hσ, hx⟩
    exact ⟨_, (image_single_mem_faces_onFinsupp K σ).2 hσ, by rwa [Finset.coe_image]⟩

/-- **The definition in coordinates.** In the space `V → ℝ` on the finitely many vertices the
standard realisation is the union of the convex hulls of the basis vectors of the simplices. -/
theorem image_space_realization [Finite V] [DecidableEq V] (K : PreAbstractSimplicialComplex V) :
    Finsupp.linearEquivFunOnFinite ℝ ℝ V '' K.realization.space =
      ⋃ σ ∈ K.faces, convexHull ℝ ((fun v => Pi.single v (1 : ℝ)) '' (σ : Set V)) := by
  rw [space_realization, image_iUnion₂]
  refine iUnion₂_congr fun σ _ => ?_
  rw [← LinearEquiv.coe_coe, LinearMap.image_convexHull, image_image]
  simp

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {f : V → E}

/-- The linear map that extends a vertex map carries the standard simplex on `σ` onto the convex
hull of the images of the vertices of `σ`. -/
theorem image_convexHull_single (f : V → E) (σ : Set V) :
    Finsupp.linearCombination ℝ f '' convexHull ℝ ((fun v => Finsupp.single v (1 : ℝ)) '' σ) =
      convexHull ℝ (f '' σ) := by
  rw [LinearMap.image_convexHull, image_image]
  simp

/-- **Realisations by vertex embeddings.** The linear map that extends a realising vertex embedding
is a bijection of the standard realisation onto the realisation that the embedding determines. -/
theorem bijOn_linearCombination [DecidableEq V] {K : AbstractSimplicialComplex V}
    (hf : K.IsRealizingEmbedding f) :
    BijOn (Finsupp.linearCombination ℝ f) K.toPreAbstractSimplicialComplex.realization.space
      (K.toGeometric f hf).space := by
  have himage : Finsupp.linearCombination ℝ f ''
      K.toPreAbstractSimplicialComplex.realization.space = (K.toGeometric f hf).space := by
    rw [space_realization, image_iUnion₂]
    ext x
    simp only [image_convexHull_single, mem_space_iff, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨σ, hσ, hx⟩
      exact ⟨_, ⟨σ, hσ, rfl⟩, by simpa using hx⟩
    · rintro ⟨_, ⟨σ, hσ, rfl⟩, hx⟩
      exact ⟨σ, hσ, by simpa using hx⟩
  -- a vector of a simplex is determined by its image
  have hsimplex : ∀ σ ∈ K, ∀ x ∈ convexHull ℝ ((fun v => Finsupp.single v (1 : ℝ)) '' (σ : Set V)),
      ∀ z ∈ convexHull ℝ ((fun v => Finsupp.single v (1 : ℝ)) '' (σ : Set V)),
      Finsupp.linearCombination ℝ f x = Finsupp.linearCombination ℝ f z → x = z := by
    intro σ hσ x hx z hz h
    have hsupp : ∀ y ∈ convexHull ℝ ((fun v => Finsupp.single v (1 : ℝ)) '' (σ : Set V)),
        y ∈ Finsupp.supported ℝ ℝ (σ : Set V) := fun y hy =>
      convexHull_min (by
        rintro _ ⟨v, hv, rfl⟩
        exact Finsupp.single_mem_supported ℝ 1 hv) (Submodule.convex _) hy
    exact linearIndepOn_iffₛ.1 (hf.linearIndependent σ hσ) x (hsupp x hx) z (hsupp z hz) h
  refine ⟨himage ▸ mapsTo_image _ _, ?_, himage.symm.subset⟩
  intro x hx y hy h
  rw [space_realization] at hx hy
  simp only [mem_iUnion, exists_prop] at hx hy
  obtain ⟨σ, hσ, hx⟩ := hx
  obtain ⟨τ, hτ, hy⟩ := hy
  have hmem : Finsupp.linearCombination ℝ f x ∈ convexHull ℝ (f '' (σ ∩ τ : Set V)) := by
    rw [image_inter hf.injective]
    refine hf.inter_subset_convexHull hσ hτ ⟨?_, ?_⟩
    · rw [← image_convexHull_single]
      exact mem_image_of_mem _ hx
    · rw [h, ← image_convexHull_single]
      exact mem_image_of_mem _ hy
  rw [← image_convexHull_single] at hmem
  obtain ⟨z, hz, hzx⟩ := hmem
  rw [hsimplex σ hσ x hx z (convexHull_mono (image_mono inter_subset_left) hz) hzx.symm,
    hsimplex τ hτ y hy z (convexHull_mono (image_mono inter_subset_right) hz) (h ▸ hzx.symm)]

end Checks.Realization
