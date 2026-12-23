import Canon.Geometry.Manifold.ProperlyEmbedded
import Canon.Lemmas.Manifold.PointEmbedding
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Tests of properly embedded submanifolds

* the condition in the two forms of the source: `A ∩ ∂M = ∂A`, and `∂A ⊆ ∂M` together with
  the interior of `A` being disjoint from `∂M`; a properly embedded submanifold maps its
  interior to the interior and its boundary to the boundary;
* examples: a manifold in itself; a submanifold without boundary of a manifold without boundary,
  for instance a point of the line; a union of components, for instance one of two disjoint
  intervals; products, for instance the arc `{0} × [0, 1]` in the strip `ℝ × [0, 1]`;
* a properly embedded submanifold of a manifold without boundary has no boundary;
* non-examples: the interval `[0, 1]` in the line, whose endpoints are not on the boundary of
  the line; a point at an end of the interval `[0, 1]`, an interior point of the submanifold
  lying on the boundary; a constant map of the line, which is not an embedding.
-/

namespace Manifold.ProperlyEmbeddedSanity

open scoped Manifold ContDiff

open Set

section General

variable {E E' H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {A M : Type*} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I ∞ A]
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]

/-- Property (the form `A ∩ ∂M = ∂A` of the source). A smooth embedding `f : A → M` is properly
embedded exactly when the part of its image lying on the boundary of `M` is the image of the
boundary of `A`. -/
theorem isProperlyEmbedded_iff_range_inter_boundary (f : A → M) :
    IsProperlyEmbedded I J f ↔
      IsSmoothEmbedding I J ∞ f ∧ range f ∩ J.boundary M = f '' I.boundary A := by
  constructor
  · intro h
    exact ⟨h.isSmoothEmbedding, by rw [← h.preimage_boundary, image_preimage_eq_range_inter]⟩
  · rintro ⟨hf, h⟩
    refine ⟨hf, ?_⟩
    rw [← preimage_image_eq (I.boundary A) hf.isEmbedding.injective, ← h, preimage_inter,
      preimage_range, univ_inter]

/-- Property (the two conditions of the source). A smooth embedding `f : A → M` is properly
embedded exactly when the boundary of `A` is sent into the boundary of `M` and no interior
point of `A` is sent to the boundary of `M`. -/
theorem isProperlyEmbedded_iff_subset_and_disjoint (f : A → M) :
    IsProperlyEmbedded I J f ↔
      IsSmoothEmbedding I J ∞ f ∧ f '' I.boundary A ⊆ J.boundary M ∧
        Disjoint (f '' I.interior A) (J.boundary M) := by
  constructor
  · intro h
    refine ⟨h.isSmoothEmbedding, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      have : x ∈ f ⁻¹' J.boundary M := h.preimage_boundary ▸ hx
      exact this
    · rw [disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ hfx
      have : x ∈ I.boundary A := h.preimage_boundary ▸ (show x ∈ f ⁻¹' J.boundary M from hfx)
      exact disjoint_left.1 I.disjoint_interior_boundary hx this
  · rintro ⟨hf, hb, hi⟩
    refine ⟨hf, Subset.antisymm (fun x hx => ?_) fun x hx => hb (mem_image_of_mem f hx)⟩
    rcases I.isInteriorPoint_or_isBoundaryPoint x with h | h
    · exact (disjoint_left.1 hi (mem_image_of_mem f h) hx).elim
    · exact h

/-- Property. A properly embedded submanifold has its interior in the interior of the ambient
manifold. -/
theorem mapsTo_interior {f : A → M} (h : IsProperlyEmbedded I J f) :
    MapsTo f (I.interior A) (J.interior M) := by
  intro x hx
  rw [← J.compl_boundary]
  intro hfx
  have : x ∈ I.boundary A := h.preimage_boundary ▸ (show x ∈ f ⁻¹' J.boundary M from hfx)
  exact disjoint_left.1 I.disjoint_interior_boundary hx this

/-- Property. A properly embedded submanifold has its boundary in the boundary of the ambient
manifold. -/
theorem mapsTo_boundary {f : A → M} (h : IsProperlyEmbedded I J f) :
    MapsTo f (I.boundary A) (J.boundary M) := fun x hx =>
  show x ∈ f ⁻¹' J.boundary M from h.preimage_boundary ▸ hx

/-- Example. A manifold, with or without boundary, is properly embedded in itself. -/
theorem isProperlyEmbedded_id : IsProperlyEmbedded I I (id : A → A) :=
  ⟨.id, rfl⟩

/-- Example. A submanifold without boundary of a manifold without boundary is properly
embedded. -/
theorem isProperlyEmbedded_of_boundaryless [BoundarylessManifold I A] [BoundarylessManifold J M]
    {f : A → M} (hf : IsSmoothEmbedding I J ∞ f) : IsProperlyEmbedded I J f :=
  ⟨hf, by rw [ModelWithCorners.Boundaryless.boundary_eq_empty,
    ModelWithCorners.Boundaryless.boundary_eq_empty, preimage_empty]⟩

/-- Property. A properly embedded submanifold of a manifold without boundary has no boundary. -/
theorem boundarylessManifold_of_isProperlyEmbedded [BoundarylessManifold J M] {f : A → M}
    (h : IsProperlyEmbedded I J f) : BoundarylessManifold I A :=
  ModelWithCorners.Boundaryless.of_boundary_eq_empty (by
    rw [← h.preimage_boundary, ModelWithCorners.Boundaryless.boundary_eq_empty, preimage_empty])

/-- Example. A union of components is properly embedded: a manifold in its disjoint union with
another one. -/
theorem isProperlyEmbedded_sumInl {A' : Type*} [TopologicalSpace A'] [ChartedSpace H A']
    [IsManifold I ∞ A'] : IsProperlyEmbedded I I (Sum.inl : A → A ⊕ A') :=
  ⟨.sumInl, by
    rw [ModelWithCorners.boundary_disjointUnion, preimage_union,
      preimage_image_eq _ Sum.inl_injective, preimage_inl_image_inr, union_empty]⟩

variable {E₂ E₂' H₂ H₂' : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup E₂'] [NormedSpace ℝ E₂'] [TopologicalSpace H₂] [TopologicalSpace H₂']
  {I₂ : ModelWithCorners ℝ E₂ H₂} {J₂ : ModelWithCorners ℝ E₂' H₂'}
  {A₂ M₂ : Type*} [TopologicalSpace A₂] [ChartedSpace H₂ A₂] [IsManifold I₂ ∞ A₂]
  [TopologicalSpace M₂] [ChartedSpace H₂' M₂] [IsManifold J₂ ∞ M₂]

/-- Property. A product of properly embedded submanifolds is properly embedded in the product
of the ambient manifolds. -/
theorem isProperlyEmbedded_prodMap {f : A → M} {g : A₂ → M₂} (hf : IsProperlyEmbedded I J f)
    (hg : IsProperlyEmbedded I₂ J₂ g) :
    IsProperlyEmbedded (I.prod I₂) (J.prod J₂) (Prod.map f g) :=
  ⟨hf.isSmoothEmbedding.prodMap hg.isSmoothEmbedding, by
    rw [ModelWithCorners.boundary_prod, ModelWithCorners.boundary_prod,
      ← hf.preimage_boundary, ← hg.preimage_boundary]
    ext ⟨a, b⟩
    simp [Set.prod]⟩

end General

section Examples

/-- Example. One of two disjoint intervals is properly embedded in their union. -/
theorem isProperlyEmbedded_sumInl_Icc :
    IsProperlyEmbedded (𝓡∂ 1) (𝓡∂ 1)
      (Sum.inl : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1) :=
  isProperlyEmbedded_sumInl

/-- Example. A point of the line is a properly embedded submanifold of dimension `0`. -/
theorem isProperlyEmbedded_const_zero :
    IsProperlyEmbedded 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) 𝓘(ℝ, ℝ)
      (fun _ : EuclideanSpace ℝ (Fin 0) => (0 : ℝ)) :=
  isProperlyEmbedded_of_boundaryless (isSmoothEmbedding_const_zero ℝ)

/-- Example. The arc `{0} × [0, 1]` is properly embedded in the strip `ℝ × [0, 1]`. -/
theorem isProperlyEmbedded_arc_strip :
    IsProperlyEmbedded (𝓘(ℝ, EuclideanSpace ℝ (Fin 0)).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ).prod (𝓡∂ 1))
      (Prod.map (fun _ : EuclideanSpace ℝ (Fin 0) => (0 : ℝ))
        (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)) :=
  isProperlyEmbedded_prodMap isProperlyEmbedded_const_zero isProperlyEmbedded_id

/-- Non-example. The interval `[0, 1]` is a smooth submanifold of the line that is not properly
embedded: its two endpoints are not on the boundary of the line, which is empty. -/
theorem not_isProperlyEmbedded_val_Icc :
    IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun z : Icc (0 : ℝ) 1 => (z : ℝ)) ∧
      ¬ IsProperlyEmbedded (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun z : Icc (0 : ℝ) 1 => (z : ℝ)) := by
  refine ⟨isSmoothEmbedding_subtypeVal_Icc, fun h => ?_⟩
  have h1 := h.preimage_boundary
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty, preimage_empty, boundary_Icc] at h1
  exact (insert_nonempty _ _).ne_empty h1.symm

/-- Non-example. A point at the left end of the interval `[0, 1]` is a smooth submanifold
without boundary that is not properly embedded: it lies on the boundary of the interval. -/
theorem not_isProperlyEmbedded_const_bot_Icc :
    IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (𝓡∂ 1) ∞
        (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1)) ∧
      ¬ IsProperlyEmbedded 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (𝓡∂ 1)
        (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1)) := by
  refine ⟨isSmoothEmbedding_const_bot_Icc, fun h => ?_⟩
  have h1 := h.preimage_boundary
  rw [boundary_Icc, ModelWithCorners.Boundaryless.boundary_eq_empty
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)))] at h1
  have h2 : (0 : EuclideanSpace ℝ (Fin 0)) ∈
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1)) ⁻¹' {⊥, ⊤} := mem_insert _ _
  rw [h1] at h2
  exact h2

/-- Non-example. A constant map of the line to itself sends the empty boundary to the empty
boundary, but it is not an embedding, so it is not properly embedded. -/
theorem not_isProperlyEmbedded_const_real :
    ¬ IsProperlyEmbedded 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℝ)) := by
  intro h
  exact zero_ne_one (h.isSmoothEmbedding.isEmbedding.injective (a₁ := (0 : ℝ)) (a₂ := 1) rfl)

end Examples

end Manifold.ProperlyEmbeddedSanity
