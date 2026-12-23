import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.LinearAlgebra.AffineSpace.Independent

open Set

namespace AbstractSimplicialComplex

variable {V E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A vertex map `f : V → E` is a realizing embedding of `K` when it is injective, the embedded
vertices of every simplex are linearly independent, and the geometric simplices (convex hulls)
of any two simplices `σ`, `τ` meet in the geometric simplex of a face of `σ`. The matching
clause for a face of `τ` follows by exchanging `σ` and `τ`
(`IsRealizingEmbedding.inter_face_right`).
`E` is any real vector space, `V` need not be finite, the empty simplex is excluded, and linear
independence is narrower than affine independence (see the module docstring).
See more: Douglas–Reutter, *Fusion 2-categories and a state-sum invariant for 4-manifolds*, §3.1,
unnumbered, p. 59.
Catalogue: ht-def-geometric-realization. -/
structure IsRealizingEmbedding (K : AbstractSimplicialComplex V) (f : V → E) : Prop where
  injective : Function.Injective f
  linearIndependent : ∀ σ ∈ K, LinearIndependent ℝ (fun v : (σ : Set V) => f v)
  inter_face_left : ∀ σ ∈ K, ∀ τ ∈ K, ∃ ρ ⊆ σ,
    convexHull ℝ (f '' σ) ∩ convexHull ℝ (f '' τ) = convexHull ℝ (f '' ρ)

variable {K : AbstractSimplicialComplex V} {f : V → E}

/-- For a realizing embedding, the geometric simplices of any two simplices `σ`, `τ` meet in the
geometric simplex of a face of `τ`: the printed clause "a face of each", second half, obtained
from the first by exchanging `σ` and `τ`.
See more: Douglas–Reutter, *Fusion 2-categories and a state-sum invariant for 4-manifolds*, §3.1,
unnumbered, p. 59.
Catalogue: ht-def-geometric-realization. -/
theorem IsRealizingEmbedding.inter_face_right (hf : K.IsRealizingEmbedding f) :
    ∀ σ ∈ K, ∀ τ ∈ K, ∃ ρ ⊆ τ,
      convexHull ℝ (f '' σ) ∩ convexHull ℝ (f '' τ) = convexHull ℝ (f '' ρ) := by
  intro σ hσ τ hτ
  obtain ⟨ρ, hρ, h⟩ := hf.inter_face_left τ hτ σ hσ
  exact ⟨ρ, hρ, by rw [Set.inter_comm, h]⟩

/-- For a realizing embedding, the geometric simplices of two simplices `σ`, `τ` meet inside the
convex hull of the embedded vertices that they share: the gluing condition of Mathlib's geometric
simplicial complexes. Each vertex `f v` of the face given by `inter_face_left` lies in `f '' τ`,
by the ⸢face of each⸣ clause applied to the simplices `{v}` and `τ`.
See more: Douglas–Reutter, *Fusion 2-categories and a state-sum invariant for 4-manifolds*, §3.1,
unnumbered, p. 59.
Catalogue: ht-def-geometric-realization. -/
theorem IsRealizingEmbedding.inter_subset_convexHull (hf : K.IsRealizingEmbedding f)
    {σ τ : Finset V} (hσ : σ ∈ K) (hτ : τ ∈ K) :
    convexHull ℝ (f '' σ) ∩ convexHull ℝ (f '' τ) ⊆ convexHull ℝ (f '' σ ∩ f '' τ) := by
  obtain ⟨ρ, hρσ, hρ⟩ := hf.inter_face_left σ hσ τ hτ
  rw [hρ]
  refine convexHull_mono ?_
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨⟨v, Finset.mem_coe.2 (hρσ (Finset.mem_coe.1 hv)), rfl⟩, ?_⟩
  have hvτ : f v ∈ convexHull ℝ (f '' τ) := by
    have h : f v ∈ convexHull ℝ (f '' ρ) := subset_convexHull ℝ _ ⟨v, hv, rfl⟩
    rw [← hρ] at h
    exact h.2
  obtain ⟨ρ', hρ'τ, hρ'⟩ := hf.inter_face_right {v} (K.singleton_mem v) τ hτ
  rw [Finset.coe_singleton, Set.image_singleton, convexHull_singleton,
    Set.singleton_inter_of_mem hvτ] at hρ'
  obtain ⟨u, hu⟩ : (ρ' : Set V).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, Set.image_empty, convexHull_empty] at hρ'
    exact Set.singleton_ne_empty _ hρ'
  have hfu : f u ∈ ({f v} : Set E) := by
    rw [hρ']
    exact subset_convexHull ℝ _ ⟨u, hu, rfl⟩
  exact ⟨u, Finset.mem_coe.2 (hρ'τ (Finset.mem_coe.1 hu)), Set.mem_singleton_iff.1 hfu⟩

/-- The geometric simplicial complex in `E` determined by a realizing vertex embedding: its
simplices are the images `f(σ)`; its `space` is the realization `|K|` determined by `f`.
See more: Douglas–Reutter, *Fusion 2-categories and a state-sum invariant for 4-manifolds*, §3.1,
unnumbered, p. 59.
Catalogue: ht-def-geometric-realization. -/
noncomputable def toGeometric (K : AbstractSimplicialComplex V)
    (f : V → E) (hf : K.IsRealizingEmbedding f) : Geometry.SimplicialComplex ℝ E where
  toPreAbstractSimplicialComplex := by
    classical exact K.toPreAbstractSimplicialComplex.map f
  indep := by
    classical
    rintro _ ⟨σ, hσ, rfl⟩
    have h := (hf.linearIndependent σ hσ).affineIndependent.range
    have hrange : Set.range (fun v : (σ : Set V) => f v) = ↑(σ.image f) := by
      ext y; simp
    rw [hrange] at h
    exact h
  inter_subset_convexHull := by
    classical
    rintro _ _ ⟨σ, hσ, rfl⟩ ⟨τ, hτ, rfl⟩
    simpa [Finset.coe_image] using hf.inter_subset_convexHull hσ hτ

/-- A vertex map that is affinely independent on the whole
vertex type and linearly independent on each simplex is a realizing embedding: the geometric
simplices of `σ` and `τ` meet in the geometric simplex of their common face `σ ∩ τ`.
See more: Douglas–Reutter, *Fusion 2-categories and a state-sum invariant for 4-manifolds*, §3.1,
unnumbered, p. 59.
Catalogue: ht-def-geometric-realization. -/
theorem isRealizingEmbedding_of_affineIndependent (ha : AffineIndependent ℝ f)
    (hli : ∀ σ ∈ K, LinearIndependent ℝ (fun v : (σ : Set V) => f v)) :
    K.IsRealizingEmbedding f where
  injective := ha.injective
  linearIndependent := hli
  inter_face_left σ _ τ _ := by
    classical
    refine ⟨σ ∩ τ, Finset.inter_subset_left, ?_⟩
    have hS : AffineIndependent ℝ ((↑) : ((σ ∪ τ).image f : Set E) → E) :=
      ha.range.mono (by rw [Finset.coe_image]; exact Set.image_subset_range _ _)
    have h := hS.convexHull_inter (t₁ := σ.image f) (t₂ := τ.image f)
      (Finset.image_subset_image Finset.subset_union_left)
      (Finset.image_subset_image Finset.subset_union_right)
    rw [Finset.coe_inter, Set.image_inter ha.injective, ← Finset.coe_image, ← Finset.coe_image]
    exact h.symm

end AbstractSimplicialComplex
