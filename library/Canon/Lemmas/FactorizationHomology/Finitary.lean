import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Homeomorph.Lemmas
import Canon.FactorizationHomology.Manifold

/-!
# Topological lemmas for families of finitary manifolds

* `LocallyCompactSum`: local compactness can be checked on an open cover; hence binary and
  arbitrary disjoint unions of locally compact spaces are locally compact.
* `RestrictPreimage`: if the restriction of a map to the preimage of a set is an embedding, so
  is its restriction to the preimage of every smaller set.
* `SumMapEmbedding`: the disjoint union of two embeddings is an embedding.
* `ProdSumDom`: continuity of a map on the product of a space with a disjoint union can be
  checked on the product with each summand.
* `SingularUnit`: the maps from the one-point space into a space correspond to the maps from the
  unit simplicial set into its singular simplicial set; this is the hypothesis needed to
  transport an enrichment in topological spaces to an enrichment in simplicial sets without
  changing the underlying category.
* `FactorizationHomology.IsFinitaryManifold.locallyCompactSpace`: finitary topological manifolds
  are locally compact.
* `FactorizationHomology.Mfld.empty`, `FactorizationHomology.Mfld.euclidean`: the empty manifold
  and the manifold `ℝ^n`.
-/

section LocallyCompactSumSection

open Topology

universe u v

namespace LocallyCompactSum

/-- A space is locally compact as soon as every point has an open neighbourhood that is a locally
compact subspace. -/
theorem of_forall_exists_isOpen {X : Type u} [TopologicalSpace X]
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ LocallyCompactSpace U) :
    LocallyCompactSpace X := by
  refine ⟨fun x n hn => ?_⟩
  obtain ⟨U, hU, hxU, _⟩ := h x
  obtain ⟨K, hK, hKn, hKc⟩ := local_compact_nhds (x := (⟨x, hxU⟩ : U))
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hn)
  exact ⟨Subtype.val '' K, hU.isOpenMap_subtype_val.image_mem_nhds hK,
    Set.image_subset_iff.2 hKn, hKc.image continuous_subtype_val⟩

/-- The range of an embedding of a locally compact space is a locally compact subspace. -/
theorem range_of_isEmbedding {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace Y] {f : Y → X} (hf : IsEmbedding f) :
    LocallyCompactSpace (Set.range f) :=
  hf.toHomeomorph.symm.isClosedEmbedding.locallyCompactSpace

/-- The disjoint union of two locally compact spaces is locally compact. -/
theorem sum {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y] : LocallyCompactSpace (X ⊕ Y) := by
  refine of_forall_exists_isOpen fun x => ?_
  rcases x with x | y
  · exact ⟨Set.range Sum.inl, isOpen_range_inl, ⟨x, rfl⟩, range_of_isEmbedding IsEmbedding.inl⟩
  · exact ⟨Set.range Sum.inr, isOpen_range_inr, ⟨y, rfl⟩, range_of_isEmbedding IsEmbedding.inr⟩

/-- A disjoint union of locally compact spaces is locally compact. -/
theorem sigma {ι : Type u} {X : ι → Type v} [∀ i, TopologicalSpace (X i)]
    [∀ i, LocallyCompactSpace (X i)] : LocallyCompactSpace (Σ i, X i) := by
  refine of_forall_exists_isOpen fun x => ?_
  exact ⟨Set.range (Sigma.mk x.1), isOpen_range_sigmaMk, ⟨x.2, rfl⟩,
    range_of_isEmbedding IsEmbedding.sigmaMk⟩

end LocallyCompactSum

end LocallyCompactSumSection

section RestrictPreimageSection

open Topology

namespace RestrictPreimage

/-- If `f` restricts to an embedding of `f ⁻¹' s` in `s` and `t ⊆ s`, then `f` restricts to an
embedding of `f ⁻¹' t` in `t`. -/
theorem isEmbedding_of_subset {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {s t : Set Y} (h : IsEmbedding (s.restrictPreimage f)) (hts : t ⊆ s) :
    IsEmbedding (t.restrictPreimage f) := by
  have h1 : IsEmbedding
      ((s.restrictPreimage f) ∘ Set.inclusion (Set.preimage_mono (f := f) hts)) :=
    h.comp (IsEmbedding.inclusion _)
  have h2 : (s.restrictPreimage f) ∘ Set.inclusion (Set.preimage_mono (f := f) hts) =
      Set.inclusion hts ∘ t.restrictPreimage f := rfl
  rw [h2] at h1
  exact (IsEmbedding.of_comp_iff (IsEmbedding.inclusion hts)).1 h1

end RestrictPreimage

end RestrictPreimageSection

section SumMapEmbeddingSection

open Topology

namespace SumMapEmbedding

variable {A B A' B' : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace A']
  [TopologicalSpace B']

/-- The disjoint union `Sum.map f g` of two embeddings is an embedding. -/
theorem isEmbedding_sumMap {f : A → B} {g : A' → B'} (hf : IsEmbedding f) (hg : IsEmbedding g) :
    IsEmbedding (Sum.map f g) := by
  refine (IsEmbedding.inl.comp hf).sumElim (IsEmbedding.inr.comp hg) ?_ ?_
  · refine Set.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨a, rfl⟩ := closure_minimal (Set.range_comp_subset_range f Sum.inl) isClosed_range_inl hx
    obtain ⟨b, hb⟩ := hx'
    exact Sum.inr_ne_inl hb
  · refine Set.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨b, rfl⟩ :=
      closure_minimal (Set.range_comp_subset_range g Sum.inr) isClosed_range_inr hx'
    obtain ⟨a, ha⟩ := hx
    exact Sum.inl_ne_inr ha

end SumMapEmbedding

end SumMapEmbeddingSection

section ProdSumDomSection

open Topology

namespace ProdSumDom

variable {T A B Z : Type*} [TopologicalSpace T] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace Z]

/-- A map on the product of a space with a disjoint union of two spaces is continuous as soon as
it is continuous on the product with each summand. -/
theorem continuous_prod_sum {g : T × (A ⊕ B) → Z}
    (h₁ : Continuous fun p : T × A => g (p.1, Sum.inl p.2))
    (h₂ : Continuous fun p : T × B => g (p.1, Sum.inr p.2)) : Continuous g := by
  have h : Continuous (g ∘ (Homeomorph.prodSumDistrib (X := T) (Y := A) (Z := B)).symm) :=
    continuous_sum_dom.2 ⟨h₁, h₂⟩
  exact (Homeomorph.prodSumDistrib (X := T) (Y := A) (Z := B)).symm.comp_continuous_iff'.1 h

/-- A map on the product of a space with a disjoint union of a family of spaces is continuous as
soon as it is continuous on the product with each member of the family. -/
theorem continuous_prod_sigma {ι : Type*} {A : ι → Type*} [∀ i, TopologicalSpace (A i)]
    {g : T × (Σ i, A i) → Z} (h : ∀ i, Continuous fun p : T × A i => g (p.1, ⟨i, p.2⟩)) :
    Continuous g := by
  have h1 : Continuous (fun q : (Σ i, A i) × T => g (q.2, q.1)) := by
    have h2 : Continuous ((fun q : (Σ i, A i) × T => g (q.2, q.1)) ∘
        (Homeomorph.sigmaProdDistrib (X := A) (Y := T)).symm) :=
      continuous_sigma fun i => (h i).comp continuous_swap
    exact (Homeomorph.sigmaProdDistrib (X := A) (Y := T)).symm.comp_continuous_iff'.1 h2
  exact h1.comp continuous_swap

end ProdSumDom

end ProdSumDomSection

section SingularUnitSection

universe u

open CategoryTheory MonoidalCategory Simplicial

namespace SingularUnit

/-- The bijection between the maps from the one-point space into a space `v` and the maps from
the unit simplicial set into the singular simplicial set of `v`, given by applying the singular
simplicial set functor and composing with its unit comparison map. -/
noncomputable def unitHomEquiv (v : TopCat.{u}) :
    (𝟙_ TopCat.{u} ⟶ v) ≃ (𝟙_ SSet.{u} ⟶ TopCat.toSSet.obj v) where
  toFun f := Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map f
  invFun g := TopCat.const (TopCat.toSSetObj₀Equiv ((SSet.unitHomEquiv _) g))
  left_inv f := by
    ext x
    have hs : (Functor.LaxMonoidal.ε TopCat.toSSet).app _ PUnit.unit =
        TopCat.toSSetObj₀Equiv.symm x :=
      TopCat.toSSetObj₀Equiv.injective (Subsingleton.elim (α := PUnit) _ _)
    change TopCat.toSSetObj₀Equiv ((TopCat.toSSet.map f).app _
      ((Functor.LaxMonoidal.ε TopCat.toSSet).app _ PUnit.unit)) = f x
    rw [hs]
    rfl
  right_inv g := by
    apply (SSet.unitHomEquiv _).injective
    dsimp only
    rw [TopCat.toSSet_map_const, SSet.comp_const]
    change (TopCat.toSSet.obj v).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _ = _
    have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
    rw [Equiv.symm_apply_apply, h, op_id, CategoryTheory.Functor.map_id]
    rfl

end SingularUnit

end SingularUnitSection

section FinitarySection

universe u

open TopologicalSpace

namespace FactorizationHomology

/-- A finitary topological manifold is locally compact: every point lies in a member of the
cover, which is an open subspace homeomorphic to a Euclidean space. -/
theorem IsFinitaryManifold.locallyCompactSpace {n : ℕ} {M : Type u} [TopologicalSpace M]
    (h : IsFinitaryManifold n M) : LocallyCompactSpace M := by
  obtain ⟨-, m, U, hU, hint⟩ := h
  refine LocallyCompactSum.of_forall_exists_isOpen fun x => ?_
  have hx : x ∈ (⨆ i, U i : Opens M) := hU ▸ Opens.mem_top x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
  have hxi : x ∈ ⋂ j ∈ ({i} : Finset (Fin m)), (U j : Set M) := by simpa using hi
  obtain ⟨e⟩ := hint {i} (Finset.singleton_nonempty i) ⟨x, hxi⟩
  exact ⟨_, isOpen_biInter_finset fun j _ => (U j).isOpen, hxi,
    e.isClosedEmbedding.locallyCompactSpace⟩

end FactorizationHomology

end FinitarySection

section ExamplesSection

universe u

open TopologicalSpace

namespace FactorizationHomology

/-- The empty space is a finitary manifold of every dimension: it is covered by no open set. -/
theorem isFinitaryManifold_pempty (n : ℕ) : IsFinitaryManifold n PEmpty.{u + 1} := by
  refine ⟨inferInstance, 0, Fin.elim0, Subsingleton.elim _ _, fun s hs => ?_⟩
  obtain ⟨i, -⟩ := hs
  exact i.elim0

/-- The Euclidean space `ℝ^n`, lifted to the universe `u`, is a finitary manifold of dimension
`n`: it is covered by itself. -/
theorem isFinitaryManifold_ulift_euclidean (n : ℕ) :
    IsFinitaryManifold n (ULift.{u} (EuclideanSpace ℝ (Fin n))) := by
  refine ⟨inferInstance, 1, fun _ => ⊤, ?_, fun s hs _ => ?_⟩
  · exact top_unique
      (le_iSup (fun _ : Fin 1 => (⊤ : Opens (ULift.{u} (EuclideanSpace ℝ (Fin n))))) 0)
  · have h : (⋂ i ∈ s, (((⊤ : Opens (ULift.{u} (EuclideanSpace ℝ (Fin n)))) :
        Set (ULift.{u} (EuclideanSpace ℝ (Fin n)))))) = Set.univ := by simp
    exact ⟨((Homeomorph.setCongr h).trans (Homeomorph.Set.univ _)).trans Homeomorph.ulift⟩

namespace Mfld

/-- The empty manifold of dimension `n`. -/
def empty (n : ℕ) : Mfld.{u} n :=
  ⟨TopCat.of PEmpty.{u + 1}, isFinitaryManifold_pempty n⟩

/-- The manifold `ℝ^n`, in the universe `u`. -/
def euclidean (n : ℕ) : Mfld.{u} n :=
  ⟨TopCat.of (ULift.{u} (EuclideanSpace ℝ (Fin n))), isFinitaryManifold_ulift_euclidean n⟩

end Mfld

end FactorizationHomology

end ExamplesSection
