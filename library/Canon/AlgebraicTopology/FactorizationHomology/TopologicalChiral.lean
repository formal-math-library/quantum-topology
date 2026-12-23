import Canon.AlgebraicTopology.Quasicategory.Operad.Btop
import Canon.AlgebraicTopology.Quasicategory.Operad.QuasiUnital
import Canon.Geometry.Manifold.Topological.EmbeddingCategory
import Mathlib.Topology.LocallyConstant.Basic
import Canon.Geometry.Manifold.Topological
import Mathlib.Topology.Compactness.Paracompact

universe u

open CategoryTheory Simplicial Topology MonoidalCategory CartesianMonoidalCategory

noncomputable section

/-- Euclidean `k`-space `ℝᵏ`. -/
local notation "𝔼" k:max => EuclideanSpace ℝ (Fin k)

namespace SSet

/-- `Alg^nu_{E_M}(C) = Alg_{(E_M)_nu}(C)`, the nonunital `E_M`-algebra objects of
`q : C^⊗ → N(Fin∗)`: functors `(E_M^⊗)_nu → C^⊗` over `N(Fin∗)` carrying inert edges
to inert edges.
See more: Lurie, Higher Algebra, §5.4.5, unnumbered (p. 961, prose before Definition 5.4.5.12).
See more: Lurie, Higher Algebra, §5.4.5, prose (p. 961).
Catalogue: ht-not-notation-for-the-category-of-nonunital-e-m-algebra-objects. -/
def nonunitalManifoldAlgebras (k : ℕ) (M : Type) [TopologicalSpace M] {C : SSet.{0}}
    (q : C ⟶ finPointedNerve.{0}) :=
  nonunitalAlgebras (ManifoldLittleCubes.finProj k M) q (𝟙 _)

/-- `T = colim_K (⊗ ∘ θ)` for `θ : K → C^⊗`: a diagram `θ^⊗ : K → C`, a
transport `θ ⇒ θ^⊗` whose components are coCartesian over active maps
(`θ^⊗(a) = ⊗ θ(a)`, the unit if `θ(a)` lies over `⟨0⟩`), and a colimit cocone of `θ^⊗`
in `C`, with apex `T`.
See more: Lurie, Higher Algebra, Remark 5.5.2.7.
Catalogue: ht-def-topological-chiral-homology. -/
structure TensorColimit {K C : SSet.{u}} (q : C ⟶ finPointedNerve.{u}) (θ : K ⟶ C) where
  /-- `θ^⊗ : K → C`, `a ↦ ⊗ θ(a)`. -/
  diagram : K ⟶ underlyingCategory q
  /-- The transport `θ ⇒ θ^⊗`. -/
  transport : K ⊗ Δ[1] ⟶ C
  /-- The transport starts at `θ`. -/
  transport_zero : lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ transport = θ
  /-- The transport ends at `θ^⊗`, in the underlying category `C = C^⊗_⟨1⟩`. -/
  transport_one :
    lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ transport = diagram ≫ underlyingι q
  /-- Each component `θ(a) → θ^⊗(a)` is a `q`-coCartesian edge over an active map. -/
  active_cocartesian (a : K _⦋0⦌) :
    IsActiveOver q (yonedaEquiv (lift (const a) (𝟙 Δ[1]) ≫ transport)) ∧
      IsCocartesianEdge q (yonedaEquiv (lift (const a) (𝟙 Δ[1]) ≫ transport))
  /-- The colimit cocone; its apex is `T`. -/
  cocone : (coconeSpace diagram) _⦋0⦌
  /-- The cocone is a colimit cocone of `θ^⊗`. -/
  isColimit : IsColimitCocone cocone

end SSet

namespace Topology

variable {k : ℕ} {M : Type u} [TopologicalSpace M]

/-- `Disj(M)`: the open `U ⊆ M` homeomorphic to `S × ℝᵏ`, `S` a finite set (finite disjoint
unions of open disks, `∅` included), a partially ordered subset of `U(M)` under inclusion.
See more: Lurie, Higher Algebra, Remark 5.5.2.7.
Catalogue: ht-def-disj-m-the-poset-of-open-disjoint-disk-unions-in-a-manifold. -/
def DisjointDisks (k : ℕ) (M : Type u) [TopologicalSpace M] : Type u :=
  {U : Set M // IsOpen U ∧ ∃ n : ℕ, Nonempty (U ≃ₜ Fin n × 𝔼 k)}

/-- The inclusion order on `Disj(M)`.
See more: Lurie, Higher Algebra, Remark 5.5.2.7.
Catalogue: ht-def-disj-m-the-poset-of-open-disjoint-disk-unions-in-a-manifold. -/
instance : PartialOrder (DisjointDisks k M) := Subtype.partialOrder _

/-- `π₀ U → π₀ V` is surjective (`U ⊆ V`): every connected component of `V` meets `U`.
See more: Lurie, Higher Algebra, Proposition 5.5.2.13, unnumbered definition preceding part (2).
Catalogue: ht-def-disj-m-nu-the-subcategory-of-nonempty-disk-unions-with-0-sur. -/
def IsPiZeroSurjective (U V : Set M) : Prop :=
  ∀ y ∈ V, ∃ x ∈ U, x ∈ connectedComponentIn V y

/-- The nonempty objects of `Disj(M)`.
See more: Lurie, Higher Algebra, Proposition 5.5.2.13, unnumbered definition preceding part (2).
Catalogue: ht-def-disj-m-nu-the-subcategory-of-nonempty-disk-unions-with-0-sur. -/
def DisjointDisks.nonempty (k : ℕ) (M : Type u) [TopologicalSpace M] :
    ObjectProperty (DisjointDisks k M) := fun U => U.1.Nonempty

/-- The `π₀`-surjective inclusions between nonempty disk unions.
See more: Lurie, Higher Algebra, Proposition 5.5.2.13, unnumbered definition preceding part (2).
Catalogue: ht-def-disj-m-nu-the-subcategory-of-nonempty-disk-unions-with-0-sur. -/
def DisjointDisks.piZeroSurjective (k : ℕ) (M : Type u) [TopologicalSpace M] :
    MorphismProperty (DisjointDisks.nonempty k M).FullSubcategory :=
  fun U V _ => IsPiZeroSurjective U.obj.1 V.obj.1

/-- `π₀`-surjective inclusions contain the identities and compose.
See more: Lurie, Higher Algebra, Proposition 5.5.2.13, unnumbered definition preceding part (2).
Catalogue: ht-def-disj-m-nu-the-subcategory-of-nonempty-disk-unions-with-0-sur. -/
instance : (DisjointDisks.piZeroSurjective k M).IsMultiplicative where
  id_mem _ y hy := ⟨y, hy, mem_connectedComponentIn hy⟩
  comp_mem f g hf hg y hy := by
    obtain ⟨x', hx'V, hx'⟩ := hg y hy
    obtain ⟨x, hxU, hx⟩ := hf x' hx'V
    exact ⟨x, hxU,
      connectedComponentIn_eq hx' ▸ connectedComponentIn_mono x' (leOfHom g.hom) hx⟩

/-- `Disj(M)^nu`: nonempty disk unions and the inclusions `U ⊆ V` with `π₀ U → π₀ V`
surjective.
See more: Lurie, Higher Algebra, Proposition 5.5.2.13, unnumbered definition preceding part (2).
Catalogue: ht-def-disj-m-nu-the-subcategory-of-nonempty-disk-unions-with-0-sur. -/
abbrev DisjointDisks.Nu (k : ℕ) (M : Type u) [TopologicalSpace M] : Type u :=
  WideSubcategory (DisjointDisks.piZeroSurjective k M)

/-- `X` is a `k`-manifold in the sense of HA Convention 5.4.0.1: a topological `k`-manifold
(`IsTopologicalManifold`: Hausdorff and locally modelled on `ℝᵏ`) that is paracompact.
See more: Lurie, Higher Algebra, Definition 5.5.2.11.
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
def IsTopManifold (k : ℕ) (X : Type u) [TopologicalSpace X] : Prop :=
  IsTopologicalManifold k X ∧ ParacompactSpace X

/-- An object of `Man(k)`: a topological `k`-manifold.
See more: Lurie, Higher Algebra, Definition 5.5.2.11.
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
structure TopManifold (k : ℕ) where
  /-- The underlying space. -/
  carrier : Type u
  /-- Its topology. -/
  [str : TopologicalSpace carrier]
  /-- It is a paracompact topological `k`-manifold. -/
  isTopManifold : IsTopManifold k carrier

namespace TopManifold

attribute [instance] str

/-- An object of `Man(k)` is its underlying space.
See more: Lurie, Higher Algebra, Definition 5.5.2.11.
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
instance : CoeSort (TopManifold.{u} k) (Type u) := ⟨carrier⟩

/-- `Man(k)`: morphisms are open embeddings, composed as maps.
See more: Lurie, Higher Algebra, Definition 5.5.2.11.
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
instance : Category (TopManifold.{u} k) where
  Hom N N' := EmbeddingSpace N N'
  id N := ⟨ContinuousMap.id N, IsOpenEmbedding.id⟩
  comp f g := ⟨g.1.comp f.1, g.2.comp f.2⟩

/-- `Map_{Man(k)}(N, N') = Emb(N, N')`, with the compact-open topology.
See more: Lurie, Higher Algebra, Definition 5.5.2.11.
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
instance (N N' : TopManifold.{u} k) : TopologicalSpace (N ⟶ N') :=
  inferInstanceAs (TopologicalSpace (EmbeddingSpace N N'))

/-- `Man(k)` as a topological category: composition is continuous, manifolds being locally
compact (they are locally `ℝᵏ`).
See more: Lurie, Higher Algebra, Definition 5.5.2.11.
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
instance : EnrichedCategory TopCat.{u} (TopManifold.{u} k) :=
  EnrichedCategory.ofContinuousComp _ fun _ Y _ =>
    have : LocallyCompactSpace Y := by
      refine ⟨fun x n hn => ?_⟩
      obtain ⟨U, hU, hxU, ⟨e⟩⟩ := Y.isTopManifold.1.exists_homeomorph x
      have : LocallyCompactSpace U := e.isOpenEmbedding.locallyCompactSpace
      obtain ⟨s, hs, hsn, hsc⟩ := local_compact_nhds
        (continuous_subtype_val.continuousAt.preimage_mem_nhds hn :
          Subtype.val ⁻¹' n ∈ 𝓝 (⟨x, hxU⟩ : U))
      exact ⟨Subtype.val '' s, hU.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hs,
        Set.image_subset_iff.2 hsn, hsc.image continuous_subtype_val⟩
    (ContinuousMap.continuous_comp'.comp
      (continuous_subtype_val.prodMap continuous_subtype_val)).subtype_mk _

end TopManifold

/-- The objects of `D(M)`: `n` and an open embedding `j : Fin n × ℝᵏ ↪ M`.
See more: Lurie, Higher Algebra, Definition 5.5.2.11.
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
def DiskConfig (k : ℕ) (M : Type u) [TopologicalSpace M] : Type u :=
  Σ n : ℕ, EmbeddingSpace (Fin n × 𝔼 k) M

/-- A morphism `j → j'` of `D(M)`: `f ∈ Emb(Fin n × ℝᵏ, Fin n' × ℝᵏ)` and a Moore path
(constant off `[0, len]`) in `Emb(Fin n × ℝᵏ, M)` from `j` to `j' ∘ f`.
See more: Lurie, Higher Algebra, Definition 5.5.2.11.
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
@[ext]
structure DiskConfig.Hom (j j' : DiskConfig k M) where
  /-- The embedding `f`. -/
  emb : EmbeddingSpace (Fin j.1 × 𝔼 k) (Fin j'.1 × 𝔼 k)
  /-- The length of the isotopy. -/
  len : ℝ
  /-- The isotopy from `j` to `j' ∘ f`. -/
  path : C(ℝ, EmbeddingSpace (Fin j.1 × 𝔼 k) M)
  /-- The length is nonnegative. -/
  len_nonneg : 0 ≤ len
  /-- The path is constant before time `0`. -/
  path_le : ∀ t ≤ 0, path t = path 0
  /-- The path is constant after time `len`. -/
  path_ge : ∀ t, len ≤ t → path t = path len
  /-- The path starts at `j`. -/
  path_zero : path 0 = j.2
  /-- The path ends at `j' ∘ f`. -/
  path_len : path len = EmbeddingSpace.precomp (N := M) emb.1 emb.2 j'.2

/-- `D(M)` as a category: `(g, δ) ∘ (f, γ) = (g ∘ f, γ ⋆ (δ ∘ f))`, Moore concatenation.
See more: Lurie, Higher Algebra, Definition 5.5.2.11.
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
instance : Category (DiskConfig k M) where
  Hom := DiskConfig.Hom
  id j := ⟨⟨.id _, .id⟩, 0, .const _ j.2, le_rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  comp {j j' j''} p q :=
    { emb := ⟨q.emb.1.comp p.emb.1, q.emb.2.comp p.emb.2⟩
      len := p.len + q.len
      path := ⟨fun t => if t ≤ p.len then p.path t else
          EmbeddingSpace.precomp (N := M) p.emb.1 p.emb.2 (q.path (t - p.len)), by
        refine Continuous.if_le p.path.continuous ((ContinuousMap.continuous _).comp
          (q.path.continuous.comp (continuous_id.sub continuous_const))) continuous_id
          continuous_const fun t (ht : t = p.len) => ?_
        subst ht
        show p.path p.len =
          EmbeddingSpace.precomp (N := M) p.emb.1 p.emb.2 (q.path (p.len - p.len))
        rw [p.path_len, sub_self, q.path_zero]⟩
      len_nonneg := add_nonneg p.len_nonneg q.len_nonneg
      path_le := fun t ht => by
        show (if t ≤ p.len then _ else _) = (if (0 : ℝ) ≤ p.len then _ else _)
        rw [if_pos (ht.trans p.len_nonneg), if_pos p.len_nonneg]
        exact p.path_le t ht
      path_ge := fun t ht => by
        show (if t ≤ p.len then _ else _) = (if p.len + q.len ≤ p.len then _ else _)
        have := q.len_nonneg
        by_cases h1 : t ≤ p.len
        · rw [if_pos h1, if_pos (by linarith)]
          exact congrArg p.path (le_antisymm (by linarith) ht)
        · rw [if_neg h1, q.path_ge (t - p.len) (by linarith)]
          by_cases h2 : p.len + q.len ≤ p.len
          · have h0 : q.len = 0 := by linarith
            rw [if_pos h2, h0, q.path_zero, add_zero, p.path_len]
          · rw [if_neg h2, add_sub_cancel_left]
      path_zero := by
        show (if (0 : ℝ) ≤ p.len then _ else _) = _
        rw [if_pos p.len_nonneg]; exact p.path_zero
      path_len := by
        show (if p.len + q.len ≤ p.len then _ else _) = _
        by_cases h2 : p.len + q.len ≤ p.len
        · have h0 : q.len = 0 := le_antisymm (by linarith) q.len_nonneg
          have hq := q.path_len
          rw [h0, q.path_zero] at hq
          rw [if_pos h2, h0, add_zero, p.path_len]
          exact congrArg (EmbeddingSpace.precomp (N := M) p.emb.1 p.emb.2) hq
        · rw [if_neg h2, add_sub_cancel_left, q.path_len]; rfl }
  id_comp {j j'} q := DiskConfig.Hom.ext rfl (zero_add _) (ContinuousMap.ext fun t => by
    show (if t ≤ (0 : ℝ) then _ else _) = _
    by_cases h : t ≤ 0
    · rw [if_pos h]; exact ((q.path_le t h).trans q.path_zero).symm
    · rw [if_neg h]; exact congrArg q.path (sub_zero t))
  comp_id {j j'} p := DiskConfig.Hom.ext rfl (add_zero _) (ContinuousMap.ext fun t => by
    show (if t ≤ p.len then _ else _) = _
    by_cases h : t ≤ p.len
    · rw [if_pos h]
    · rw [if_neg h]; exact ((p.path_ge t (not_le.1 h).le).trans p.path_len).symm)
  assoc {j₀ j₁ j₂ j₃} p q r := DiskConfig.Hom.ext rfl (add_assoc _ _ _)
    (ContinuousMap.ext fun t => by
      show (if t ≤ p.len + q.len then (if t ≤ p.len then p.path t else
          EmbeddingSpace.precomp (N := M) p.emb.1 p.emb.2 (q.path (t - p.len))) else _) =
        (if t ≤ p.len then p.path t else EmbeddingSpace.precomp (N := M) p.emb.1 p.emb.2
          (if t - p.len ≤ q.len then q.path (t - p.len) else
            EmbeddingSpace.precomp (N := M) q.emb.1 q.emb.2 (r.path (t - p.len - q.len))))
      have := q.len_nonneg
      by_cases h1 : t ≤ p.len
      · simp only [if_pos h1, if_pos (show t ≤ p.len + q.len by linarith)]
      by_cases h2 : t ≤ p.len + q.len
      · simp only [if_pos h2, if_neg h1, if_pos (show t - p.len ≤ q.len by linarith)]
      · simp only [if_neg h2, if_neg h1, if_neg (show ¬t - p.len ≤ q.len by linarith), sub_sub]
        rfl)

/-- The hom-spaces of `D(M)`, inside `Emb × ℝ × C(ℝ, Emb)`.
See more: Lurie, Higher Algebra, Definition 5.5.2.11.
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
instance (j j' : DiskConfig k M) : TopologicalSpace (j ⟶ j') :=
  .induced (fun p => (p.emb, p.len, p.path)) inferInstance

/-- Composition of `D(M)` is continuous (`Fin n × ℝᵏ` and `ℝ` are locally compact).
See more: Lurie, Higher Algebra, Definition 5.5.2.11.
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
private theorem DiskConfig.continuous_comp (X Y Z : DiskConfig k M) :
    Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2 := by
  have hd : Continuous fun p : X ⟶ Y => (p.emb, p.len, p.path) := continuous_induced_dom
  have hd' : Continuous fun p : Y ⟶ Z => (p.emb, p.len, p.path) := continuous_induced_dom
  have e1 : Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1.emb.1 :=
    continuous_subtype_val.comp (continuous_fst.comp (hd.comp continuous_fst))
  have e2 : Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.2.emb.1 :=
    continuous_subtype_val.comp (continuous_fst.comp (hd'.comp continuous_snd))
  have l1 : Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1.len :=
    continuous_fst.comp (continuous_snd.comp (hd.comp continuous_fst))
  have l2 : Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.2.len :=
    continuous_fst.comp (continuous_snd.comp (hd'.comp continuous_snd))
  have g1 : Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1.path :=
    continuous_snd.comp (continuous_snd.comp (hd.comp continuous_fst))
  have g2 : Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.2.path :=
    continuous_snd.comp (continuous_snd.comp (hd'.comp continuous_snd))
  refine continuous_induced_rng.2 (((ContinuousMap.continuous_comp'.comp
    (e1.prodMk e2)).subtype_mk _).prodMk ((l1.add l2).prodMk ?_))
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  refine Continuous.if_le (continuous_eval.comp ((g1.comp continuous_fst).prodMk continuous_snd))
    (((ContinuousMap.continuous_comp'.comp ((e1.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (continuous_eval.comp ((g2.comp continuous_fst).prodMk
        (continuous_snd.sub (l1.comp continuous_fst))))))).subtype_mk
          fun x => (x.1.2.path (x.2 - x.1.1.len)).2.comp x.1.1.emb.2))
    continuous_snd (l1.comp continuous_fst) fun x hx => ?_
  obtain ⟨⟨p, q⟩, t⟩ := x
  change t = p.len at hx
  subst hx
  change p.path p.len =
    EmbeddingSpace.precomp (N := M) p.emb.1 p.emb.2 (q.path (p.len - p.len))
  rw [p.path_len, sub_self, q.path_zero]

/-- `D(M)` as a topological category.
See more: Lurie, Higher Algebra, Definition 5.5.2.11.
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
instance (k : ℕ) (M : Type u) [TopologicalSpace M] :
    EnrichedCategory TopCat.{u} (DiskConfig k M) :=
  EnrichedCategory.ofContinuousComp _ DiskConfig.continuous_comp

/-- `D(M)`: the coherent nerve (`topCoherentNerve`) of the topological category
`DiskConfig k M` of disk configurations embedded in `M`, up to isotopy.
See more: Lurie, Higher Algebra, Definition 5.5.2.11.
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
abbrev DiskConfig.nerve (k : ℕ) (M : Type u) [TopologicalSpace M] : SSet.{u} :=
  topCoherentNerve (DiskConfig k M)

/-- `γ_e` on objects, for a parametrization `e_U : U ≃ₜ Fin n_U × ℝᵏ` of every
`U ∈ Disj(M)`: `U ↦ (val ∘ e_U⁻¹ : Fin n_U × ℝᵏ ↪ M)`.
See more: Lurie, Higher Algebra, Remark 5.5.2.12.
Catalogue: ht-con-comparison-functor-n-disj-m-d-m. -/
def DisjointDisks.chartOf {n : DisjointDisks k M → ℕ}
    (e : ∀ U : DisjointDisks k M, U.1 ≃ₜ Fin (n U) × 𝔼 k) (U : DisjointDisks k M) :
    DiskConfig k M :=
  ⟨n U, ⟨Subtype.val ∘ (e U).symm, continuous_subtype_val.comp (e U).symm.continuous⟩,
    U.2.1.isOpenEmbedding_subtypeVal.comp (e U).symm.isOpenEmbedding⟩

/-- `γ_e : Disj(M) → D(M)` for a parametrization `e` of every disk union: `U ⊆ V` goes to
`f = e_V ∘ incl ∘ e_U⁻¹` with the constant isotopy. The functor is defined relative to the
chosen parametrization `e`.
See more: Lurie, Higher Algebra, Remark 5.5.2.12.
Catalogue: ht-con-comparison-functor-n-disj-m-d-m. -/
def DisjointDisks.toDiskConfigOf {n : DisjointDisks k M → ℕ}
    (e : ∀ U : DisjointDisks k M, U.1 ≃ₜ Fin (n U) × 𝔼 k) :
    DisjointDisks k M ⥤ DiskConfig k M where
  obj := DisjointDisks.chartOf e
  map {U V} h :=
    have hf : ((chartOf e V).2.1 : _ → M) ∘
        (fun x => e V ⟨(e U).symm x, leOfHom h ((e U).symm x).2⟩) =
        (chartOf e U).2.1 := funext fun x => congrArg Subtype.val ((e V).symm_apply_apply _)
    ⟨⟨⟨fun x => e V ⟨(e U).symm x, leOfHom h ((e U).symm x).2⟩, (e V).continuous.comp
        ((continuous_subtype_val.comp (e U).symm.continuous).subtype_mk _)⟩,
      (IsOpenEmbedding.of_comp_iff _ (chartOf e V).2.2).1 (hf ▸ (chartOf e U).2.2)⟩,
      0, .const _ (chartOf e U).2, le_rfl, fun _ _ => rfl, fun _ _ => rfl, rfl,
      Subtype.ext (ContinuousMap.ext (congrFun hf)).symm⟩
  map_id U := DiskConfig.Hom.ext (Subtype.ext (ContinuousMap.ext fun x =>
    (e U).apply_symm_apply x)) rfl rfl
  map_comp {U V W} f g := DiskConfig.Hom.ext (Subtype.ext (ContinuousMap.ext fun x =>
    congrArg (e W) (Subtype.ext (congrArg Subtype.val
      ((e V).symm_apply_apply ⟨_, leOfHom f ((e U).symm x).2⟩)).symm)))
    (add_zero 0).symm
    (ContinuousMap.ext fun t => by
      by_cases h : t ≤ (0 : ℝ)
      · exact (if_pos h).symm
      · refine ((if_neg h).trans (Subtype.ext (ContinuousMap.ext fun x => ?_))).symm
        exact congrArg Subtype.val ((e V).symm_apply_apply _))

/-- `γ_e : N(Disj(M)) → D(M)` on coherent nerves, `Disj(M)` taken locally discrete, for a
parametrization `e` of every disk union.
See more: Lurie, Higher Algebra, Remark 5.5.2.12.
Catalogue: ht-con-comparison-functor-n-disj-m-d-m. -/
def DisjointDisks.comparisonOf {n : DisjointDisks k M → ℕ}
    (e : ∀ U : DisjointDisks k M, U.1 ≃ₜ Fin (n U) × 𝔼 k) :
    topCoherentNerve (LocallyDiscreteTop (DisjointDisks k M)) ⟶ DiskConfig.nerve k M :=
  topCoherentNerve.map (EnrichedFunctor.ofContinuousMap
    (fun _ _ _ => continuous_of_discreteTopology)
    DiskConfig.continuous_comp (C := LocallyDiscreteTop (DisjointDisks k M))
    (DisjointDisks.toDiskConfigOf e) fun _ _ => continuous_of_discreteTopology)

/-- The chosen parametrization `e_U : U ≃ₜ Fin n_U × ℝᵏ` of `U ∈ Disj(M)` (by choice).
See more: Lurie, Higher Algebra, Remark 5.5.2.12.
Catalogue: ht-con-comparison-functor-n-disj-m-d-m. -/
def DisjointDisks.param (U : DisjointDisks k M) :=
  U.2.2.choose_spec.some

/-- `γ` on objects at the chosen parametrization: `U ↦ (Fin n × ℝᵏ ≃ U ⊆ M)`.
See more: Lurie, Higher Algebra, Remark 5.5.2.12.
Catalogue: ht-con-comparison-functor-n-disj-m-d-m. -/
def DisjointDisks.chart (U : DisjointDisks k M) : DiskConfig k M :=
  DisjointDisks.chartOf DisjointDisks.param U

/-- `γ : Disj(M) → D(M)` at the chosen parametrization: `U ⊆ V` goes to `f = j_V⁻¹ ∘ j_U`
with the constant isotopy.
See more: Lurie, Higher Algebra, Remark 5.5.2.12.
Catalogue: ht-con-comparison-functor-n-disj-m-d-m. -/
def DisjointDisks.toDiskConfig (k : ℕ) (M : Type u) [TopologicalSpace M] :
    DisjointDisks k M ⥤ DiskConfig k M :=
  DisjointDisks.toDiskConfigOf DisjointDisks.param

/-- `γ : N(Disj(M)) → D(M)` on coherent nerves at the chosen parametrization.
See more: Lurie, Higher Algebra, Remark 5.5.2.12.
Catalogue: ht-con-comparison-functor-n-disj-m-d-m. -/
def DisjointDisks.comparison (k : ℕ) (M : Type u) [TopologicalSpace M] :
    topCoherentNerve (LocallyDiscreteTop (DisjointDisks k M)) ⟶ DiskConfig.nerve k M :=
  DisjointDisks.comparisonOf DisjointDisks.param

/-- `N(F)` for a functor `F` between locally discrete categories.
See more: Lurie, Higher Algebra, Remark 5.5.2.7.
Catalogue: ht-def-topological-chiral-homology. -/
def discreteNerveMap {J : Type u} [Category.{u} J] (F : J ⥤ OpenDisk.Tensor k M) :
    topCoherentNerve (LocallyDiscreteTop J) ⟶
      topCoherentNerve (LocallyDiscreteTop (OpenDisk.Tensor k M)) :=
  topCoherentNerve.map (EnrichedFunctor.ofContinuousMap
    (fun _ _ _ => continuous_of_discreteTopology)
    (fun _ _ _ => continuous_of_discreteTopology) (C := LocallyDiscreteTop J)
    (D := LocallyDiscreteTop (OpenDisk.Tensor k M)) F fun _ _ => continuous_of_discreteTopology)

/-- The topological chiral homology `∫_U A` of `U ⊆ M` with coefficients in an
`E_M`-algebra `A : E_M^⊗ → C^⊗`: an ordering `V ↦ (V₁, …, Vₙ)` of the components of
each `V ∈ Disj(M)`, `V ⊆ U`, and `colim_{V} A(V₁) ⊗ ⋯ ⊗ A(Vₙ)`; `∫_U A` is the apex
`obj`. The source takes `U` open; here `U` is any subset, and for `U` not open the
colimit runs over the disk unions inside `U`.
See more: Lurie, Higher Algebra, Definition 5.5.2.6.
Catalogue: ht-def-topological-chiral-homology. -/
structure TopologicalChiralHomology {C : SSet.{u}} (q : C ⟶ SSet.finPointedNerve.{u})
    (A : ManifoldLittleCubes.nerve k M ⟶ C) (U : Set M) where
  /-- `V ↦ (V₁, …, Vₙ) ∈ Disk(M)^⊗`. -/
  components : {V : DisjointDisks k M // V.1 ⊆ U} ⥤ OpenDisk.Tensor k M
  /-- The listed disks `V₁, …, Vₙ` cover `V`. -/
  iUnion_components (V) : ⋃ i, ((components.obj V).obj.obj i).1 = V.1.1
  /-- The listed disks are pairwise disjoint. -/
  pairwise_disjoint (V) :
    Pairwise fun i i' =>
      Disjoint ((components.obj V).obj.obj i).1 ((components.obj V).obj.obj i').1
  /-- `∫_U A = colim_V ⊗ᵢ A(Vᵢ)`. -/
  toTensorColimit : SSet.TensorColimit q
    (discreteNerveMap components ≫ OpenDisk.tensorToManifoldLittleCubesNerve k M ≫ A)

/-- The object `∫_U A ∈ C`.
See more: Lurie, Higher Algebra, Definition 5.5.2.6.
Catalogue: ht-def-topological-chiral-homology. -/
def TopologicalChiralHomology.obj {C : SSet.{u}} {q : C ⟶ SSet.finPointedNerve.{u}}
    {A : ManifoldLittleCubes.nerve k M ⟶ C} {U : Set M} (T : TopologicalChiralHomology q A U) :
    (SSet.underlyingCategory q) _⦋0⦌ :=
  SSet.coconeApex T.toTensorColimit.cocone

/-- `∫_U A` for `A : O^⊗ → C^⊗` and `ψ : E_M^⊗ → O^⊗`: `∫_U (ψ ∘ A)` (`U` any
subset).
See more: Lurie, Higher Algebra, Remark 5.5.2.9.
Catalogue: ht-not-abuse-of-notation-topological-chiral-homology-along-a-map-of. -/
abbrev TopologicalChiralHomology.along {O C : SSet.{u}} (q : C ⟶ SSet.finPointedNerve.{u})
    (ψ : ManifoldLittleCubes.nerve k M ⟶ O) (A : O ⟶ C) (U : Set M) : Type u :=
  TopologicalChiralHomology q (ψ ≫ A) U

/-- `∫_M A` of a nonunital `E_M`-algebra `A` (named for `M` connected): `colim` over
`Disj(M)^nu` of `⊗ᵢ A(Vᵢ)`, through `(E_M^⊗)_nu`; the global sections of the factorizable
cosheaf of `A` on `Ran(M)` (HA Theorem 5.5.4.14).
See more: Lurie, Higher Algebra, §5.5, unnumbered (p. 963-964, prose before Remark 5.5.0.1).
See more: Lurie, Higher Algebra, §5.5, prose (p. 964).
Catalogue: ht-con-factorization-homology. -/
structure FactorizationHomology (k : ℕ) (M : Type) [TopologicalSpace M] {C : SSet.{0}}
    (q : C ⟶ SSet.finPointedNerve.{0})
    (A : (SSet.nonunitalSuboperad (ManifoldLittleCubes.finProj k M) : SSet.{0}) ⟶ C) where
  /-- `V ↦ (V₁, …, Vₙ) ∈ Disk(M)^⊗`. -/
  components : DisjointDisks.Nu k M ⥤ OpenDisk.Tensor k M
  /-- The listed disks `V₁, …, Vₙ` cover `V`. -/
  iUnion_components (V) : ⋃ i, ((components.obj V).obj.obj i).1 = V.obj.obj.1
  /-- The listed disks are pairwise disjoint. -/
  pairwise_disjoint (V) :
    Pairwise fun i i' =>
      Disjoint ((components.obj V).obj.obj i).1 ((components.obj V).obj.obj i').1
  /-- `π₀`-surjective inclusions give nonunital operations: `ψ ∘ N(components)` factors
  through `(E_M^⊗)_nu`. -/
  lift : topCoherentNerve (LocallyDiscreteTop (DisjointDisks.Nu k M)) ⟶
    (SSet.nonunitalSuboperad (ManifoldLittleCubes.finProj k M) : SSet.{0})
  /-- `lift` followed by the inclusion `(E_M^⊗)_nu ⊆ E_M^⊗` is `ψ ∘ N(components)`. -/
  lift_ι : lift ≫ (SSet.nonunitalSuboperad (ManifoldLittleCubes.finProj k M)).ι =
    discreteNerveMap components ≫ OpenDisk.tensorToManifoldLittleCubesNerve k M
  /-- `∫_M A = colim_{Disj(M)^nu} ⊗ᵢ A(Vᵢ)`. -/
  toTensorColimit : SSet.TensorColimit q (lift ≫ A)

/-- The object `∫_M A ∈ C`, the apex of the colimit cocone.
See more: Lurie, Higher Algebra, §5.5, unnumbered (p. 963-964, prose before Remark 5.5.0.1).
See more: Lurie, Higher Algebra, §5.5, prose (p. 964).
Catalogue: ht-con-factorization-homology. -/
def FactorizationHomology.obj {k : ℕ} {M : Type} [TopologicalSpace M] {C : SSet.{0}}
    {q : C ⟶ SSet.finPointedNerve.{0}}
    {A : (SSet.nonunitalSuboperad (ManifoldLittleCubes.finProj k M) : SSet.{0}) ⟶ C}
    (T : FactorizationHomology k M q A) : (SSet.underlyingCategory q) _⦋0⦌ :=
  SSet.coconeApex T.toTensorColimit.cocone

end Topology
