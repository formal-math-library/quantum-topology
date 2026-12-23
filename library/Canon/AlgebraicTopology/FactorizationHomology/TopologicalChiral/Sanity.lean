import Canon.AlgebraicTopology.FactorizationHomology.TopologicalChiral
import Canon.HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.FreeAlgebra
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Order.IntermediateValue

open CategoryTheory Simplicial Topology Opposite SSet

noncomputable section

/-- Euclidean `k`-space `ℝᵏ`. -/
local notation "𝔼" k:max => EuclideanSpace ℝ (Fin k)

namespace TopologicalChiralSanity

/-- A vertex of `Alg^nu_{E_M}(C)` carries inert edges of `(E_M^⊗)_nu` to inert edges of `C^⊗`.
Catalogue: ht-not-notation-for-the-category-of-nonunital-e-m-algebra-objects. -/
theorem nonunitalManifoldAlgebras_inert (k : ℕ) (M : Type) [TopologicalSpace M] {C : SSet.{0}}
    (q : C ⟶ finPointedNerve.{0}) {v}
    (hv : v ∈ (nonunitalManifoldAlgebras k M q).obj (op ⦋0⦌)) (e)
    (he : IsInertOver ((nonunitalSuboperad (ManifoldLittleCubes.finProj k M ≫ 𝟙 _)).ι ≫
      ManifoldLittleCubes.finProj k M ≫ 𝟙 _) e) :
    IsInertOver (q ≫ 𝟙 _) ((relativeFunctorSpace.toHom v).app _ e) := by
  simp only [nonunitalManifoldAlgebras, nonunitalAlgebras, edgePreservingFunctors,
    Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion, Set.mem_sUnion] at hv
  obtain ⟨_, ⟨B, hB, rfl⟩, hvB⟩ := hv
  exact hB v hvB e he

/-- Conversely, a functor `(E_M^⊗)_nu → C^⊗` over `N(Fin∗)` preserving inert edges is a
vertex of `Alg^nu_{E_M}(C)`.
Catalogue: ht-not-notation-for-the-category-of-nonunital-e-m-algebra-objects. -/
theorem mem_nonunitalManifoldAlgebras (k : ℕ) (M : Type) [TopologicalSpace M] {C : SSet.{0}}
    (q : C ⟶ finPointedNerve.{0})
    (v : (relativeFunctorSpace
      ((nonunitalSuboperad (ManifoldLittleCubes.finProj k M ≫ 𝟙 _)).ι ≫
        ManifoldLittleCubes.finProj k M) q) _⦋0⦌)
    (hv : ∀ e, IsInertOver
      ((nonunitalSuboperad (ManifoldLittleCubes.finProj k M ≫ 𝟙 _)).ι ≫
        ManifoldLittleCubes.finProj k M ≫ 𝟙 _) e →
        IsInertOver (q ≫ 𝟙 _) ((relativeFunctorSpace.toHom v).app _ e)) :
    v ∈ (nonunitalManifoldAlgebras k M q).obj (op ⦋0⦌) := by
  have hle : Subcomplex.ofSimplex v ≤ nonunitalManifoldAlgebras k M q := by
    refine le_sSup fun s hs => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨g, rfl⟩ := hs
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, Functor.map_id_apply]
    exact hv
  exact hle _ (Subcomplex.mem_ofSimplex_obj v)

/-- `∅ ∈ Disj(M)` (`S = ∅`): the empty disk union is an object.
Catalogue: ht-def-disj-m-the-poset-of-open-disjoint-disk-unions-in-a-manifold. -/
theorem exists_disjointDisks_empty (k : ℕ) (M : Type) [TopologicalSpace M] :
    ∃ U : DisjointDisks k M, U.1 = ∅ :=
  ⟨⟨∅, isOpen_empty, 0, ⟨Homeomorph.mk (Equiv.equivOfIsEmpty _ _)
    (IsOpenEmbedding.of_isEmpty _).continuous
    (IsOpenEmbedding.of_isEmpty _).continuous⟩⟩, rfl⟩

/-- The point `{0} ⊆ ℝ` is homeomorphic to `Fin 1 × ℝ⁰` but not open, so not in `Disj(ℝ)`
(`k = 0`).
Catalogue: ht-def-disj-m-the-poset-of-open-disjoint-disk-unions-in-a-manifold. -/
theorem not_exists_disjointDisks_singleton : ¬ ∃ U : DisjointDisks 0 ℝ, U.1 = {0} := by
  rintro ⟨U, hU⟩
  exact not_isOpen_singleton (0 : ℝ) (hU ▸ U.2.1)

/-- Two disks included in one disk: `π₀` is surjective (though not injective).
Catalogue: ht-def-disj-m-nu-the-subcategory-of-nonempty-disk-unions-with-0-sur. -/
theorem isPiZeroSurjective_two_into_one :
    IsPiZeroSurjective (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 2 3) (Set.Ioo (-1) 4) := by
  intro y hy
  refine ⟨1 / 2, Or.inl ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [isPreconnected_Ioo.connectedComponentIn hy]
  constructor <;> norm_num

/-- One disk included in two disks: the component `(2, 3)` is missed, so not `π₀`-surjective.
Catalogue: ht-def-disj-m-nu-the-subcategory-of-nonempty-disk-unions-with-0-sur. -/
theorem not_isPiZeroSurjective_one_into_two :
    ¬ IsPiZeroSurjective (Set.Ioo (0 : ℝ) 1) (Set.Ioo 0 1 ∪ Set.Ioo 2 3) := by
  intro h
  have h5 : (5 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 2 3 :=
    Or.inr ⟨by norm_num, by norm_num⟩
  obtain ⟨x, hx, hxc⟩ := h (5 / 2) h5
  have h32 : (3 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 2 3 :=
    connectedComponentIn_subset _ _
    (isPreconnected_connectedComponentIn.Icc_subset hxc (mem_connectedComponentIn h5)
      ⟨by linarith [hx.2], by norm_num⟩)
  rcases h32 with h | h <;> norm_num at h

/-- Every object of `Disj(M)^nu` is nonempty.
Catalogue: ht-def-disj-m-nu-the-subcategory-of-nonempty-disk-unions-with-0-sur. -/
theorem disjointDisksNu_nonempty (k : ℕ) (M : Type) [TopologicalSpace M]
    (V : DisjointDisks.Nu k M) : V.obj.obj.1.Nonempty :=
  V.obj.property

/-- `ℝᵏ` is a `k`-manifold.
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
theorem isTopManifold_euclidean (k : ℕ) : IsTopManifold k (𝔼 k) :=
  ⟨⟨inferInstance, fun _ =>
    ⟨Set.univ, isOpen_univ, trivial, ⟨Homeomorph.Set.univ _⟩⟩⟩, inferInstance⟩

/-- The empty space is a `k`-manifold for every `k`.
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
theorem isTopManifold_empty (k : ℕ) : IsTopManifold k Empty :=
  ⟨⟨inferInstance, fun x => x.elim⟩, inferInstance⟩

/-- The empty configuration `∅ → M`.
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
abbrev emptyConfig (k : ℕ) (M : Type) [TopologicalSpace M] : DiskConfig k M :=
  ⟨0, (⟨⟨isEmptyElim, (IsOpenEmbedding.of_isEmpty isEmptyElim).continuous⟩,
    IsOpenEmbedding.of_isEmpty _⟩ : EmbeddingSpace (Fin 0 × 𝔼 k) M)⟩

/-- The empty configuration (`S = ∅`) is an object of `D(M)` with a morphism to every object.
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
theorem emptyConfig_hom (k : ℕ) (M : Type) [TopologicalSpace M] (j : DiskConfig k M) :
    Nonempty (emptyConfig k M ⟶ j) :=
  ⟨(⟨(⟨⟨isEmptyElim, (IsOpenEmbedding.of_isEmpty isEmptyElim).continuous⟩,
    IsOpenEmbedding.of_isEmpty _⟩ : EmbeddingSpace (Fin 0 × 𝔼 k) (Fin j.1 × 𝔼 k)), 0,
    .const _ (emptyConfig k M).2, le_rfl, fun _ _ => rfl,
    fun _ _ => rfl, rfl, Subtype.ext (ContinuousMap.ext fun x => isEmptyElim x)⟩ :
      DiskConfig.Hom _ _)⟩

/-- `γ(U)` is a parametrization of `U`: its image is `U`.
Catalogue: ht-con-comparison-functor-n-disj-m-d-m. -/
theorem range_toDiskConfig_obj (k : ℕ) (M : Type) [TopologicalSpace M] (U : DisjointDisks k M) :
    Set.range ((DisjointDisks.toDiskConfig k M).obj U).2.1 = U.1 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    exact (U.2.2.choose_spec.some.symm x).2
  · intro y hy
    exact ⟨U.2.2.choose_spec.some ⟨y, hy⟩,
      congrArg Subtype.val (U.2.2.choose_spec.some.symm_apply_apply ⟨y, hy⟩)⟩

/-- `γ` sends `U ⊆ V` to a strictly commuting triangle `j_V ∘ f = j_U`.
Catalogue: ht-con-comparison-functor-n-disj-m-d-m. -/
theorem toDiskConfig_map_strict (k : ℕ) (M : Type) [TopologicalSpace M] {U V : DisjointDisks k M}
    (f : U ⟶ V) :
    EmbeddingSpace.precomp (N := M) ((DisjointDisks.toDiskConfig k M).map f).emb.1
      ((DisjointDisks.toDiskConfig k M).map f).emb.2 ((DisjointDisks.toDiskConfig k M).obj V).2 =
      ((DisjointDisks.toDiskConfig k M).obj U).2 :=
  ((DisjointDisks.toDiskConfig k M).map f).path_len.symm

/-- `γ(∅)` is the empty configuration (`n = 0`), the degenerate case `S = ∅`; this holds for
every parametrization `e`, so in particular for the chosen one.
Catalogue: ht-con-comparison-functor-n-disj-m-d-m. -/
theorem toDiskConfig_obj_empty (k : ℕ) (M : Type) [TopologicalSpace M]
    {n : DisjointDisks k M → ℕ} (e : ∀ U : DisjointDisks k M, U.1 ≃ₜ Fin (n U) × 𝔼 k)
    (U : DisjointDisks k M) (hU : U.1 = ∅) :
    ((DisjointDisks.toDiskConfigOf e).obj U).1 = 0 ∧
      ((DisjointDisks.toDiskConfig k M).obj U).1 = 0 := by
  have key : ∀ {m : DisjointDisks k M → ℕ}
      (f : ∀ U : DisjointDisks k M, U.1 ≃ₜ Fin (m U) × 𝔼 k), m U = 0 := fun {m} f => by
    by_contra h
    exact Set.Nonempty.ne_empty ⟨_, ((f U).symm (⟨0, Nat.pos_of_ne_zero h⟩, 0)).2⟩ hU
  exact ⟨key e, key DisjointDisks.param⟩

/-- A connected `V` is listed as exactly one disk: the listed disks are nonempty, open, pairwise
disjoint and cover `V`, so they are its connected components.
Catalogue: ht-def-topological-chiral-homology. -/
theorem TopologicalChiralHomology.len_eq_one_of_isConnected {k : ℕ} {M : Type}
    [TopologicalSpace M] {C : SSet.{0}} {q : C ⟶ finPointedNerve.{0}}
    {A : ManifoldLittleCubes.nerve k M ⟶ C} {U : Set M} (T : TopologicalChiralHomology q A U)
    (V : {V : DisjointDisks k M // V.1 ⊆ U}) (hV : IsConnected V.1.1) :
    (T.components.obj V).obj.len = 1 := by
  have hne (i) : ((T.components.obj V).obj.obj i).1.Nonempty := by
    obtain ⟨e⟩ := ((T.components.obj V).obj.obj i).2.2
    exact ⟨_, (e.symm 0).2⟩
  have hop (i) : IsOpen ((T.components.obj V).obj.obj i).1 :=
    ((T.components.obj V).obj.obj i).2.1
  have hsub (i) : ((T.components.obj V).obj.obj i).1 ⊆ V.1.1 :=
    T.iUnion_components V ▸ Set.subset_iUnion (fun i => ((T.components.obj V).obj.obj i).1) i
  obtain ⟨x, hx⟩ := hV.nonempty
  rw [← T.iUnion_components V] at hx
  obtain ⟨i, -⟩ := Set.mem_iUnion.1 hx
  by_contra h1
  have : Nontrivial (Fin (T.components.obj V).obj.len) :=
    Fin.nontrivial_iff_two_le.2 (by have := i.pos; omega)
  obtain ⟨i', hi'⟩ := exists_ne i
  have hVi : V.1.1 ⊆ ((T.components.obj V).obj.obj i).1 := by
    refine hV.isPreconnected.subset_left_of_subset_union (hop i)
      (isOpen_iUnion fun j => isOpen_iUnion fun (_ : j ≠ i) => hop j)
      (Set.disjoint_iUnion_right.2 fun j => Set.disjoint_iUnion_right.2 fun hj =>
        T.pairwise_disjoint V (Ne.symm hj)) (fun y hy => ?_)
      (by obtain ⟨z, hz⟩ := hne i; exact ⟨z, hsub i hz, hz⟩)
    rw [← T.iUnion_components V] at hy
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨j, hji, hj⟩)
  obtain ⟨z, hz⟩ := hne i'
  exact Set.disjoint_left.1 (T.pairwise_disjoint V hi') hz (hVi (hsub i' hz))

/-- The listed disks of `V` cover `V`.
Catalogue: ht-def-topological-chiral-homology. -/
theorem TopologicalChiralHomology.mem_components {k : ℕ} {M : Type} [TopologicalSpace M]
    {C : SSet.{0}} {q : C ⟶ finPointedNerve.{0}} {A : ManifoldLittleCubes.nerve k M ⟶ C}
    {U : Set M} (T : TopologicalChiralHomology q A U) (V) {x : M} (hx : x ∈ V.1.1) :
    ∃ i, x ∈ ((T.components.obj V).obj.obj i).1 := by
  rw [← T.iUnion_components V] at hx
  exact Set.mem_iUnion.1 hx

/-- Each listed disk of `V` lies in `V`.
Catalogue: ht-def-topological-chiral-homology. -/
theorem TopologicalChiralHomology.component_subset {k : ℕ} {M : Type} [TopologicalSpace M]
    {C : SSet.{0}} {q : C ⟶ finPointedNerve.{0}} {A : ManifoldLittleCubes.nerve k M ⟶ C}
    {U : Set M} (T : TopologicalChiralHomology q A U) (V) (i) :
    ((T.components.obj V).obj.obj i).1 ⊆ V.1.1 :=
  T.iUnion_components V ▸ Set.subset_iUnion (fun i => ((T.components.obj V).obj.obj i).1) i

/-- Over `U = ∅` every `V` is listed as the empty tuple: a listed disk is nonempty and lies in
`V ⊆ ∅`.
Catalogue: ht-def-topological-chiral-homology. -/
theorem TopologicalChiralHomology.len_eq_zero_of_subset_empty {k : ℕ} {M : Type}
    [TopologicalSpace M] {C : SSet.{0}} {q : C ⟶ finPointedNerve.{0}}
    {A : ManifoldLittleCubes.nerve k M ⟶ C} (T : TopologicalChiralHomology q A ∅)
    (V : {V : DisjointDisks k M // V.1 ⊆ ∅}) : (T.components.obj V).obj.len = 0 := by
  by_contra h
  obtain ⟨e⟩ := ((T.components.obj V).obj.obj ⟨0, Nat.pos_of_ne_zero h⟩).2.2
  exact V.2 (TopologicalChiralHomology.component_subset T V _ (e.symm 0).2)

/-- `∫_U A` along the identity of `E_M^⊗` is `∫_U A` (HA Remark 5.5.2.9 consistency).
Catalogue: ht-not-abuse-of-notation-topological-chiral-homology-along-a-map-of. -/
theorem along_id {k : ℕ} {M : Type} [TopologicalSpace M] {C : SSet.{0}}
    (q : C ⟶ finPointedNerve.{0}) (A : ManifoldLittleCubes.nerve k M ⟶ C) (U : Set M) :
    TopologicalChiralHomology.along q (𝟙 _) A U = TopologicalChiralHomology q A U := by
  simp only [TopologicalChiralHomology.along, Category.id_comp]

/-- Along `ψ ≫ φ`, `∫_U A` is `∫_U (φ ∘ A)` along `ψ`.
Catalogue: ht-not-abuse-of-notation-topological-chiral-homology-along-a-map-of. -/
theorem along_comp {k : ℕ} {M : Type} [TopologicalSpace M] {O O' C : SSet.{0}}
    (q : C ⟶ finPointedNerve.{0}) (ψ : ManifoldLittleCubes.nerve k M ⟶ O) (φ : O ⟶ O')
    (A : O' ⟶ C) (U : Set M) :
    TopologicalChiralHomology.along q (ψ ≫ φ) A U =
      TopologicalChiralHomology.along q ψ (φ ≫ A) U := by
  simp only [TopologicalChiralHomology.along, Category.assoc]

/-- Every object of `Disj(M)^nu` has at least one listed disk.
Catalogue: ht-con-factorization-homology. -/
theorem FactorizationHomology.components_pos {k : ℕ} {M : Type} [TopologicalSpace M]
    {C : SSet.{0}} {q : C ⟶ finPointedNerve.{0}}
    {A : (nonunitalSuboperad (ManifoldLittleCubes.finProj k M) : SSet.{0}) ⟶ C}
    (T : FactorizationHomology k M q A) (V : DisjointDisks.Nu k M) :
    0 < (T.components.obj V).obj.len := by
  obtain ⟨x, hx⟩ := V.obj.property
  rw [← T.iUnion_components V] at hx
  obtain ⟨i, -⟩ := Set.mem_iUnion.1 hx
  exact i.pos

/-- The listed disks of `V ∈ Disj(M)^nu` cover `V`.
Catalogue: ht-con-factorization-homology. -/
theorem FactorizationHomology.mem_components {k : ℕ} {M : Type} [TopologicalSpace M]
    {C : SSet.{0}} {q : C ⟶ finPointedNerve.{0}}
    {A : (nonunitalSuboperad (ManifoldLittleCubes.finProj k M) : SSet.{0}) ⟶ C}
    (T : FactorizationHomology k M q A) (V : DisjointDisks.Nu k M) {x : M}
    (hx : x ∈ V.obj.obj.1) : ∃ i, x ∈ ((T.components.obj V).obj.obj i).1 := by
  rw [← T.iUnion_components V] at hx
  exact Set.mem_iUnion.1 hx

/-- The Euclidean plane `ℝ²` as an object of `Man(2)` (HA Definition 5.5.2.11).
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
def euclideanPlane : TopManifold.{0} 2 where
  carrier := 𝔼 2
  isTopManifold := isTopManifold_euclidean 2

/-- The one-disk configuration `Fin 1 × ℝ¹ ≃ ℝ¹` of `D(ℝ¹)`.
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
def lineConfig : DiskConfig 1 (𝔼 1) :=
  ⟨1, (⟨⟨Homeomorph.uniqueProd (Fin 1) (𝔼 1),
      (Homeomorph.uniqueProd (Fin 1) (𝔼 1)).continuous⟩,
    (Homeomorph.uniqueProd (Fin 1) (𝔼 1)).isOpenEmbedding⟩ :
      EmbeddingSpace (Fin 1 × 𝔼 1) (𝔼 1))⟩

/-- The embedding `(i, x) ↦ x + c` of `Fin 1 × ℝ¹` onto `ℝ¹`.
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
def shiftEmb (c : ℝ) : EmbeddingSpace (Fin 1 × 𝔼 1) (𝔼 1) :=
  let h := (Homeomorph.uniqueProd (Fin 1) (𝔼 1)).trans
    (Homeomorph.addRight (c • EuclideanSpace.single 0 1))
  ⟨⟨h, h.continuous⟩, h.isOpenEmbedding⟩

/-- The translation `(i, x) ↦ (i, x + c)` of `Fin 1 × ℝ¹`.
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
def selfShift (c : ℝ) : EmbeddingSpace (Fin 1 × 𝔼 1) (Fin 1 × 𝔼 1) :=
  let h := (Homeomorph.refl (Fin 1)).prodCongr
    (Homeomorph.addRight (c • EuclideanSpace.single 0 1))
  ⟨⟨h, h.continuous⟩, h.isOpenEmbedding⟩

/-- The isotopy `t ↦ ((i, x) ↦ x + s(t))` in `Emb(Fin 1 × ℝ¹, ℝ¹)`.
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
def translatePath (s : C(ℝ, ℝ)) : C(ℝ, EmbeddingSpace (Fin 1 × 𝔼 1) (𝔼 1)) :=
  ⟨fun t => shiftEmb (s t), by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    change Continuous fun p : ℝ × (Fin 1 × 𝔼 1) =>
      p.2.2 + s p.1 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    fun_prop⟩

/-- The morphism `lineConfig → lineConfig` of `D(ℝ¹)` with embedding the translation by
`s(1)` and isotopy `t ↦ (x ↦ x + s(t))`, of length `1`, for `s` vanishing on `t ≤ 0` and
constant on `t ≥ 1`.
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
def lineMove (s : C(ℝ, ℝ)) (h0 : ∀ t ≤ 0, s t = 0) (h1 : ∀ t, 1 ≤ t → s t = s 1) :
    lineConfig ⟶ lineConfig :=
  (⟨selfShift (s 1), 1, translatePath s, zero_le_one,
    fun t ht => by
      change shiftEmb (s t) = shiftEmb (s 0)
      rw [h0 t ht, h0 0 le_rfl],
    fun t ht => by
      change shiftEmb (s t) = shiftEmb (s 1)
      rw [h1 t ht],
    by
      change shiftEmb (s 0) = _
      rw [h0 0 le_rfl]
      refine Subtype.ext (ContinuousMap.ext fun y => ?_)
      change y.2 + (0 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = y.2
      rw [zero_smul, add_zero],
    Subtype.ext (ContinuousMap.ext fun _ => rfl)⟩ : DiskConfig.Hom lineConfig lineConfig)

/-- The isotopy of `lineMove s` is `t ↦ (x ↦ x + s(t))`.
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
theorem lineMove_path_apply (s : C(ℝ, ℝ)) (h0 : ∀ t ≤ 0, s t = 0)
    (h1 : ∀ t, 1 ≤ t → s t = s 1) (t : ℝ) (y : Fin 1 × 𝔼 1) :
    ((lineMove s h0 h1).path t).1 y = y.2 + s t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
  rfl

/-- A morphism of `D(ℝ¹)` that is neither an identity nor a strict triangle: the translation
`x ↦ x + 1` of the one-disk configuration, with the isotopy `t ↦ (x ↦ x + t)`, `t ∈ [0, 1]`,
from `j` to `j ∘ f` (HA Definition 5.5.2.11: morphisms are embeddings with an isotopy).
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
def lineShift : lineConfig ⟶ lineConfig :=
  lineMove ⟨fun t => max 0 (min t 1), by fun_prop⟩
    (fun t ht => max_eq_left (min_le_of_left_le ht))
    (fun t ht => by
      change max 0 (min t 1) = max 0 (min 1 1)
      rw [min_eq_right ht, min_self])

/-- `lineShift` stated as a term of `DiskConfig.Hom`: the morphism of `D(ℝ¹)` from the one-disk
configuration to itself with embedding the translation `x ↦ x + 1` and isotopy
`t ↦ (x ↦ x + t)`, `t ∈ [0, 1]` (HA Definition 5.5.2.11).
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
def lineShiftHom : DiskConfig.Hom lineConfig lineConfig :=
  lineShift

/-- The isotopy of `lineShiftHom` is not constant: at time `0` it is `x ↦ x`, at time `1` it is
`x ↦ x + 1`.
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
theorem lineShiftHom_path_ne : lineShiftHom.path 0 ≠ lineShiftHom.path 1 := by
  intro h
  have h2 := congrArg (fun e : EmbeddingSpace (Fin 1 × 𝔼 1) (𝔼 1) =>
    e.1 ((0 : Fin 1), (0 : 𝔼 1)) 0) h
  change (0 : 𝔼 1) 0 + max 0 (min (0 : ℝ) 1) * 1 =
    (0 : 𝔼 1) 0 + max 0 (min (1 : ℝ) 1) * 1 at h2
  norm_num at h2

/-- A loop of `D(ℝ¹)` at the one-disk configuration: embedding the identity translation, isotopy
the push `x ↦ x + min(t, 1 - t)` out and back.
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
def lineLoop : lineConfig ⟶ lineConfig :=
  lineMove ⟨fun t => max 0 (min t (1 - t)), by fun_prop⟩
    (fun t ht => max_eq_left (min_le_of_left_le ht))
    (fun t ht => by
      change max 0 (min t (1 - t)) = max 0 (min 1 (1 - 1))
      rw [max_eq_left (min_le_of_right_le (by linarith)),
        max_eq_left (min_le_of_right_le (by norm_num))])

/-- The loop of `D(ℝ¹)` at the one-disk configuration with the constant isotopy of
length `1`.
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
def lineConst : lineConfig ⟶ lineConfig :=
  lineMove (ContinuousMap.const ℝ 0) (fun _ _ => rfl) (fun _ _ => rfl)

/-- The isotopy of `lineLoop`.
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
theorem lineLoop_path_apply (t : ℝ) (y : Fin 1 × 𝔼 1) :
    (lineLoop.path t).1 y =
      y.2 + max 0 (min t (1 - t)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
  rfl

/-- The isotopy of `lineConst`.
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
theorem lineConst_path_apply (t : ℝ) (y : Fin 1 × 𝔼 1) :
    (lineConst.path t).1 y = y.2 + (0 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
  rfl

/-- Morphisms of `D(M)` are separated by their isotopies: two endomorphisms of the one-disk
configuration of `D(ℝ¹)` with the same embedding and the same length differ, because one isotopy
is constant and the other is not. Morphisms carry isotopies; they are not strict triangles.
Catalogue: ht-def-the-topological-category-man-k-and-the-category-d-m-of-disk. -/
theorem exists_endo_ne_id :
    ∃ f g : lineConfig ⟶ lineConfig, f.emb = g.emb ∧ f.len = g.len ∧ f ≠ g := by
  refine ⟨lineLoop, lineConst, ?_, rfl, fun h => ?_⟩
  · change selfShift (max 0 (min 1 (1 - 1))) = selfShift 0
    norm_num
  · have h2 : (lineLoop.path (1 / 2)).1 ((0 : Fin 1), (0 : 𝔼 1)) =
        (lineConst.path (1 / 2)).1 ((0 : Fin 1), (0 : 𝔼 1)) := by rw [h]
    have h3 := (lineLoop_path_apply (1 / 2) _).symm.trans (h2.trans (lineConst_path_apply _ _))
    have h4 := congrArg (fun x : 𝔼 1 => x 0) h3
    norm_num at h4

namespace Chiral

open HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.FreeAlgebra
  HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.FreeAlgebra.Model
  HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.FreeAlgebra.ThinSSet
  HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.FreeAlgebra.Aux
  MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits SimplicialCategory

variable {k : ℕ} {M : Type} [TopologicalSpace M]

/-- The number of components of a disk union (the chosen `n` with `V ≃ₜ Fin n × ℝᵏ`).
Catalogue: ht-def-topological-chiral-homology. -/
def ncomp (V : DisjointDisks k M) : ℕ := V.2.2.choose

/-- The chosen chart `V ≃ₜ Fin n × ℝᵏ` of a disk union.
Catalogue: ht-def-topological-chiral-homology. -/
def chart (V : DisjointDisks k M) : V.1 ≃ₜ Fin (ncomp V) × 𝔼 k := V.2.2.choose_spec.some

/-- The `i`-th disk `ℝᵏ ↪ V ⊆ M` of a disk union.
Catalogue: ht-def-topological-chiral-homology. -/
def diskEmb (V : DisjointDisks k M) (i : Fin (ncomp V)) (y : 𝔼 k) : M :=
  ((chart V).symm (i, y)).1

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem isOpenEmbedding_diskEmb (V : DisjointDisks k M) (i : Fin (ncomp V)) :
    IsOpenEmbedding (diskEmb V i) := by
  have h1 : IsOpenEmbedding fun y : 𝔼 k => (i, y) :=
    ⟨isEmbedding_prodMkRight i, by
      have : Set.range (fun y : 𝔼 k => (i, y)) = ({i} : Set (Fin (ncomp V))) ×ˢ Set.univ := by
        ext ⟨a, b⟩
        simp only [Set.mem_range, Prod.mk.injEq, eq_comm, exists_and_left, ↓existsAndEq,
          and_true, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ]
      rw [this]; exact (isOpen_discrete _).prod isOpen_univ⟩
  exact V.2.1.isOpenEmbedding_subtypeVal.comp ((chart V).symm.isOpenEmbedding.comp h1)

/-- The `i`-th component of a disk union, an open disk.
Catalogue: ht-def-topological-chiral-homology. -/
def disk (V : DisjointDisks k M) (i : Fin (ncomp V)) : OpenDisk k M :=
  ⟨Set.range (diskEmb V i), (isOpenEmbedding_diskEmb V i).isOpenMap.isOpen_range,
    ⟨(isOpenEmbedding_diskEmb V i).isEmbedding.toHomeomorph.symm⟩⟩

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem mem_disk {V : DisjointDisks k M} {i : Fin (ncomp V)} {x : M} :
    x ∈ (disk V i).1 ↔ ∃ hx : x ∈ V.1, (chart V ⟨x, hx⟩).1 = i := by
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨((chart V).symm (i, y)).2, ?_⟩
    change (chart V ((chart V).symm (i, y))).1 = i
    rw [Homeomorph.apply_symm_apply]
  · rintro ⟨hx, rfl⟩
    refine ⟨(chart V ⟨x, hx⟩).2, ?_⟩
    change ((chart V).symm ((chart V ⟨x, hx⟩).1, (chart V ⟨x, hx⟩).2)).1 = x
    rw [Prod.mk.eta, Homeomorph.symm_apply_apply]

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem disk_subset (V : DisjointDisks k M) (i : Fin (ncomp V)) : (disk V i).1 ⊆ V.1 :=
  fun _ hx => (mem_disk.1 hx).1

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem eq_of_mem_disk {V : DisjointDisks k M} {i j : Fin (ncomp V)} {x : M}
    (hi : x ∈ (disk V i).1) (hj : x ∈ (disk V j).1) : i = j := by
  obtain ⟨_, rfl⟩ := mem_disk.1 hi
  obtain ⟨_, rfl⟩ := mem_disk.1 hj
  rfl

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem mem_disk_self (V : DisjointDisks k M) (x : M) (hx : x ∈ V.1) :
    x ∈ (disk V (chart V ⟨x, hx⟩).1).1 :=
  mem_disk.2 ⟨hx, rfl⟩

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem iUnion_disk (V : DisjointDisks k M) : ⋃ i, (disk V i).1 = V.1 :=
  Set.Subset.antisymm (Set.iUnion_subset fun i => disk_subset V i)
    fun x hx => Set.mem_iUnion.2 ⟨_, mem_disk_self V x hx⟩

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem pairwise_disjoint_disk (V : DisjointDisks k M) :
    Pairwise fun i j => Disjoint (disk V i).1 (disk V j).1 := fun _ _ hij =>
  Set.disjoint_left.2 fun _ hi hj => hij (eq_of_mem_disk hi hj)

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem nonempty_iff_ncomp (V : DisjointDisks k M) : V.1.Nonempty ↔ ncomp V ≠ 0 := by
  constructor
  · rintro ⟨x, hx⟩ h
    exact (h ▸ (chart V ⟨x, hx⟩).1).elim0
  · intro h
    have i : Fin (ncomp V) := ⟨0, Nat.pos_of_ne_zero h⟩
    exact ⟨diskEmb V i 0, ((chart V).symm (i, 0)).2⟩

/-- For `V ⊆ W`, the component of `W` containing the `a`-th disk of `V`.
Catalogue: ht-def-topological-chiral-homology. -/
def idxMap {V W : DisjointDisks k M} (h : V.1 ⊆ W.1) (a : Fin (ncomp V)) : Fin (ncomp W) :=
  (chart W ⟨diskEmb V a 0, h ((chart V).symm (a, 0)).2⟩).1

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem disk_subset_idxMap {V W : DisjointDisks k M} (h : V.1 ⊆ W.1) (a : Fin (ncomp V)) :
    (disk V a).1 ⊆ (disk W (idxMap h a)).1 := by
  rintro _ ⟨y, rfl⟩
  have hc : Continuous fun y : 𝔼 k =>
      (chart W ⟨diskEmb V a y, h ((chart V).symm (a, y)).2⟩).1 :=
    continuous_fst.comp ((chart W).continuous.comp
      ((isOpenEmbedding_diskEmb V a).continuous.subtype_mk _))
  exact mem_disk.2 ⟨_, PreconnectedSpace.constant inferInstance hc⟩

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem idxMap_eq {V W : DisjointDisks k M} (h : V.1 ⊆ W.1) (a : Fin (ncomp V))
    (j : Fin (ncomp W)) {x : M} (hx : x ∈ (disk V a).1) (hj : x ∈ (disk W j).1) :
    idxMap h a = j :=
  eq_of_mem_disk (disk_subset_idxMap h a hx) hj

/-- The list `(V₁, …, Vₙ) ∈ Disk(M)^⊗` of the components of `V`.
Catalogue: ht-def-topological-chiral-homology. -/
def compsObj (V : DisjointDisks k M) : OpenDisk.Tensor k M := ⟨⟨ncomp V, disk V⟩⟩

/-- `V ⊆ W` as the morphism of `Disk(M)^⊗` sending each component of `V` into the component of
`W` containing it.
Catalogue: ht-def-topological-chiral-homology. -/
def compsMap {V W : DisjointDisks k M} (h : V.1 ⊆ W.1) : compsObj V ⟶ compsObj W :=
  ⟨fun a => some ⟨idxMap h a, homOfLE (disk_subset_idxMap h a)⟩,
    fun _ _ e _ => Set.inclusion_injective (leOfHom e),
    fun a b j e e' hab ha hb => by
      obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 (Option.some.inj ha)
      obtain ⟨hj, -⟩ := Sigma.mk.inj_iff.1 (Option.some.inj hb)
      rw [Set.disjoint_left]
      rintro z ⟨x, rfl⟩ ⟨y, hy⟩
      exact hab (eq_of_mem_disk x.2 ((congrArg Subtype.val hy) ▸ y.2))⟩

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem tensor_hom_ext {X Y : OpenDisk.Tensor k M} {f g : X ⟶ Y}
    (h : ∀ a, (f.hom a).map Sigma.fst = (g.hom a).map Sigma.fst) : f = g := by
  refine WideSubcategory.hom_ext _ (funext fun a => ?_)
  have ha := h a
  rcases hf : f.hom a with _ | ⟨j, p⟩ <;> rcases hg : g.hom a with _ | ⟨j', q⟩ <;>
    rw [hf, hg] at ha <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq] at ha
  all_goals first
    | rfl
    | (subst ha; exact congrArg some (Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))))

/-- `V ↦ (V₁, …, Vₙ)`, `Disj(M) → Disk(M)^⊗`.
Catalogue: ht-def-topological-chiral-homology. -/
def compsAll (k : ℕ) (M : Type) [TopologicalSpace M] :
    DisjointDisks k M ⥤ OpenDisk.Tensor k M where
  obj := compsObj
  map h := compsMap (leOfHom h)
  map_id V := tensor_hom_ext fun a => by
    change some (idxMap (leOfHom (𝟙 V)) a) = some a
    exact congrArg some (idxMap_eq _ a a (Set.mem_range_self 0) (Set.mem_range_self 0))
  map_comp {V W X} f g := tensor_hom_ext fun a => by
    change some (idxMap (leOfHom (f ≫ g)) a) = some (idxMap (leOfHom g) (idxMap (leOfHom f) a))
    exact congrArg some (idxMap_eq _ a _ (Set.mem_range_self 0)
      (disk_subset_idxMap _ _ (disk_subset_idxMap _ _ (Set.mem_range_self 0))))

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem isActive_comp {X Y Z : FinPointed} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : FinPointed.IsActive f)
    (hg : FinPointed.IsActive g) : FinPointed.IsActive (f ≫ g) := fun i hi => hf i (hg _ hi)

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem isActive_id (X : FinPointed) : FinPointed.IsActive (𝟙 X) := fun _ hi => hi

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem isActive_iso {X Y : FinPointed} (e : X ≅ Y) : FinPointed.IsActive e.hom := fun i hi => by
  have h := congrArg (fun φ : X ⟶ X => φ.hom.toFun i) e.hom_inv_id
  change e.inv.hom.toFun (e.hom.hom.toFun i) = i at h
  rw [hi, e.inv.hom.map_point] at h
  exact h.symm

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem isActive_fold (l : ℕ) : FinPointed.IsActive (FinPointed.fold l) := fun i hi => by
  cases i with
  | none => rfl
  | some a =>
    exact absurd hi (by
      simp only [FinPointed.fold, FinPointed.ofPartial, Fin.isValue, InducedCategory.homMk_hom,
        Option.bind_some, reduceCtorEq, not_false_eq_true])

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem surj_comp {X Y Z : FinPointed} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : FinPointed.surjective f)
    (hg : FinPointed.surjective g) : FinPointed.surjective (f ≫ g) := fun z => by
  obtain ⟨y, rfl⟩ := hg z
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨x, rfl⟩

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem surj_iso {X Y : FinPointed} (e : X ≅ Y) : FinPointed.surjective e.hom := fun y =>
  ⟨e.inv.hom.toFun y, congrArg (fun φ : Y ⟶ Y => φ.hom.toFun y) e.inv_hom_id⟩

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem nat_eq_of_iso {X Y : FinPointed} (e : X ≅ Y) : (X : ℕ) = Y := by
  have h := Fintype.card_congr (α := Option (Fin X)) (β := Option (Fin Y))
    ⟨e.hom.hom.toFun, e.inv.hom.toFun,
      fun x => congrArg (fun φ : X ⟶ X => φ.hom.toFun x) e.hom_inv_id,
      fun y => congrArg (fun φ : Y ⟶ Y => φ.hom.toFun y) e.inv_hom_id⟩
  simpa using h

/-- The projection of a category of disjoint images to `Fin∗`.
Catalogue: ht-def-topological-chiral-homology. -/
abbrev projD {J' : Type*} [Category J'] (S : J' ⥤ Type*) :
    Amalg.DisjointImages S ⥤ FinPointed :=
  wideSubcategoryInclusion _ ⋙ Amalg.proj J'

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem projD_map_map {J' C' : Type*} [Category J'] [Category C'] (G : J' ⥤ C')
    {S' : J' ⥤ Type*} {S : C' ⥤ Type*}
    (hinj : ∀ {X Z : J'} (e : X ⟶ Z), Function.Injective (S'.map e) →
      Function.Injective (S.map (G.map e)))
    (hdisj : ∀ {X X' Z : J'} (e : X ⟶ Z) (e' : X' ⟶ Z),
      Disjoint (Set.range (S'.map e)) (Set.range (S'.map e')) →
        Disjoint (Set.range (S.map (G.map e))) (Set.range (S.map (G.map e'))))
    {X Y : Amalg.DisjointImages S'} (f : X ⟶ Y) :
    (projD S).map ((Amalg.DisjointImages.map G hinj hdisj).map f) = (projD S').map f := by
  refine congrArg FinPointed.ofPartial (funext fun i => ?_)
  change Option.map _ (Option.map _ (f.hom i)) = Option.map _ (f.hom i)
  rcases f.hom i with _ | ⟨j, q⟩ <;> rfl

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem isActive_compsMap {V W : DisjointDisks k M} (h : V.1 ⊆ W.1) :
    FinPointed.IsActive ((projD (OpenDisk.incl k M)).map (compsMap h)) := fun i hi => by
  cases i with
  | none => rfl
  | some a => exact absurd hi (Option.some_ne_none _)

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem surj_compsMap {V W : DisjointDisks k M} (h : V.1 ⊆ W.1)
    (hs : IsPiZeroSurjective V.1 W.1) :
    FinPointed.surjective ((projD (OpenDisk.incl k M)).map (compsMap h)) := fun y => by
  cases y with
  | none => exact ⟨none, rfl⟩
  | some j =>
    have hp : diskEmb W j 0 ∈ W.1 := ((chart W).symm (j, 0)).2
    obtain ⟨x, hxV, hxc⟩ := hs _ hp
    have hsub : connectedComponentIn W.1 (diskEmb W j 0) ⊆ (disk W j).1 := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (disk W j).2.1
        (isOpen_biUnion fun i (_ : i ≠ j) => (disk W i).2.1) ?_ ?_
        ⟨_, mem_connectedComponentIn hp, Set.mem_range_self 0⟩
      · refine Set.disjoint_left.2 fun z hz hz' => ?_
        obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.1 hz'
        exact hi (eq_of_mem_disk hzi hz)
      · intro z hz
        have hzW := connectedComponentIn_subset _ _ hz
        by_cases hi : (chart W ⟨z, hzW⟩).1 = j
        · exact Or.inl (mem_disk.2 ⟨hzW, hi⟩)
        · exact Or.inr (Set.mem_iUnion₂.2 ⟨_, hi, mem_disk_self W z hzW⟩)
    refine ⟨some (chart V ⟨x, hxV⟩).1, ?_⟩
    change some (idxMap h _) = some j
    exact congrArg some (idxMap_eq h _ j (mem_disk_self V x hxV) (hsub hxc))

variable {J : Type} [Category.{0} J] (c : J ⥤ DisjointDisks k M)

/-- `V ↦ ⟨n_V⟩`: the image in `Fin∗` of `ψ ∘ (V ↦ (V₁, …, Vₙ))`.
Catalogue: ht-def-topological-chiral-homology. -/
def Φ : J ⥤ FinPointed :=
  c ⋙ compsAll k M ⋙ OpenDisk.tensorToManifoldLittleCubes k M ⋙ wideSubcategoryInclusion _ ⋙
    Amalg.proj _

/-- The equivalence `φ^⊗ : Disk(M)'^⊗ ≃ Disk(M)^⊗`.
Catalogue: ht-def-topological-chiral-homology. -/
abbrev chartEquiv (k : ℕ) (M : Type) [TopologicalSpace M] :=
  (OpenChart.tensorToOpenDisk k M).asEquivalence

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem Φ_map {V W : J} (h : V ⟶ W) : (Φ c).map h =
    (projD (OpenDisk.incl k M)).map ((chartEquiv k M).functor.map
      ((chartEquiv k M).inverse.map ((compsAll k M).map (c.map h)))) := by
  have e1 : (Φ c).map h = (projD (OpenChart.toOpenDisk k M ⋙ OpenDisk.incl k M)).map
      ((OpenChart.tensorToOpenDisk k M).inv.map ((compsAll k M).map (c.map h))) := by
    unfold Φ OpenDisk.tensorToManifoldLittleCubes OpenChart.tensorToManifoldLittleCubes
    exact projD_map_map (OpenChart.toIsotopyCharts k M) (fun e _ => e.1.2.injective)
      (fun {X X' Z} e e' h => Set.disjoint_left.2 (by
        rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
        refine Set.disjoint_left.1 h (Set.mem_range_self (⟨X.1 x, x, rfl⟩ : Set.range X.1))
          (Set.mem_range.2 ⟨⟨X'.1 y, y, rfl⟩, Subtype.ext ?_⟩)
        exact ((DFunLike.congr_fun e'.2 y).symm.trans (congrArg Z.1 hy)).trans
          (DFunLike.congr_fun e.2 x))) _
  exact e1.trans (projD_map_map (OpenChart.toOpenDisk k M) (fun _ h => h) (fun _ _ h => h) _).symm

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem isActive_Φ {V W : J} (h : V ⟶ W) : FinPointed.IsActive ((Φ c).map h) := by
  rw [Φ_map, Equivalence.fun_inv_map, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp]
  exact isActive_comp (isActive_iso ((projD _).mapIso ((chartEquiv k M).counitIso.app _)))
    (isActive_comp (isActive_compsMap _)
      (isActive_iso ((projD _).mapIso ((chartEquiv k M).counitIso.app _)).symm))

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem Φ_obj (V : J) : ((Φ c).obj V : ℕ) = ncomp (c.obj V) :=
  nat_eq_of_iso ((projD (OpenDisk.incl k M)).mapIso ((chartEquiv k M).counitIso.app _))

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem fold_comp {V W : J} (h : V ⟶ W) :
    (Φ c).map h ≫ FinPointed.fold ((Φ c).obj W) = FinPointed.fold ((Φ c).obj V) := by
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => ?_))
  cases x with
  | none => rfl
  | some a =>
    change (FinPointed.fold _).hom.toFun ((Φ c).map h |>.hom.toFun (some a)) = some 0
    cases hb : ((Φ c).map h).hom.toFun (some a) with
    | none => exact absurd (isActive_Φ c h _ hb) (Option.some_ne_none _)
    | some b => rfl

/-- `V ↦ (⟨n_V⟩ → ⟨1⟩)`, the fold maps, natural in `V`.
Catalogue: ht-def-topological-chiral-homology. -/
def foldArrows : J ⥤ ComposableArrows FinPointed 1 where
  obj V := ComposableArrows.mk₁ (FinPointed.fold ((Φ c).obj V))
  map h := ComposableArrows.homMk₁ ((Φ c).map h) (𝟙 _)
    (by exact (Category.comp_id _).trans (fold_comp c h).symm)
  map_id V := ComposableArrows.hom_ext₁ ((Φ c).map_id V) rfl
  map_comp f g := ComposableArrows.hom_ext₁ ((Φ c).map_comp f g) (Category.comp_id _).symm

/-- `Ψ : J × [1] → Fin∗`, `(V, 0) ↦ ⟨n_V⟩`, `(V, 1) ↦ ⟨1⟩`.
Catalogue: ht-def-topological-chiral-homology. -/
def Ψ : J × Fin 2 ⥤ FinPointed := Functor.uncurry.obj (foldArrows c)

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem isActive_mk₁_map {X Y : FinPointed} (g : X ⟶ Y) (hg : FinPointed.IsActive g)
    {a b : Fin 2}
    (f : a ⟶ b) : FinPointed.IsActive ((ComposableArrows.mk₁ g).map f) := by
  have hab := leOfHom f
  rcases (by omega : (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 1)) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [Subsingleton.elim f (𝟙 _), CategoryTheory.Functor.map_id]; exact isActive_id _
  · exact hg
  · rw [Subsingleton.elim f (𝟙 _), CategoryTheory.Functor.map_id]; exact isActive_id _

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem isActive_foldArrows_app {V W : J} (h : V ⟶ W) (b : Fin 2) :
    FinPointed.IsActive (((foldArrows c).map h).app b) := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · exact isActive_Φ c h
  · exact isActive_id _

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem isActive_Ψ {x y : J × Fin 2} (f : x ⟶ y) : FinPointed.IsActive ((Ψ c).map f) :=
  isActive_comp (isActive_foldArrows_app c f.1 x.2) (isActive_mk₁_map _ (isActive_fold _) f.2)

/-- `K = N(J)`, `J` taken locally discrete.
Catalogue: ht-def-topological-chiral-homology. -/
abbrev K (J : Type) [Category.{0} J] : SSet.{0} := topCoherentNerve (LocallyDiscreteTop J)

/-- The transport `K × Δ¹ → N(Fin∗)`: the nerve of `Ψ`.
Catalogue: ht-def-topological-chiral-homology. -/
def G : K J ⊗ Δ[1] ⟶ O where
  app n := ↾fun x => ULift.up ((LocallyDiscreteTop.toNerve.app n x.1).prod'
    (stdSimplex.asOrderHom x.2).monotone.functor ⋙ Ψ c)
  naturality := by
    rintro ⟨⟨m⟩⟩ ⟨⟨n⟩⟩ ⟨θ⟩
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    have hx := NatTrans.naturality_apply (LocallyDiscreteTop.toNerve (D := J)) θ.op x.1
    change ULift.up ((LocallyDiscreteTop.toNerve.app _ ((K J).map θ.op x.1)).prod' _ ⋙ Ψ c) = _
    rw [hx]
    rfl

/-- The object of `J` at a vertex of `K`.
Catalogue: ht-def-topological-chiral-homology. -/
def vJ (v : K J _⦋0⦌) : J := (LocallyDiscreteTop.toNerve.app _ v).obj 0

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem vJ_vtx {n : ℕ} (x : K J _⦋n⦌) (i : Fin (n + 1)) :
    vJ (vtx x i) = (LocallyDiscreteTop.toNerve.app _ x).obj i := by
  unfold vJ vtx
  rw [NatTrans.naturality_apply (LocallyDiscreteTop.toNerve (D := J))]
  rfl

open Classical in
/-- `1` at a nonempty disk union, `0` at `∅`.
Catalogue: ht-def-topological-chiral-homology. -/
def nz (v : K J _⦋0⦌) : ℕ := if (c.obj (vJ v)).1.Nonempty then 1 else 0

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem nz_mono (e : K J _⦋1⦌) : nz c (vtx e 0) ≤ nz c (vtx e 1) := by
  have hle : (c.obj (vJ (vtx e 0))).1 ⊆ (c.obj (vJ (vtx e 1))).1 := by
    rw [vJ_vtx, vJ_vtx]
    exact leOfHom (c.map ((LocallyDiscreteTop.toNerve.app _ e).map' 0 1))
  unfold nz
  split_ifs with h0 h1
  all_goals first
    | omega
    | exact absurd (h0.mono hle) h1

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem nz_le_one (v : K J _⦋0⦌) : nz c v ≤ 1 := by
  unfold nz; split_ifs <;> omega

/-- The transport `θ ⇒ θ^⊗` in `C^⊗ = N(∫ F)`: over `Ψ`, labelled `1` (or `0` at
`∅`).
Catalogue: ht-def-topological-chiral-homology. -/
def chiralTransport : K J ⊗ Δ[1] ⟶ C :=
  liftLabel (G c) (fun a => nz c a.1) fun e => nz_mono c e.1

/-- `N(J) → N(Fin∗)`, `V ↦ ⟨n_V⟩`.
Catalogue: ht-def-topological-chiral-homology. -/
def g₀ : K J ⟶ O :=
  LocallyDiscreteTop.toNerve ≫ nerveMap (Φ c) ≫ NerveLift.up (nerve FinPointed)

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem tot_eq_of {X : FinPointed} {l l' : ℕ} (h : ¬ @Eq ℕ X 0 → l = l') :
    (⟨X, fun _ => l⟩ : Tot) = ⟨X, fun _ => l'⟩ := by
  by_cases hX : @Eq ℕ X 0
  · congr 1; funext i; exact (Fin.cast hX i).elim0
  · rw [h hX]

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem nz_eq_one {v : K J _⦋0⦌} (h : ¬ @Eq ℕ ((Φ c).obj (vJ v)) 0) : nz c v = 1 := by
  rw [Φ_obj] at h
  unfold nz; rw [if_pos ((nonempty_iff_ncomp _).2 h)]

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem nz_eq_zero {v : K J _⦋0⦌} (h : @Eq ℕ ((Φ c).obj (vJ v)) 0) : nz c v = 0 := by
  rw [Φ_obj] at h
  have : ¬ (c.obj (vJ v)).1.Nonempty := fun h' => (nonempty_iff_ncomp _).1 h' h
  unfold nz; rw [if_neg this]

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem transport_zero :
    lift (𝟙 (K J)) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ chiralTransport c =
    liftLabel (g₀ c) (fun _ => 1) fun _ => le_rfl := by
  have hp : chiralTransport c ≫ p = G c := liftLabel_p _ _ _
  refine hom_ext_C ?_ fun a => ?_
  · rw [Category.assoc, hp, liftLabel_p]
    ext ⟨⟨n⟩⟩ x
    refine congrArg ULift.up (CategoryTheory.Functor.ext (fun i => rfl) fun i j f => ?_)
    rfl
  · refine ComposableArrows.ext₀ ?_
    refine (tot_eq_of (X := (Φ c).obj (vJ a)) (l := nz c (vtx a 0)) (l' := 1) fun h => ?_ :)
    rw [vtx_zero]
    exact nz_eq_one c h

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem diag_cond :
    (lift (𝟙 (K J)) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ chiralTransport c) ≫ p =
    stdSimplex.isTerminalObj₀.from (K J) ≫ const Y1 := by
  have hp : chiralTransport c ≫ p = G c := liftLabel_p _ _ _
  rw [Category.assoc, hp]
  ext ⟨⟨n⟩⟩ x
  refine congrArg ULift.up (CategoryTheory.Functor.ext (fun i => rfl) fun i j f => ?_)
  rfl

/-- `θ^⊗ : K → C_⟨1⟩`, `V ↦ ⊗ᵢ A(Vᵢ)`.
Catalogue: ht-def-topological-chiral-homology. -/
def chiralDiagram : K J ⟶ F1 :=
  pullback.lift (lift (𝟙 (K J)) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ chiralTransport c)
    (stdSimplex.isTerminalObj₀.from (K J)) (diag_cond c)

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem fval_chiralDiagram (v : K J _⦋0⦌) : fval ((chiralDiagram c).app _ v) = nz c v := by
  unfold fval
  rw [← comp_app_apply, chiralDiagram, pullback.lift_fst]
  change tval ⟨FinPointed.of 1, fun _ => nz c (vtx v 0)⟩ = nz c v
  rw [tval_const_one rfl, vtx_zero]

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem active_to_one {X Y : FinPointed} (g : X ⟶ Y) (hg : FinPointed.IsActive g)
    (hY : @Eq ℕ Y 1) (i : Fin X) (j : Fin Y) : g.hom.toFun (some i) = some j := by
  cases hb : g.hom.toFun (some i) with
  | none => exact absurd (hg _ hb) (Option.some_ne_none _)
  | some b =>
    have h1 := b.isLt
    have h2 := j.isLt
    exact congrArg some (Fin.ext (by simp only [hY] at h1 h2; omega))

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem isCocartesian_transport (a : K J _⦋0⦌) :
    IsActiveOver p (yonedaEquiv (lift (const a) (𝟙 Δ[1]) ≫ chiralTransport c)) ∧
      IsCocartesianEdge p (yonedaEquiv (lift (const a) (𝟙 Δ[1]) ≫ chiralTransport c)) := by
  have hv : ∀ i : Fin 2,
      (vtx ((lift (const a) (𝟙 Δ[1])).app _ (yonedaEquiv (𝟙 Δ[1]))) i).1 = a :=
    fun i => by rw [← vtx_app]; exact const_app_zero (X := Δ[1]) a _
  rw [yonedaEquiv_comp]
  refine ⟨isActive_Ψ c _, isCocartesianEdge_of_eq _ ?_⟩
  change push _ (fun _ => nz c (vtx ((lift (const a) (𝟙 Δ[1])).app _
      (yonedaEquiv (𝟙 Δ[1]))) 0).1) = fun _ => nz c (vtx ((lift (const a) (𝟙 Δ[1])).app _
      (yonedaEquiv (𝟙 Δ[1]))) 1).1
  rw [hv 0, hv 1]
  funext j
  by_cases hX : @Eq ℕ ((Φ c).obj (vJ a)) 0
  · rw [nz_eq_zero c hX]
    exact le_antisymm ((push_le_iff _ _ _ _).2 fun _ _ => le_rfl) (Nat.zero_le _)
  · rw [nz_eq_one c hX]
    refine le_antisymm ((push_le_iff _ _ _ _).2 fun _ _ => le_rfl) ?_
    have hi : ∃ i : Fin ((Φ c).obj (vJ a)), True := ⟨⟨0, Nat.pos_of_ne_zero hX⟩, trivial⟩
    obtain ⟨i, -⟩ := hi
    refine le_push _ (fun _ => 1) (i := Fin.cast ((congrArg (fun v => (Φ c).obj (vJ v))
      (hv 0).symm).trans (congrArg (Φ c).obj (vJ_vtx ((lift (const a) (𝟙 Δ[1])).app _
        (yonedaEquiv (𝟙 Δ[1]))).1 0))) i) (j := j) ?_
    exact active_to_one _ (isActive_Ψ c _) rfl _ _

open EnrichedCategory in
/-- The vertex of the simplicial nerve of a simplicial category at an object `X` (the simplicial
functor from `C[Δ⁰]` constant at `X`).
Catalogue: ht-def-topological-chiral-homology. -/
def nerveVertex {D : Type*} [Category D] [SimplicialCategory D] (X : D) :
    SimplicialNerve D _⦋0⦌ where
  obj _ := X
  map _ _ := toUnit _ ≫ eId SSet X
  map_id _ := by rw [← Category.assoc, toUnit_unique (eId SSet _ ≫ toUnit _) (𝟙 _),
    Category.id_comp]
  map_comp _ _ _ := by
    have h₁ : eId SSet X ▷ (X ⟶[SSet] X) ≫ eComp SSet X X X = (λ_ _).hom := by
      have h := e_id_comp SSet X X
      rw [Iso.inv_comp_eq, Category.comp_id] at h
      exact h
    have h₂ :
        (eId SSet X ⊗ₘ eId SSet X) ≫ eComp SSet X X X = (λ_ _).hom ≫ eId SSet X := by
      rw [tensorHom_def', Category.assoc, h₁, leftUnitor_naturality]
    rw [← tensorHom_comp_tensorHom, Category.assoc, h₂, ← Category.assoc, ← Category.assoc]
    congr 1

/-- `∫ = colim_V ⊗ᵢ A(Vᵢ)` for the commutative algebra `1` of `(ℕ, max, 0)`: the colimit
is `1`,
attained at a nonempty `V₀`.
Catalogue: ht-def-topological-chiral-homology. -/
def tensorColimit (J₀ : J) (hJ₀ : (c.obj J₀).1.Nonempty) (θ : K J ⟶ C)
    (hθ : θ = liftLabel (g₀ c) (fun _ => 1) fun _ => le_rfl) : SSet.TensorColimit p θ where
  diagram := chiralDiagram c
  transport := chiralTransport c
  transport_zero := hθ ▸ transport_zero c
  transport_one := (pullback.lift_fst _ _ _).symm
  active_cocartesian a := isCocartesian_transport c a
  cocone := mkCocone (chiralDiagram c) TF (gen 1) fun v => by
    change fval _ ≤ fval _
    rw [fval_chiralDiagram, fval_gen]; exact nz_le_one c v
  isColimit := isColimitCocone_of_thin (chiralDiagram c) TF _ fun w => by
    have h := rel_coconeApex TF w (nerveVertex (J₀ : LocallyDiscreteTop J))
    change fval _ ≤ fval _ at h ⊢
    rw [coconeApex_mkCocone, fval_gen]
    rw [fval_chiralDiagram] at h
    refine le_trans (le_of_eq ?_) h
    exact (if_pos (show (c.obj (vJ (nerveVertex (J₀ : LocallyDiscreteTop J)))).1.Nonempty
      from hJ₀)).symm

/-- `ℝ¹ ∈ Disj(ℝ¹)`, one disk.
Catalogue: ht-def-topological-chiral-homology. -/
def univDisks : DisjointDisks 1 (𝔼 1) :=
  ⟨Set.univ, isOpen_univ, 1,
    ⟨(Homeomorph.Set.univ _).trans (Homeomorph.uniqueProd (Fin 1) (𝔼 1)).symm⟩⟩

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem univDisks_nonempty : (univDisks).1.Nonempty := ⟨0, trivial⟩

/-- `{V ∈ Disj(ℝ¹) | V ⊆ ℝ¹} → Disj(ℝ¹)`.
Catalogue: ht-def-topological-chiral-homology. -/
def subIncl : {V : DisjointDisks 1 (𝔼 1) // V.1 ⊆ Set.univ} ⥤ DisjointDisks 1 (𝔼 1) :=
  Monotone.functor (f := Subtype.val) fun _ _ h => h

/-- `Disj(ℝ¹)^nu → Disj(ℝ¹)`.
Catalogue: ht-def-topological-chiral-homology. -/
def nuIncl : DisjointDisks.Nu 1 (𝔼 1) ⥤ DisjointDisks 1 (𝔼 1) :=
  wideSubcategoryInclusion _ ⋙ ObjectProperty.ι _

/-- The commutative algebra `1` of `(ℕ, max, 0)` on `E_{ℝ¹}`: constant tuples `(1, …, 1)`.
Catalogue: ht-def-topological-chiral-homology. -/
def algOne : ManifoldLittleCubes.nerve 1 (𝔼 1) ⟶ C :=
  liftLabel (ManifoldLittleCubes.finProj 1 (𝔼 1)) (fun _ => 1) fun _ => le_rfl

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem theta_eq (c : J ⥤ DisjointDisks 1 (𝔼 1)) :
    discreteNerveMap (c ⋙ compsAll 1 (𝔼 1)) ≫
      OpenDisk.tensorToManifoldLittleCubesNerve 1 (𝔼 1) ≫
      algOne = liftLabel (g₀ c) (fun _ => 1) fun _ => le_rfl := by
  rw [← Category.assoc, algOne, comp_liftLabel]
  refine liftLabel_congr ?_ _ _
  ext ⟨⟨n⟩⟩ x
  rfl

/-- `∫_{ℝ¹} A = 1` in `(ℕ, max, 0)` for `A` the commutative algebra `1` on `E_{ℝ¹}`
(given as any `A = algOne`): components of each `V ∈ Disj(ℝ¹)` listed by its chart.
Catalogue: ht-def-topological-chiral-homology. -/
def chiralHomologyLineOf (A : ManifoldLittleCubes.nerve 1 (𝔼 1) ⟶ C) (hA : A = algOne) :
    TopologicalChiralHomology p A (Set.univ : Set (𝔼 1)) where
  components := subIncl ⋙ compsAll 1 (𝔼 1)
  iUnion_components V := iUnion_disk V.1
  pairwise_disjoint V := pairwise_disjoint_disk V.1
  toTensorColimit := tensorColimit subIncl ⟨univDisks, Set.subset_univ _⟩ univDisks_nonempty _
    (by rw [hA]; exact theta_eq subIncl)

/-- `∫_{ℝ¹} 1 = 1` in `(ℕ, max, 0)`: topological chiral homology of the commutative
algebra `1` on `E_{ℝ¹}` over `U = ℝ¹`.
Catalogue: ht-def-topological-chiral-homology. -/
def chiralHomologyLine : TopologicalChiralHomology p algOne (Set.univ : Set (𝔼 1)) :=
  chiralHomologyLineOf algOne rfl

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem surj_Φ_nu {V W : DisjointDisks.Nu 1 (𝔼 1)} (h : V ⟶ W) :
    FinPointed.surjective ((Φ nuIncl).map h) := by
  rw [Φ_map, Equivalence.fun_inv_map, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp]
  exact surj_comp (surj_iso ((projD _).mapIso ((chartEquiv 1 (𝔼 1)).counitIso.app _)))
    (surj_comp (surj_compsMap _ h.2)
      (surj_iso ((projD _).mapIso ((chartEquiv 1 (𝔼 1)).counitIso.app _)).symm))

/--
Catalogue: ht-def-topological-chiral-homology. -/
theorem range_le_nonunital : Subcomplex.range (discreteNerveMap (nuIncl ⋙ compsAll 1 (𝔼 1)) ≫
    OpenDisk.tensorToManifoldLittleCubesNerve 1 (𝔼 1)) ≤
      nonunitalSuboperad (ManifoldLittleCubes.finProj 1 (𝔼 1)) := by
  rintro ⟨⟨n⟩⟩ _ ⟨x, rfl⟩
  refine mem_largestWith fun g => ?_
  rw [← NatTrans.naturality_apply]
  exact surj_Φ_nu ((LocallyDiscreteTop.toNerve.app _
    ((K (DisjointDisks.Nu 1 (𝔼 1))).map g.op x)).map' 0 1)

/-- The algebra `1` restricted to `(E_{ℝ¹}^⊗)_nu`.
Catalogue: ht-def-topological-chiral-homology. -/
def algOneNu : (nonunitalSuboperad (ManifoldLittleCubes.finProj 1 (𝔼 1)) : SSet.{0}) ⟶ C :=
  liftLabel ((nonunitalSuboperad _).ι ≫ ManifoldLittleCubes.finProj 1 (𝔼 1)) (fun _ => 1)
    fun _ => le_rfl

/-- The nonunital algebra `1` of `(ℕ, max, 0)` on `(E_M^⊗)_nu`: constant tuples `(1, …, 1)`.
Catalogue: ht-con-factorization-homology. -/
def algOneNuOf (k : ℕ) (M : Type) [TopologicalSpace M] :
    (nonunitalSuboperad (ManifoldLittleCubes.finProj k M) : SSet.{0}) ⟶ C :=
  liftLabel ((nonunitalSuboperad _).ι ≫ ManifoldLittleCubes.finProj k M) (fun _ => 1)
    fun _ => le_rfl

/-- `∫_{ℝ¹} 1 = 1` as factorization homology of the nonunital algebra `1` of `(ℕ, max, 0)`:
`colim_{Disj(ℝ¹)^nu} ⊗ᵢ 1`.
Catalogue: ht-con-factorization-homology. -/
def factorizationHomologyLine : FactorizationHomology 1 (𝔼 1) p algOneNu where
  components := nuIncl ⋙ compsAll 1 (𝔼 1)
  iUnion_components V := iUnion_disk V.obj.obj
  pairwise_disjoint V := pairwise_disjoint_disk V.obj.obj
  lift := Subcomplex.lift _ range_le_nonunital
  lift_ι := Subcomplex.lift_ι _ _
  toTensorColimit :=
    tensorColimit nuIncl ⟨⟨univDisks, univDisks_nonempty⟩⟩ univDisks_nonempty _
    (by
      rw [algOneNu, comp_liftLabel]
      refine liftLabel_congr ?_ _ _
      rw [← Category.assoc, Subcomplex.lift_ι]
      ext ⟨⟨n⟩⟩ x
      rfl)

/-- The apex of the colimit cocone `tensorColimit` has value `1`.
Catalogue: ht-def-topological-chiral-homology. -/
theorem fval_apex_tensorColimit {J : Type} [Category.{0} J] (c : J ⥤ DisjointDisks 1 (𝔼 1))
    (J₀ : J) (hJ₀ : (c.obj J₀).1.Nonempty) (θ : K J ⟶ C)
    (hθ : θ = liftLabel (g₀ c) (fun _ => 1) fun _ => le_rfl) :
    fval (coconeApex (tensorColimit c J₀ hJ₀ θ hθ).cocone) = 1 :=
  (congrArg fval (coconeApex_mkCocone _ _ _ _)).trans (fval_gen 1)

/-- The commutative algebra `1` of `(ℕ, ≤, max, 0)` on `Comm^⊗ = N(Fin∗)`: constant tuples.
Catalogue: ht-not-abuse-of-notation-topological-chiral-homology-along-a-map-of. -/
def commOne : O ⟶ C := liftLabel (𝟙 O) (fun _ => 1) fun _ => le_rfl

/-- `1` on `E_{ℝ¹}` is the restriction of `1` on `Comm` along
`E_{ℝ¹}^⊗ → Comm^⊗`.
Catalogue: ht-not-abuse-of-notation-topological-chiral-homology-along-a-map-of. -/
theorem finProj_comp_commOne : ManifoldLittleCubes.finProj 1 (𝔼 1) ≫ commOne = algOne := by
  rw [commOne, comp_liftLabel]
  exact liftLabel_congr (Category.comp_id _) _ _

/-- The vertex of `Alg^nu_{E_{ℝ¹}}(C)` named by the nonunital commutative algebra `1`:
constant tuples `(1, …, 1)` over `(E_{ℝ¹}^⊗)_nu`.
Catalogue: ht-not-notation-for-the-category-of-nonunital-e-m-algebra-objects. -/
def algOneNuVertex : (relativeFunctorSpace
    ((nonunitalSuboperad (ManifoldLittleCubes.finProj 1 (𝔼 1) ≫ 𝟙 _)).ι ≫
      ManifoldLittleCubes.finProj 1 (𝔼 1)) p) _⦋0⦌ :=
  vertexOfHom (liftLabel
    ((nonunitalSuboperad (ManifoldLittleCubes.finProj 1 (𝔼 1) ≫ 𝟙 _)).ι ≫
      ManifoldLittleCubes.finProj 1 (𝔼 1)) (fun _ => 1) fun _ => le_rfl) (liftLabel_p _ _ _)

/-- An initial vertex has a vertex in every path space out of it.
Catalogue: ht-def-topological-chiral-homology. -/
theorem nonempty_homSpace_of_isHomInitial {Q : SSet.{0}} {v : Q _⦋0⦌} (hv : IsHomInitial Q v)
    (w : Q _⦋0⦌) : Nonempty ((homSpace Q v w) _⦋0⦌) := by
  have sq : CommSq (Subcomplex.isInitialBot.to (homSpace Q v w))
      (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι (toUnit _) (toUnit _) := ⟨Subsingleton.elim _ _⟩
  have := hv w (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι
    (MorphismProperty.monomorphisms.infer_property _)
  exact ⟨SSet.yonedaEquiv sq.lift⟩

/-- A vertex of `homSpace X a b` gives an edge `a → b` of `X`.
Catalogue: ht-def-topological-chiral-homology. -/
theorem exists_edge_of_homSpace {X : SSet.{0}} {a b : X _⦋0⦌} (h : (homSpace X a b) _⦋0⦌) :
    ∃ e : X _⦋1⦌, X.δ 1 e = a ∧ X.δ 0 e = b := by
  unfold homSpace at h
  let x := SSet.yonedaEquiv.symm h
  have hm : const (SSet.yonedaEquiv (x ≫ pullback.fst _ _)) = x ≫ pullback.fst _ _ := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hE (v : (Δ[1] : SSet.{0}) _⦋0⦌) :
      const v ≫ lift (𝟙 Δ[1]) (const (SSet.yonedaEquiv (x ≫ pullback.fst _ _))) =
        x ≫ pullback.fst _ _ ≫ lift (const v) (𝟙 _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, Category.comp_id, comp_const]
    · simp only [Category.assoc, lift_snd, Category.comp_id, comp_const]
      exact hm
  have hw := x ≫= pullback.condition
  have h0 := hw =≫ fst _ _
  have h1 := hw =≫ snd _ _
  simp only [Category.assoc, lift_fst, lift_snd, comp_const] at h0 h1
  refine ⟨SSet.yonedaEquiv
    (lift (𝟙 Δ[1]) (const (SSet.yonedaEquiv (x ≫ pullback.fst _ _))) ≫
      (ihom.ev Δ[1]).app X), ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, reassoc_of% (hE _), h0,
      SSet.yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, reassoc_of% (hE _), h1,
      SSet.yonedaEquiv_const]

/-- In a thin simplicial set, the apex of a colimit cocone is below the apex of every
cocone.
Catalogue: ht-def-topological-chiral-homology. -/
theorem rel_coconeApex_of_isColimitCocone {K X : SSet.{0}} {q : K ⟶ X} (T : Thin X)
    {c : (coconeSpace q) _⦋0⦌} (hc : IsColimitCocone c) (w : (coconeSpace q) _⦋0⦌) :
    T.R (coconeApex c) (coconeApex w) := by
  obtain ⟨h⟩ := nonempty_homSpace_of_isHomInitial hc w
  obtain ⟨e, he1, he0⟩ := exists_edge_of_homSpace h
  have hr := T.rel_app (pullback.snd _ _) e
  rw [← δ_one_eq_vtx, ← δ_zero_eq_vtx, he1, he0] at hr
  exact hr

/-- An edge of `∫ F` between objects equal to `c` and `d`, lying over the identity of
`Fin∗`, gives `c.a ≤ d.a` (pushed along the identity).
Catalogue: ht-def-topological-chiral-homology. -/
theorem push_le_of_eqToHom {a b c d : Tot} (g : a ⟶ b) (ha : a = c) (hb : b = d)
    (hX : c.X = d.X)
    (hg : g.1 = eqToHom (congrArg Tot.X ha) ≫ eqToHom hX ≫ eqToHom (congrArg Tot.X hb).symm) :
    push (eqToHom hX) c.a ≤ d.a := by
  subst ha hb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg
  rw [← hg]
  exact g.2

/-- In the model `N(∫F) → N(Fin∗)`, a `p`-coCartesian edge carries the pushed label: its
target tuple is `f_! a` (the converse of `isCocartesianEdge_of_eq`).
Catalogue: ht-def-topological-chiral-homology. -/
theorem push_eq_of_isCocartesianEdge (L : C _⦋1⦌) (hL : IsCocartesianEdge p L) :
    push (L.map' 0 1).1 (L.obj 0).a = (L.obj 1).a := by
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective L
  let y' : Tot := ⟨y.X, push f.1 x.a⟩
  let f' : x ⟶ y' := ⟨f.1, le_rfl⟩
  let E : C _⦋1⦌ := ComposableArrows.mk₁ f
  let E' : C _⦋1⦌ := ComposableArrows.mk₁ f'
  have hw : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm E =
      stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm E' := by
    apply SSet.yonedaEquiv.injective
    exact ComposableArrows.ext₀ rfl
  let σ := horn₂₀.isPushout.desc (SSet.yonedaEquiv.symm E) (SSet.yonedaEquiv.symm E') hw
  let T : O _⦋2⦌ := ULift.up (ComposableArrows.mk₂ f.1 (𝟙 y.X))
  have h01 : horn₂₀.ι₀₁ ≫ σ = SSet.yonedaEquiv.symm E :=
    horn₂₀.isPushout.inl_desc _ _ _
  have h02 : horn₂₀.ι₀₂ ≫ σ = SSet.yonedaEquiv.symm E' :=
    horn₂₀.isPushout.inr_desc _ _ _
  have i01 : horn₂₀.ι₀₁ ≫ Λ[2, 0].ι = stdSimplex.δ (2 : Fin 3) :=
    horn.ι_ι 0 2 (by decide)
  have i02 : horn₂₀.ι₀₂ ≫ Λ[2, 0].ι = stdSimplex.δ (1 : Fin 3) :=
    horn.ι_ι 0 1 (by decide)
  have sq : CommSq σ Λ[2, 0].ι p (SSet.yonedaEquiv.symm T) := ⟨by
    apply horn₂₀.isPushout.hom_ext
    · rw [reassoc_of% h01, reassoc_of% i01]
      apply SSet.yonedaEquiv.injective
      apply ULift.ext
      refine ComposableArrows.ext₁ rfl rfl ?_
      rfl
    · rw [reassoc_of% h02, reassoc_of% i02]
      apply SSet.yonedaEquiv.injective
      apply ULift.ext
      refine ComposableArrows.ext₁ rfl rfl ?_
      rfl⟩
  have hσ : σ.app _ (horn.edge 2 0 0 1 (Fin.zero_le _) (by decide)) = E := by
    have := congrArg (fun φ => φ.app _ (SSet.yonedaEquiv (𝟙 Δ[1]))) h01
    simp only [NatTrans.comp_app_apply] at this
    refine Eq.trans ?_ (this.trans ?_)
    · congr 1
      exact Subtype.ext (DFunLike.ext _ _ fun i => by fin_cases i <;> rfl)
    · rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  obtain ⟨⟨l, hl, hl'⟩⟩ := hL 0 σ (SSet.yonedaEquiv.symm T) hσ sq
  let W : ComposableArrows Tot 2 := SSet.yonedaEquiv l
  have e1 : C.δ 2 W = E := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← i01, Category.assoc, hl, h01,
      Equiv.apply_symm_apply]
  have e2 : C.δ 1 W = E' := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← i02, Category.assoc, hl, h02,
      Equiv.apply_symm_apply]
  have hv1 : W.obj 1 = y := congrArg (fun L : C _⦋1⦌ => L.obj 1) e1
  have hv2 : W.obj 2 = y' := congrArg (fun L : C _⦋1⦌ => L.obj 1) e2
  have hW : W ⋙ π = T.down := by
    have := congrArg (fun φ : Δ[2] ⟶ O => (SSet.yonedaEquiv φ).down) hl'
    simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at this
    exact this
  have hm : T.down.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) = 𝟙 _ := rfl
  have hb := Functor.congr_hom hW (homOfLE (by decide : (1 : Fin 3) ≤ 2))
  rw [hm] at hb
  have k2 := push_le_of_eqToHom (W.map' 1 2) hv1 hv2 rfl (hb.trans rfl)
  rw [eqToHom_refl, push_id] at k2
  exact le_antisymm f.2 k2

/-- The entries of a tuple equal to a constant tuple.
Catalogue: ht-def-topological-chiral-homology. -/
theorem tot_a_of_eq {t : Tot} {X : FinPointed} {c : ℕ} (h : t = ⟨X, fun _ => c⟩)
    (i : Fin t.X) : t.a i = c := by
  subst h; rfl

/-- The transport component of a `TensorColimit` at `a`, an edge of `N(∫F)`.
Catalogue: ht-def-topological-chiral-homology. -/
abbrev transportEdge {K : SSet.{0}} {θ : K ⟶ C} (T : SSet.TensorColimit p θ) (a : K _⦋0⦌) :
    C _⦋1⦌ :=
  SSet.yonedaEquiv (lift (const a) (𝟙 Δ[1]) ≫ T.transport)

/-- The source of the transport component at `a` is `θ(a)`.
Catalogue: ht-def-topological-chiral-homology. -/
theorem transportEdge_obj_zero {K : SSet.{0}} {θ : K ⟶ C} (T : SSet.TensorColimit p θ)
    (a : K _⦋0⦌) : (transportEdge T a).obj 0 = (θ.app _ a).obj 0 := by
  have h := congrArg (fun φ : K ⟶ C => (φ.app _ a).obj 0) T.transport_zero
  refine Eq.trans ?_ h
  have hp : (lift (const a) (𝟙 Δ[1])).app _ (stdSimplex.obj₀Equiv.symm 0) =
      (lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm 0))).app _ a :=
    Prod.ext (const_app_zero (X := Δ[1]) a _) (const_app_zero (X := K) _ a).symm
  change (vtx (transportEdge T a) 0).obj 0 = _
  rw [vtx_yonedaEquiv, comp_app_apply, hp]
  rfl

/-- The target of the transport component at `a` is `θ^⊗(a)`.
Catalogue: ht-def-topological-chiral-homology. -/
theorem transportEdge_obj_one {K : SSet.{0}} {θ : K ⟶ C} (T : SSet.TensorColimit p θ)
    (a : K _⦋0⦌) : (transportEdge T a).obj 1 =
      ((pullback.fst p (const (X := Δ[0]) Y1)).app _ (T.diagram.app _ a)).obj 0 := by
  have h := congrArg (fun φ : K ⟶ C => (φ.app _ a).obj 0) T.transport_one
  refine Eq.trans ?_ h
  have hp : (lift (const a) (𝟙 Δ[1])).app _ (stdSimplex.obj₀Equiv.symm 1) =
      (lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm 1))).app _ a :=
    Prod.ext (const_app_zero (X := Δ[1]) a _) (const_app_zero (X := K) _ a).symm
  change (vtx (transportEdge T a) 1).obj 0 = _
  rw [vtx_yonedaEquiv, comp_app_apply, hp]
  rfl

/-- For `θ` the constant tuples `(1, …, 1)` over `g`, `θ^⊗(a) ≤ 1` (the transport is
coCartesian, so `θ^⊗(a)` is the pushed label), with `1 ≤ θ^⊗(a)` when `g(a) ≠ ⟨0⟩`.
Catalogue: ht-def-topological-chiral-homology. -/
theorem fval_diagram_tensorColimit {K : SSet.{0}} (g : K ⟶ O)
    (T : SSet.TensorColimit p (liftLabel g (fun _ => 1) fun _ => le_rfl)) (a : K _⦋0⦌) :
    fval (T.diagram.app _ a) ≤ 1 ∧
      (Nonempty (Fin ((g.app _ a).down.obj 0)) → 1 ≤ fval (T.diagram.app _ a)) := by
  let L := transportEdge T a
  have h0 : L.obj 0 = ⟨(g.app _ a).down.obj 0, fun _ => 1⟩ := transportEdge_obj_zero T a
  have h1 : L.obj 1 = ⟨FinPointed.of 1, fun _ => fval (T.diagram.app _ a)⟩ :=
    (transportEdge_obj_one T a).trans (fib_obj _)
  have hX1 : @Eq ℕ (L.obj 1).X 1 := congrArg (fun t : Tot => (t.X : ℕ)) h1
  have j₀ : Fin (L.obj 1).X := Fin.cast hX1.symm 0
  have hpush := push_eq_of_isCocartesianEdge L (T.active_cocartesian a).2
  have hact : FinPointed.IsActive (L.map' 0 1).1 := (T.active_cocartesian a).1
  refine ⟨?_, fun ⟨i⟩ => ?_⟩
  · rw [← tot_a_of_eq h1 j₀, ← hpush]
    exact (push_le_iff _ _ _ _).2 fun i _ => (tot_a_of_eq h0 i).le
  · have i' : Fin (L.obj 0).X := Fin.cast (congrArg (fun t : Tot => (t.X : ℕ)) h0).symm i
    rw [← tot_a_of_eq h1 j₀, ← hpush]
    exact (tot_a_of_eq h0 i').symm.le.trans (le_push _ _ (active_to_one _ hact hX1 i' j₀))

/-- In the model, the apex of every `TensorColimit` of the constant tuples `(1, …, 1)` over
`g : K → N(Fin∗)` has value `1`, when some vertex of `K` lies over a nonzero `⟨n⟩`: it is
below every cocone (`isColimit`), the cocone with apex `1` among them, and above
`θ^⊗(a₀) = 1`.
Catalogue: ht-def-topological-chiral-homology. -/
theorem fval_apex_of_tensorColimit {K : SSet.{0}} (g : K ⟶ O) {θ : K ⟶ C}
    (hθ : θ = liftLabel g (fun _ => 1) fun _ => le_rfl) (T : SSet.TensorColimit p θ)
    (a₀ : K _⦋0⦌) (h₀ : Nonempty (Fin ((g.app _ a₀).down.obj 0))) :
    fval (coconeApex T.cocone) = 1 := by
  subst hθ
  refine le_antisymm ?_ ?_
  · have h := rel_coconeApex_of_isColimitCocone TF T.isColimit
      (mkCocone T.diagram TF (gen 1) fun a => by
        change fval _ ≤ fval _
        rw [fval_gen]
        exact (fval_diagram_tensorColimit g T a).1)
    change fval _ ≤ fval _ at h
    rwa [coconeApex_mkCocone, fval_gen] at h
  · exact ((fval_diagram_tensorColimit g T a₀).2 h₀).trans (rel_coconeApex TF T.cocone a₀)

/-- For `θ` the constant tuples `(1, …, 1)` over `g`, `θ^⊗(a) = 0` at a vertex `a`
over `⟨0⟩`: the transport is coCartesian, so `θ^⊗(a)` is the push of the empty tuple.
Catalogue: ht-def-topological-chiral-homology. -/
theorem fval_diagram_eq_zero_tensorColimit {K : SSet.{0}} (g : K ⟶ O)
    (T : SSet.TensorColimit p (liftLabel g (fun _ => 1) fun _ => le_rfl)) (a : K _⦋0⦌)
    (h : IsEmpty (Fin ((g.app _ a).down.obj 0))) : fval (T.diagram.app _ a) = 0 := by
  let L := transportEdge T a
  have h0 : L.obj 0 = ⟨(g.app _ a).down.obj 0, fun _ => 1⟩ := transportEdge_obj_zero T a
  have h1 : L.obj 1 = ⟨FinPointed.of 1, fun _ => fval (T.diagram.app _ a)⟩ :=
    (transportEdge_obj_one T a).trans (fib_obj _)
  have hX1 : @Eq ℕ (L.obj 1).X 1 := congrArg (fun t : Tot => (t.X : ℕ)) h1
  have hpush := push_eq_of_isCocartesianEdge L (T.active_cocartesian a).2
  rw [← tot_a_of_eq h1 (Fin.cast hX1.symm 0), ← hpush]
  exact Nat.le_zero.1 ((push_le_iff _ _ _ _).2 fun i _ =>
    (h.false (Fin.cast (congrArg (fun t : Tot => (t.X : ℕ)) h0) i)).elim)

/-- In the model, the apex of every `TensorColimit` of the constant tuples `(1, …, 1)` over
`g : K → N(Fin∗)` has value `0`, the unit, when every vertex of `K` lies over `⟨0⟩`: it is
below every cocone (`isColimit`), the cocone with apex `0` among them.
Catalogue: ht-def-topological-chiral-homology. -/
theorem fval_apex_eq_zero_of_tensorColimit {K : SSet.{0}} (g : K ⟶ O) {θ : K ⟶ C}
    (hθ : θ = liftLabel g (fun _ => 1) fun _ => le_rfl) (T : SSet.TensorColimit p θ)
    (h : ∀ a : K _⦋0⦌, IsEmpty (Fin ((g.app _ a).down.obj 0))) :
    fval (coconeApex T.cocone) = 0 := by
  subst hθ
  have h' := rel_coconeApex_of_isColimitCocone TF T.isColimit
    (mkCocone T.diagram TF (gen 0) fun a => by
      change fval _ ≤ fval _
      rw [fval_gen, fval_diagram_eq_zero_tensorColimit g T a (h a)])
  change fval _ ≤ fval _ at h'
  rwa [coconeApex_mkCocone, fval_gen, Nat.le_zero] at h'

/-- The vertex of `N(J)` at an object `J₀`.
Catalogue: ht-def-topological-chiral-homology. -/
def baseVertex {J : Type} [Category.{0} J] (J₀ : J) : K J _⦋0⦌ :=
  nerveVertex (J₀ : LocallyDiscreteTop J)

/-- `⟨n⟩ ∈ Fin∗` under `ψ : Disk(M)^⊗ → E_M^⊗ → Fin∗` of a list
`(V₁, …, Vₙ)` has `n` elements.
Catalogue: ht-def-topological-chiral-homology. -/
theorem card_tensorToManifoldLittleCubes (X : OpenDisk.Tensor k M) :
    (((OpenDisk.tensorToManifoldLittleCubes k M ⋙ wideSubcategoryInclusion _ ⋙
      Amalg.proj _).obj X : FinPointed) : ℕ) = X.obj.len := by
  have e := (projD (OpenDisk.incl k M)).mapIso ((chartEquiv k M).counitIso.app X)
  exact nat_eq_of_iso e

/-- The functor named by a vertex of `Fun_S(A, C)` lies over `f : A → S`.
Catalogue: ht-not-notation-for-the-category-of-nonunital-e-m-algebra-objects. -/
theorem toHom_comp_of_vertex {A S C' : SSet.{0}} {f : A ⟶ S} {q : C' ⟶ S}
    (v : (relativeFunctorSpace f q) _⦋0⦌) : relativeFunctorSpace.toHom v ≫ q = f := by
  have hc := congrArg (fun φ => SSet.yonedaEquiv.symm v ≫ φ) (pullback.condition
    (f := (ihom A).map q) (g := const (X := Δ[0]) (SSet.yonedaEquiv (curry (fst A Δ[0] ≫ f)))))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
  rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc, ← uncurry_natural_right,
    SSet.yonedaEquiv_symm_comp, hc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
    uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- Every simplex of `E_∅^⊗` lies over `⟨0⟩`, there being no chart `ℝᵏ ↪ ∅`.
Catalogue: ht-not-notation-for-the-category-of-nonunital-e-m-algebra-objects. -/
theorem finProj_empty_obj {n : ℕ} (x : (ManifoldLittleCubes.nerve k Empty) _⦋n⦌)
    (i : Fin (n + 1)) :
    @Eq ℕ (((ManifoldLittleCubes.finProj k Empty).app _ x).down.obj i) 0 := by
  have h : ∀ X : ManifoldLittleCubes k Empty, X.obj.len = 0 := fun X => by
    by_contra h
    exact (X.obj.obj ⟨0, Nat.pos_of_ne_zero h⟩).1 0 |>.elim
  exact h _

end Chiral

open HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.FreeAlgebra.Model
  HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.FreeAlgebra.ThinSSet
  HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.FreeAlgebra.Aux Chiral

/-- The nonunital commutative algebra `1` of `(ℕ, ≤, max, 0)` is a nonunital
`E_{ℝ¹}`-algebra: its vertex lies in `Alg^nu_{E_{ℝ¹}}(C)`, constant tuples over an inert
map being coCartesian.
Catalogue: ht-not-notation-for-the-category-of-nonunital-e-m-algebra-objects. -/
theorem algOneNuVertex_mem :
    algOneNuVertex ∈ (nonunitalManifoldAlgebras 1 (𝔼 1) p).obj (op ⦋0⦌) :=
  mem_largestWith_zero fun e he => by
    rw [algOneNuVertex, toHom_vertexOfHom]
    exact isInertOver_liftLabel _ 1 e (by simpa only [Category.assoc] using he)

/-- The degenerate case `M = ∅` in the model `(ℕ, ≤, max, 0)`, for every `k`: every
vertex of `Fun_{N(Fin∗)}((E_∅^⊗)_nu, C^⊗)` is a nonunital `E_∅`-algebra.
`(E_∅^⊗)_nu` lies over `⟨0⟩` (no chart `ℝᵏ ↪ ∅`), so each inert edge goes to an
inert edge between empty tuples.
Catalogue: ht-not-notation-for-the-category-of-nonunital-e-m-algebra-objects. -/
theorem mem_nonunitalManifoldAlgebras_empty (k : ℕ)
    (v : (relativeFunctorSpace
      ((nonunitalSuboperad (ManifoldLittleCubes.finProj k Empty ≫ 𝟙 _)).ι ≫
        ManifoldLittleCubes.finProj k Empty) p) _⦋0⦌) :
    v ∈ (nonunitalManifoldAlgebras k Empty p).obj (op ⦋0⦌) := by
  have hv := toHom_comp_of_vertex v
  refine mem_nonunitalManifoldAlgebras k Empty p v fun e he => ⟨?_, ?_⟩
  · have h : (relativeFunctorSpace.toHom v ≫ p ≫ 𝟙 _).app _ e =
        ((nonunitalSuboperad _).ι ≫ ManifoldLittleCubes.finProj k Empty ≫ 𝟙 _).app _ e := by
      simp only [Category.comp_id, hv]
    change FinPointed.inert ((relativeFunctorSpace.toHom v ≫ p ≫ 𝟙 _).app _ e).down.hom
    rw [h]
    exact he.1
  · simp only [Category.comp_id]
    refine isCocartesianEdge_of_eq _ (funext fun j => ?_)
    have h := congrArg (fun φ => (φ.app _ e).down.obj 1) hv
    have h0 := finProj_empty_obj ((nonunitalSuboperad _).ι.app _ e) 1
    exact (Fin.cast (h.trans h0) j).elim0

/-- HA Example 5.5.2.8 at the disk `U = ℝ¹` in the model `(ℕ, ≤, max, 0)`: `∫_{ℝ¹} A`
has value `1 = A(ℝ¹)`, the value of the commutative algebra `A = 1` on one disk.
Catalogue: ht-def-topological-chiral-homology. -/
theorem fval_obj_chiralHomologyLine : fval chiralHomologyLine.obj = 1 :=
  fval_apex_tensorColimit subIncl ⟨univDisks, Set.subset_univ _⟩ univDisks_nonempty _
    (theta_eq subIncl)

/-- `∫_{ℝ¹} 1` along the genuine operad map `ψ : E_{ℝ¹}^⊗ → Comm^⊗ = N(Fin∗)`, for
the commutative algebra `1` on `Comm`, is inhabited, with value `1`.
Catalogue: ht-not-abuse-of-notation-topological-chiral-homology-along-a-map-of. -/
theorem exists_along_finProj :
    ∃ T : TopologicalChiralHomology.along p (ManifoldLittleCubes.finProj 1 (𝔼 1)) commOne
      (Set.univ : Set (𝔼 1)), fval (TopologicalChiralHomology.obj T) = 1 :=
  ⟨chiralHomologyLineOf _ finProj_comp_commOne,
    fval_apex_tensorColimit subIncl ⟨univDisks, Set.subset_univ _⟩ univDisks_nonempty _
      (by
        change discreteNerveMap (subIncl ⋙ compsAll 1 (𝔼 1)) ≫
          OpenDisk.tensorToManifoldLittleCubesNerve 1 (𝔼 1) ≫
            (ManifoldLittleCubes.finProj 1 (𝔼 1) ≫ commOne) = _
        rw [finProj_comp_commOne]
        exact theta_eq subIncl)⟩

/-- `∫_{ℝ¹} 1 = 1` as factorization homology in `(ℕ, ≤, max, 0)`: the colimit over
`Disj(ℝ¹)^nu` of the nonunital algebra `1` has value `1`.
Catalogue: ht-con-factorization-homology. -/
theorem fval_obj_factorizationHomologyLine : fval factorizationHomologyLine.obj = 1 :=
  fval_apex_tensorColimit nuIncl ⟨⟨univDisks, univDisks_nonempty⟩⟩ univDisks_nonempty _ (by
    change Subcomplex.lift _ range_le_nonunital ≫ algOneNu = _
    rw [algOneNu, comp_liftLabel]
    refine liftLabel_congr ?_ _ _
    rw [← Category.assoc, Subcomplex.lift_ι]
    ext ⟨⟨n⟩⟩ x
    rfl)

/-- HA Example 5.5.2.8 in the model `(ℕ, ≤, max, 0)`, for every witness: every topological
chiral homology `∫_{ℝ¹} A` of the commutative algebra `A = 1` on `E_{ℝ¹}` has value
`1 = A(ℝ¹)`.
Catalogue: ht-def-topological-chiral-homology. -/
theorem TopologicalChiralHomology.fval_obj_eq_one
    (T : TopologicalChiralHomology p algOne (Set.univ : Set (𝔼 1))) : fval T.obj = 1 := by
  have hθ : discreteNerveMap T.components ≫
      OpenDisk.tensorToManifoldLittleCubesNerve 1 (𝔼 1) ≫ algOne =
      liftLabel (discreteNerveMap T.components ≫
        OpenDisk.tensorToManifoldLittleCubesNerve 1 (𝔼 1) ≫
          ManifoldLittleCubes.finProj 1 (𝔼 1))
        (fun _ => 1) fun _ => le_rfl := by
    unfold algOne
    rw [← Category.assoc, comp_liftLabel]
    exact liftLabel_congr (Category.assoc _ _ _) _ _
  obtain ⟨i, -⟩ := TopologicalChiralHomology.mem_components T ⟨univDisks, Set.subset_univ _⟩
    (x := 0) trivial
  exact fval_apex_of_tensorColimit _ hθ T.toTensorColimit
    (baseVertex (⟨univDisks, Set.subset_univ _⟩ :
      {V : DisjointDisks 1 (𝔼 1) // V.1 ⊆ Set.univ}))
    ⟨Fin.cast (card_tensorToManifoldLittleCubes _).symm i⟩

/-- Factorization homology of `ℝ¹` in the model `(ℕ, ≤, max, 0)`, for every witness: every
`∫_{ℝ¹} A` of the nonunital commutative algebra `A = 1` has value `1`.
Catalogue: ht-con-factorization-homology. -/
theorem FactorizationHomology.fval_obj_eq_one (T : FactorizationHomology 1 (𝔼 1) p algOneNu) :
    fval T.obj = 1 := by
  have hθ : T.lift ≫ algOneNu = liftLabel (discreteNerveMap T.components ≫
      OpenDisk.tensorToManifoldLittleCubesNerve 1 (𝔼 1) ≫
        ManifoldLittleCubes.finProj 1 (𝔼 1))
        (fun _ => 1) fun _ => le_rfl := by
    unfold algOneNu
    rw [comp_liftLabel]
    refine liftLabel_congr ?_ _ _
    rw [← Category.assoc, T.lift_ι, Category.assoc]
  exact fval_apex_of_tensorColimit _ hθ T.toTensorColimit
    (baseVertex (⟨⟨univDisks, univDisks_nonempty⟩⟩ : DisjointDisks.Nu 1 (𝔼 1)))
    ⟨Fin.cast (card_tensorToManifoldLittleCubes _).symm
      ⟨0, FactorizationHomology.components_pos T ⟨⟨univDisks, univDisks_nonempty⟩⟩⟩⟩

/-- The degenerate case `U = ∅` in the model `(ℕ, ≤, max, 0)`, for every witness: every
`∫_∅ A` of the commutative algebra `A = 1` on `E_{ℝ¹}` is the unit `0`
(`Disj_{⊆∅} = {∅}`, and `θ^⊗(∅)` is the push of the empty tuple).
Catalogue: ht-def-topological-chiral-homology. -/
theorem TopologicalChiralHomology.fval_obj_empty
    (T : TopologicalChiralHomology p algOne (∅ : Set (𝔼 1))) : fval T.obj = 0 := by
  have hθ : discreteNerveMap T.components ≫
      OpenDisk.tensorToManifoldLittleCubesNerve 1 (𝔼 1) ≫ algOne =
      liftLabel (discreteNerveMap T.components ≫
        OpenDisk.tensorToManifoldLittleCubesNerve 1 (𝔼 1) ≫
          ManifoldLittleCubes.finProj 1 (𝔼 1))
        (fun _ => 1) fun _ => le_rfl := by
    unfold algOne
    rw [← Category.assoc, comp_liftLabel]
    exact liftLabel_congr (Category.assoc _ _ _) _ _
  refine fval_apex_eq_zero_of_tensorColimit _ hθ T.toTensorColimit fun a => ⟨fun i => ?_⟩
  exact (Fin.cast ((card_tensorToManifoldLittleCubes (T.components.obj (vJ a))).trans
    (TopologicalChiralHomology.len_eq_zero_of_subset_empty T (vJ a))) i).elim0

/-- The degenerate case `U = ∅` along the operad map
`ψ : E_{ℝ¹}^⊗ → Comm^⊗ = N(Fin∗)`, for every witness: `∫_∅ 1` along `ψ`, for the
commutative algebra `1` on `Comm`, is the unit `0`.
Catalogue: ht-not-abuse-of-notation-topological-chiral-homology-along-a-map-of. -/
theorem along_empty
    (T : TopologicalChiralHomology.along p (ManifoldLittleCubes.finProj 1 (𝔼 1)) commOne
      (∅ : Set (𝔼 1))) :
    fval (TopologicalChiralHomology.obj T) = 0 := by
  have h : ∀ (A) (_ : A = algOne) (T : TopologicalChiralHomology p A (∅ : Set (𝔼 1))),
      fval T.obj = 0 := by
    rintro _ rfl T
    exact TopologicalChiralHomology.fval_obj_empty T
  exact h _ finProj_comp_commOne T

/-- The degenerate case `M = ∅` in the model `(ℕ, ≤, max, 0)`, for every witness: every
`∫_∅ A` of the nonunital algebra `A = 1` is `0`, the initial object (`Disj(∅)^nu` is empty, so
the cocone with apex `0` exists and the colimit lies below it).
Catalogue: ht-con-factorization-homology. -/
theorem FactorizationHomology.fval_obj_empty (k : ℕ)
    (T : FactorizationHomology k Empty p (algOneNuOf k Empty)) : fval T.obj = 0 := by
  have h := rel_coconeApex_of_isColimitCocone TF T.toTensorColimit.isColimit
    (mkCocone T.toTensorColimit.diagram TF (gen 0) fun a =>
      (vJ a).obj.property.some.elim)
  change fval _ ≤ fval _ at h
  rwa [coconeApex_mkCocone, fval_gen, Nat.le_zero] at h

end TopologicalChiralSanity

