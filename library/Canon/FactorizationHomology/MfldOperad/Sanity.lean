import Canon.FactorizationHomology.MfldOperad
import Canon.Lemmas.FactorizationHomology.MfldOperad
import Canon.FactorizationHomology.Manifold.Sanity
import Canon.FactorizationHomology.Models.MappingSpaces
import Canon.FactorizationHomology.Models.PushStrict
import Canon.FactorizationHomology.Models.Segal
import Canon.Lemmas.FactorizationHomology.Invariant
import Canon.Lemmas.InfinityCat.CoherentCoCartesian
import Canon.Lemmas.InfinityCat.DiscreteLeftFibration
import Canon.Lemmas.InfinityCat.NerveInnerFibration

/-!
# Tests for the symmetric monoidal ∞-category of finitary manifolds

## Morphisms of finite families of manifolds

* a morphism `(α, φ)` sends the base point and the members whose index goes to the base point to
  the base point, is injective away from the base point (`MfldOp.Fam.hom_injOn`), and its component
  at an index `i` with `α i = j` is an embedding of the member `M i` in the member `N j`
  (`MfldOp.Fam.exists_emb_of_index_eq_some`);
* the morphisms between one-member families over the identity are the embeddings between the
  members (`MfldOp.Fam.existsUnique_single_map_eq`), and the space of embeddings is embedded in the
  space of morphisms (`MfldOp.Fam.isEmbedding_single_map`);
* examples: the morphism that discards every member (`MfldOp.Fam.exists_hom_index_eq_none`), so
  that the empty family is a zero object (`MfldOp.Fam.isZero_empty`), and the multiplication of
  discs, the morphism from two copies of `ℝ^(n+1)` to `ℝ^(n+1)` given by two disjoint open
  balls (`MfldOp.Fam.exists_hom_pair_euclidean`), which does not exist in dimension `0`;
* values: the morphisms from a family to a one-member family `S` that keep every member are
  the embeddings of the disjoint union of the family in `S`
  (`MfldOp.Fam.existsUnique_hom_of_emb_total`, `MfldOp.Fam.existsUnique_emb_total_of_hom`), and
  the morphisms over the identity of `⟨k⟩` are the `k`-tuples of embeddings
  (`MfldOp.Fam.existsUnique_hom_of_forall_emb`);
* non-example: the fold map of two copies of a manifold (`MfldOp.Fam.not_exists_hom_fold`);
* tensor products: for a family `X` with `k` members and a map of pointed sets `α : ⟨k⟩ → ⟨l⟩`,
  the family `MfldOp.Fam.push X α` of the disjoint unions of the members of `X` along `α` and
  the morphism `MfldOp.Fam.pushHom X α` over `α` are defined in `Models/Push.lean`; the edge of
  this morphism is a coCartesian lift of `α` (`MfldOp.isCoCartesianEdge_pushHom` below);
* identities and composites (`MfldOp.Fam.id_map`, `MfldOp.Fam.comp_map`, `MfldOp.Fam.comp_index`).

## The simplicial set `MfldOp n`, its structure map and the comparison map

* every family is the family of a vertex (`MfldOp.family_vertex`);
* the structure map sends a vertex with `k` members to `⟨k⟩`, the edge of a morphism `(α, φ)` to
  `α`, and a chain of morphisms to the chain of index maps (`MfldOp.proj_app_vertex`,
  `MfldOp.proj_app_edge`, `MfldOp.proj_app_ofNerve_app`); every edge of the base that starts
  at the image of a vertex lifts to an edge that starts at this vertex
  (`MfldOp.proj_app_edge_pushHom`), the edge to the family of disjoint unions, and this lift is
  coCartesian (`MfldOp.isCoCartesianEdge_pushHom`, `MfldOp.exists_isCoCartesianEdge_of_δ_eq`):
  the mapping spaces out of the disjoint unions over a map `β` are the mapping spaces out of
  the family over `β ∘ α`;
* `MfldOp n` is a quasicategory and its structure map is an inner fibration and a coCartesian
  fibration over the nerve of pointed finite sets (`MfldOp.innerFibration_proj`,
  `MfldOp.isCoCartesianFibration_proj`);
* `MfldOp n` with its structure map is a symmetric monoidal ∞-category
  (`MfldOp.isSymmetricMonoidal_proj`): the functors that take the members of a family are
  associated to the edges `ρ^i`, and together they identify the fibre over `⟨m⟩` with the
  `m`-fold product of the fibre over `⟨1⟩` (the Segal condition, `MfldOp.segal_proj` in
  `Models/Segal.lean`);
* the comparison map sends a manifold to the family with this one member and an embedding to
  the morphism it defines, it lands in the fibre over `⟨1⟩`, and it is injective on simplices
  (`MfldOp.family_ofNerve_app`, `MfldOp.ofNerve_app_edge`, `MfldOp.ofNerve_comp_proj_eq_const`,
  `MfldOp.ofNerve_app_injective`).

## Homotopies: `MfldOp n` is not the nerve of the category of families

* two morphisms of families `f g : X ⟶ Y` are the faces of a 2-simplex of `MfldOp n` whose
  third face is the identity of `Y` if and only if they are joined by a path in the space of
  morphisms (`MfldOp.exists_two_simplex_iff_joined`); for two embeddings of `M` in `N`, if and
  only if they are isotopic, that is, joined by a path in the space of embeddings with the
  compact-open topology (`MfldOp.exists_two_simplex_ofNerve_iff_joined`);
* example: the identity of `ℝ^n` and a translation (`MfldOp.exists_two_simplex_translation`);
  in the nerve of the category of families the two faces of such a simplex would be equal, so
  the comparison map from this nerve to `MfldOp (n + 1)` is not surjective on 2-simplices
  (`MfldOp.exists_not_mem_range_ofNerve`);
* non-example: the identity of the line and the reflection `x ↦ -x`
  (`MfldOp.not_exists_two_simplex_reflection`).
-/

namespace FactorizationHomology

universe u

open CategoryTheory Simplicial Topology Opposite

namespace MfldOp.Fam

variable {n : ℕ}

/-- Away from the base point a morphism of families is injective: two points that are sent to
the same point other than the base point are equal. -/
theorem hom_injOn {X Y : MfldOp.Fam.{u} n} (f : X ⟶ Y) :
    Set.InjOn (Hom.map f) (Hom.map f ⁻¹' Set.range Sum.inl) := by
  intro x hx y hy h
  exact congrArg Subtype.val (f.2.2.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (Subtype.ext h))

/-- The morphism of one-member families given by an embedding depends continuously on the
embedding, for the compact-open topology on embeddings. -/
theorem continuous_single_map (M N : Mfld.{u} n) :
    Continuous fun f : Emb M N => (single n).map f := by
  have : LocallyCompactSpace M := M.2.locallyCompactSpace
  refine continuous_hom_of_uncurry ?_ (IsLocallyConstant.const _)
  refine ProdSumDom.continuous_prod_sum ?_ ?_
  · refine ProdSumDom.continuous_prod_sigma fun i => ?_
    have h0 : Continuous fun p : Emb M N × M => p.1 p.2 :=
      Emb.continuous_eval (X := M) (Y := N)
    have h1 : Continuous fun p : Emb M N × M => (⟨i, p.1 p.2⟩ : (singleObj N).total) :=
      (continuous_sigmaMk (σ := fun _ : Fin 1 => (N : Type u)) (i := i)).comp h0
    have h : Continuous fun p : Emb M N × M =>
        (Sum.inl ⟨i, p.1 p.2⟩ : (singleObj N).pointed) :=
      continuous_inl.comp h1
    exact h
  · exact continuous_inr.comp continuous_snd

/-- Between any two families there is a morphism that sends every member to the base point. -/
theorem exists_hom_index_eq_none (X Y : MfldOp.Fam.{u} n) :
    ∃ f : X ⟶ Y, ∀ i, Hom.index f i = none := by
  refine ⟨⟨(fun _ => none, ContinuousMap.const _ (Sum.inr PUnit.unit)), fun x => ?_, ?_⟩,
    fun _ => rfl⟩
  · rcases x with x | x <;> rfl
  · have : IsEmpty ((ContinuousMap.const X.pointed (Sum.inr PUnit.unit : Y.pointed)) ⁻¹'
        Set.range Sum.inl) := ⟨fun ⟨x, y, hy⟩ => Sum.inl_ne_inr hy⟩
    exact IsEmbedding.of_subsingleton _

/-- The map of the identity morphism is the identity and its index map sends `i` to `i`. -/
theorem id_map (X : MfldOp.Fam.{u} n) :
    Hom.map (𝟙 X : X ⟶ X) = ContinuousMap.id _ ∧ Hom.index (𝟙 X : X ⟶ X) = some :=
  ⟨rfl, rfl⟩

/-- The map of a composite is the composite of the maps. -/
theorem comp_map {X Y Z : MfldOp.Fam.{u} n} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.pointed) :
    Hom.map (f ≫ g) x = Hom.map g (Hom.map f x) :=
  rfl

/-- The index map of a composite is the composite of the index maps as maps of pointed sets:
an index that is sent to the base point stays there. -/
theorem comp_index {X Y Z : MfldOp.Fam.{u} n} (f : X ⟶ Y) (g : Y ⟶ Z) (i : Fin X.1) :
    Hom.index (f ≫ g) i = (Hom.index f i).bind (Hom.index g) :=
  rfl

/-- A morphism sends the base point to the base point. -/
theorem hom_apply_inr {X Y : MfldOp.Fam.{u} n} (f : X ⟶ Y) (x : PUnit.{u + 1}) :
    Hom.map f (Sum.inr x) = Sum.inr PUnit.unit := by
  have h : Y.indexPt (Hom.map f (Sum.inr x)) = none := f.2.1 (Sum.inr x)
  rcases hy : Hom.map f (Sum.inr x) with y | y
  · rw [hy] at h
    exact absurd h (by simp [indexPt])
  · rfl

/-- A morphism sends a member whose index goes to the base point to the base point. -/
theorem hom_apply_of_index_eq_none {X Y : MfldOp.Fam.{u} n} (f : X ⟶ Y) {i : Fin X.1}
    (h : Hom.index f i = none) (x : X.2 i) :
    Hom.map f (Sum.inl ⟨i, x⟩) = Sum.inr PUnit.unit := by
  have h' : Y.indexPt (Hom.map f (Sum.inl ⟨i, x⟩)) = Hom.index f i :=
    f.2.1 (Sum.inl ⟨i, x⟩)
  rcases hy : Hom.map f (Sum.inl ⟨i, x⟩) with y | y
  · rw [hy] at h'
    exact absurd (h'.trans h) (by simp [indexPt])
  · rfl

/-- The component of a morphism `(α, φ)` at an index `i` with `α i = j` is an embedding of the
member `M i` in the member `N j`, in the sense of `Emb`. -/
theorem exists_emb_of_index_eq_some {X Y : MfldOp.Fam.{u} n} (f : X ⟶ Y) {i : Fin X.1}
    {j : Fin Y.1} (h : Hom.index f i = some j) :
    ∃ g : Emb (X.2 i) (Y.2 j), ∀ x, Hom.map f (Sum.inl ⟨i, x⟩) = Sum.inl ⟨j, g x⟩ := by
  have hmem : ∀ x : X.2 i, ∃ y : Y.2 j, Hom.map f (Sum.inl ⟨i, x⟩) = Sum.inl ⟨j, y⟩ := by
    intro x
    have h' : Y.indexPt (Hom.map f (Sum.inl ⟨i, x⟩)) = some j :=
      (f.2.1 (Sum.inl ⟨i, x⟩)).trans h
    rcases hy : Hom.map f (Sum.inl ⟨i, x⟩) with ⟨j', y⟩ | y
    · rw [hy] at h'
      obtain rfl : j' = j := Option.some.inj h'
      exact ⟨y, rfl⟩
    · rw [hy] at h'
      exact absurd h' (by simp [indexPt])
  choose g hg using hmem
  have he : IsEmbedding (fun y : Y.2 j => (Sum.inl ⟨j, y⟩ : Y.pointed)) :=
    IsEmbedding.inl.comp IsEmbedding.sigmaMk
  have hcomp : (fun y : Y.2 j => (Sum.inl ⟨j, y⟩ : Y.pointed)) ∘ g =
      fun x => Hom.map f (Sum.inl ⟨i, x⟩) := funext fun x => (hg x).symm
  have hemb : IsEmbedding fun x : X.2 i => Hom.map f (Sum.inl ⟨i, x⟩) := by
    have hin : ∀ x : X.2 i, (Sum.inl ⟨i, x⟩ : X.pointed) ∈
        Hom.map f ⁻¹' Set.range (Sum.inl : Y.total → Y.pointed) := fun x => by
      rw [Set.mem_preimage, hg x]
      exact ⟨_, rfl⟩
    have h0 : IsEmbedding (fun x : X.2 i => (Sum.inl ⟨i, x⟩ : X.pointed)) :=
      IsEmbedding.inl.comp IsEmbedding.sigmaMk
    have h1 : IsEmbedding (Set.codRestrict (fun x : X.2 i => (Sum.inl ⟨i, x⟩ : X.pointed))
        (Hom.map f ⁻¹' Set.range (Sum.inl : Y.total → Y.pointed)) hin) :=
      h0.codRestrict _ hin
    exact (IsEmbedding.subtypeVal.comp f.2.2).comp h1
  rw [← hcomp] at hemb
  have hg' : IsEmbedding g := (IsEmbedding.of_comp_iff he).1 hemb
  exact ⟨⟨⟨g, hg'.continuous⟩, hg'⟩, hg⟩

/-- The morphism of one-member families given by an embedding `g` has index map the identity
and sends a point `x` of the member to `g x`. -/
theorem single_map_apply {M N : Mfld.{u} n} (g : Emb M N) (x : M) :
    Hom.index ((single n).map g : singleObj M ⟶ singleObj N) = some ∧
      Hom.map ((single n).map g : singleObj M ⟶ singleObj N) (Sum.inl ⟨(0 : Fin 1), x⟩) =
        Sum.inl ⟨(0 : Fin 1), g x⟩ :=
  ⟨rfl, rfl⟩

/-- The morphisms between two one-member families whose index map is the identity are exactly
the morphisms given by the embeddings between the members. -/
theorem existsUnique_single_map_eq {M N : Mfld.{u} n} (f : singleObj M ⟶ singleObj N)
    (h : Hom.index f (0 : Fin 1) = some (0 : Fin 1)) : ∃! g : Emb M N, (single n).map g = f := by
  obtain ⟨g, hg⟩ := exists_emb_of_index_eq_some f h
  refine ⟨g, ?_, fun g' hg' => ?_⟩
  · refine Subtype.ext (Prod.ext (funext fun i => ?_) (ContinuousMap.ext fun x => ?_))
    · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact h.symm
    · rcases x with ⟨i, x⟩ | x
      · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact (hg x).symm
      · exact (hom_apply_inr f x).symm
  · refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    have h1 := congrArg
      (fun k : singleObj M ⟶ singleObj N => Hom.map k (Sum.inl ⟨(0 : Fin 1), x⟩)) hg'
    have h2 : (Sum.inl ⟨(0 : Fin 1), g' x⟩ : (singleObj N).pointed) =
        Sum.inl ⟨(0 : Fin 1), g x⟩ := h1.trans (hg x)
    exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj h2)).2

/-- The space of embeddings of `M` in `N` is embedded in the space of morphisms between the
one-member families: the topology of the morphisms restricts to the compact-open topology of
the embeddings. -/
theorem isEmbedding_single_map (M N : Mfld.{u} n) :
    IsEmbedding fun f : Emb M N => (single n).map f := by
  have hc : Continuous fun f : Emb M N => (single n).map f := continuous_single_map M N
  let ι : C(M, (singleObj M).pointed) :=
    ⟨fun x => Sum.inl ⟨(0 : Fin 1), x⟩, continuous_inl.comp continuous_sigmaMk⟩
  let κ : C(N, (singleObj N).pointed) :=
    ⟨fun x => Sum.inl ⟨(0 : Fin 1), x⟩, continuous_inl.comp continuous_sigmaMk⟩
  have hκ : IsEmbedding κ := IsEmbedding.inl.comp IsEmbedding.sigmaMk
  have hg : Continuous fun k : singleObj M ⟶ singleObj N => (Hom.map k).comp ι :=
    (ContinuousMap.continuous_precomp ι).comp (continuous_hom_map _ _)
  have hgf : IsInducing ((fun k : singleObj M ⟶ singleObj N => (Hom.map k).comp ι) ∘
      fun f : Emb M N => (single n).map f) := by
    have h1 : ((fun k : singleObj M ⟶ singleObj N => (Hom.map k).comp ι) ∘
        fun f : Emb M N => (single n).map f) = (fun f : C(M, N) => κ.comp f) ∘ Subtype.val :=
      rfl
    rw [h1]
    exact (ContinuousMap.isInducing_postcomp κ hκ.isInducing).comp IsInducing.subtypeVal
  refine ⟨IsInducing.of_comp hc hg hgf, fun f f' hff' => ?_⟩
  refine Subtype.ext (ContinuousMap.ext fun x => ?_)
  have h1 := congrArg
    (fun k : singleObj M ⟶ singleObj N => Hom.map k (Sum.inl ⟨(0 : Fin 1), x⟩)) hff'
  exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj h1)).2

/-- The empty family is a zero object of the category of families: every family has exactly one
morphism to it and exactly one morphism from it. -/
theorem isZero_empty : Limits.IsZero (C := MfldOp.Fam.{u} n) ⟨0, Fin.elim0⟩ := by
  refine ⟨fun Y => ?_, fun X => ?_⟩
  · obtain ⟨f, -⟩ := exists_hom_index_eq_none (⟨0, Fin.elim0⟩ : MfldOp.Fam.{u} n) Y
    refine ⟨⟨⟨f⟩, fun g => ?_⟩⟩
    refine Subtype.ext (Prod.ext (funext fun i => i.elim0) (ContinuousMap.ext fun x => ?_))
    rcases x with ⟨i, x⟩ | x
    · exact i.elim0
    · exact (hom_apply_inr g x).trans (hom_apply_inr f x).symm
  · obtain ⟨f, -⟩ := exists_hom_index_eq_none X (⟨0, Fin.elim0⟩ : MfldOp.Fam.{u} n)
    refine ⟨⟨⟨f⟩, fun g => ?_⟩⟩
    refine Subtype.ext (Prod.ext (funext fun i => ?_) (ContinuousMap.ext fun x => ?_))
    · change Hom.index g i = Hom.index f i
      rcases hgi : Hom.index g i with _ | j
      · rcases hfi : Hom.index f i with _ | j
        · rfl
        · exact j.elim0
      · exact j.elim0
    · change Hom.map g x = Hom.map f x
      rcases hgx : Hom.map g x with ⟨j, y⟩ | y
      · exact j.elim0
      · rcases hfx : Hom.map f x with ⟨j, y'⟩ | y'
        · exact j.elim0
        · rfl

/-- An embedding of the disjoint union of the members of a family `X` in a manifold `S` is a
morphism from `X` to the one-member family `S` over the map of pointed sets that sends every
index to the one index of `S`, and it is the only such morphism with this underlying map. -/
theorem existsUnique_hom_of_emb_total (X : MfldOp.Fam.{u} n) (S : Mfld.{u} n)
    (e : Emb X.total S) :
    ∃! f : X ⟶ singleObj S, (∀ i, Hom.index f i = some (0 : Fin 1)) ∧
      ∀ x, Hom.map f (Sum.inl x) = Sum.inl ⟨(0 : Fin 1), e x⟩ := by
  refine ⟨homOfEmbedding (Y := singleObj S) (fun _ => (0 : Fin 1))
    ⟨fun x => ⟨(0 : Fin 1), e x⟩, continuous_sigmaMk.comp e.1.continuous⟩ (fun _ => rfl)
    (IsEmbedding.sigmaMk.comp e.2), ⟨fun _ => rfl, fun _ => rfl⟩, fun f' hf' => ?_⟩
  refine Subtype.ext (Prod.ext (funext fun i => hf'.1 i) (ContinuousMap.ext fun x => ?_))
  rcases x with x | x
  · exact hf'.2 x
  · exact hom_apply_inr f' x

/-- Conversely, a morphism from a family `X` to a one-member family `S` over the map of pointed
sets that sends every index to the one index of `S` is given by exactly one embedding of the
disjoint union of the members of `X` in `S`. -/
theorem existsUnique_emb_total_of_hom {X : MfldOp.Fam.{u} n} {S : Mfld.{u} n}
    (f : X ⟶ singleObj S) (hf : ∀ i, Hom.index f i = some (0 : Fin 1)) :
    ∃! e : Emb X.total S, ∀ x, Hom.map f (Sum.inl x) = Sum.inl ⟨(0 : Fin 1), e x⟩ := by
  have hmem : ∀ x : X.total, ∃ y : S, Hom.map f (Sum.inl x) = Sum.inl ⟨(0 : Fin 1), y⟩ := by
    intro x
    have h' : (singleObj S).indexPt (Hom.map f (Sum.inl x)) = some (0 : Fin 1) :=
      (f.2.1 (Sum.inl x)).trans (hf x.1)
    rcases hy : Hom.map f (Sum.inl x) with ⟨j', y⟩ | y
    · obtain rfl : j' = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact ⟨y, rfl⟩
    · rw [hy] at h'
      exact absurd h' (by simp [indexPt])
  choose g hg using hmem
  have he : IsEmbedding (fun y : S => (Sum.inl ⟨(0 : Fin 1), y⟩ : (singleObj S).pointed)) :=
    IsEmbedding.inl.comp IsEmbedding.sigmaMk
  have hcomp : (fun y : S => (Sum.inl ⟨(0 : Fin 1), y⟩ : (singleObj S).pointed)) ∘ g =
      fun x => Hom.map f (Sum.inl x) := funext fun x => (hg x).symm
  have hemb : IsEmbedding fun x : X.total => Hom.map f (Sum.inl x) := by
    have hin : ∀ x : X.total, (Sum.inl x : X.pointed) ∈
        Hom.map f ⁻¹' Set.range (Sum.inl : (singleObj S).total → (singleObj S).pointed) :=
      fun x => by
        rw [Set.mem_preimage, hg x]
        exact ⟨_, rfl⟩
    have h1 : IsEmbedding (Set.codRestrict (fun x : X.total => (Sum.inl x : X.pointed))
        (Hom.map f ⁻¹' Set.range (Sum.inl : (singleObj S).total → (singleObj S).pointed)) hin) :=
      IsEmbedding.inl.codRestrict _ hin
    exact (IsEmbedding.subtypeVal.comp f.2.2).comp h1
  rw [← hcomp] at hemb
  have hg' : IsEmbedding g := (IsEmbedding.of_comp_iff he).1 hemb
  refine ⟨⟨⟨g, hg'.continuous⟩, hg'⟩, hg, fun e' he' => ?_⟩
  refine Subtype.ext (ContinuousMap.ext fun x => ?_)
  have h2 : (Sum.inl ⟨(0 : Fin 1), e' x⟩ : (singleObj S).pointed) = Sum.inl ⟨(0 : Fin 1), g x⟩ :=
    (he' x).symm.trans (hg x)
  exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj h2)).2

/-- The morphisms between two families with the same number `k` of members over the identity
map of `⟨k⟩` are the `k`-tuples of embeddings between the members: a tuple of embeddings is
the tuple of components of exactly one such morphism.  So the fibre of the category of
families over `⟨k⟩` is the `k`-fold product of the category of manifolds and embeddings. -/
theorem existsUnique_hom_of_forall_emb {k : ℕ} (M N : Fin k → Mfld.{u} n)
    (g : ∀ i, Emb (M i) (N i)) :
    ∃! f : Hom (n := n) ⟨k, M⟩ ⟨k, N⟩, Hom.index f = some ∧
      ∀ (i : Fin k) (x : M i), Hom.map f (Sum.inl ⟨i, x⟩) = Sum.inl ⟨i, g i x⟩ := by
  refine ⟨homOfEmbedding (X := ⟨k, M⟩) (Y := ⟨k, N⟩) id
    ⟨Sigma.map id fun i => g i, Continuous.sigma_map fun i => (g i).1.continuous⟩ (fun _ => rfl)
    ((isEmbedding_sigmaMap (σ := fun i => (M i : Type u)) (τ := fun i => (N i : Type u))
      (f₁ := id) (f₂ := fun i => g i) Function.injective_id).2 fun i => (g i).2),
    ⟨rfl, fun _ _ => rfl⟩, fun f' hf' => ?_⟩
  refine Subtype.ext (Prod.ext hf'.1 (ContinuousMap.ext fun x => ?_))
  rcases x with ⟨i, x⟩ | x
  · exact hf'.2 i x
  · exact hom_apply_inr f' x

/-- The multiplication of discs: in positive dimension there is a morphism from the family of
two copies of Euclidean space to the one-member family of Euclidean space over the map of
pointed sets `⟨2⟩ → ⟨1⟩` that sends both indices to the one index.  It is given by two disjoint
open balls. -/
theorem exists_hom_pair_euclidean (n : ℕ) :
    ∃ f : Hom (n := n + 1)
        ⟨2, fun _ => ⟨TopCat.of (EuclideanSpace ℝ (Fin (n + 1))),
          isFinitaryManifold_euclidean (n + 1)⟩⟩
        (singleObj ⟨TopCat.of (EuclideanSpace ℝ (Fin (n + 1))),
          isFinitaryManifold_euclidean (n + 1)⟩),
      ∀ i, Hom.index f i = some (0 : Fin 1) := by
  obtain ⟨e⟩ := nonempty_emb_two_euclidean n
  obtain ⟨f, hf, -⟩ := existsUnique_hom_of_emb_total (n := n + 1)
    ⟨2, fun _ => ⟨TopCat.of (EuclideanSpace ℝ (Fin (n + 1))),
      isFinitaryManifold_euclidean (n + 1)⟩⟩
    ⟨TopCat.of (EuclideanSpace ℝ (Fin (n + 1))), isFinitaryManifold_euclidean (n + 1)⟩ e
  exact ⟨f, hf.1⟩

/-- In dimension `0` there is no such morphism: Euclidean space is a point, and two points do
not embed in one point. -/
theorem not_exists_hom_pair_euclidean_zero :
    ¬ ∃ f : Hom (n := 0)
        ⟨2, fun _ => ⟨TopCat.of (EuclideanSpace ℝ (Fin 0)), isFinitaryManifold_euclidean 0⟩⟩
        (singleObj ⟨TopCat.of (EuclideanSpace ℝ (Fin 0)), isFinitaryManifold_euclidean 0⟩),
      ∀ i, Hom.index f i = some (0 : Fin 1) := by
  rintro ⟨f, hf⟩
  obtain ⟨e, -⟩ := existsUnique_emb_total_of_hom f hf
  exact isEmpty_emb_two_euclidean_zero.false e

/-- The fold map from two copies of a manifold with a point to the manifold is not a morphism
of families: no morphism restricts to the identity on both copies. -/
theorem not_exists_hom_fold (M : Mfld.{u} n) [Nonempty M] :
    ¬ ∃ f : Hom ⟨2, fun _ => M⟩ (singleObj M),
      ∀ (i : Fin 2) (x : M), Hom.map f (Sum.inl ⟨i, x⟩) = Sum.inl ⟨(0 : Fin 1), x⟩ := by
  rintro ⟨f, hf⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  have h := hom_injOn (X := ⟨2, fun _ => M⟩) (Y := singleObj M) f
    (x₁ := Sum.inl ⟨(0 : Fin 2), x⟩) (x₂ := Sum.inl ⟨(1 : Fin 2), x⟩)
    (by rw [Set.mem_preimage, hf]; exact ⟨_, rfl⟩) (by rw [Set.mem_preimage, hf]; exact ⟨_, rfl⟩)
    ((hf 0 x).trans (hf 1 x).symm)
  have h2 : (0 : Fin 2) = 1 := (Sigma.mk.inj (Sum.inl.inj h)).1
  exact absurd h2 (by decide)

end MfldOp.Fam

namespace MfldOp

variable {n : ℕ}

/-- The vertex of a manifold `M` stands for the family with the one member `M`. -/
theorem family_pt (M : Mfld.{u} n) : family (pt M) = ⟨1, fun _ => M⟩ :=
  rfl

/-- The structure map sends a vertex, a family with `k` members, to the pointed set `⟨k⟩`. -/
theorem proj_app_vertex (S : (MfldOp.{u} n) _⦋0⦌) :
    (proj n).app _ S = InfinityCat.NFin.pt (family S).1 := by
  apply nerveEquiv.injective
  rfl

/-- The comparison map from the nerve of manifolds and embeddings sends a manifold `M` to the
family with the one member `M`. -/
theorem family_ofNerve_app (M : Mfld.{u} n) :
    family ((ofNerve n).app _ (nerveEquiv.symm M)) = ⟨1, fun _ => M⟩ :=
  rfl

/-- The comparison map from the nerve of manifolds and embeddings lands in the fibre of the
structure map over the pointed set `⟨1⟩`. -/
theorem ofNerve_comp_proj_eq_const :
    ofNerve.{u} n ≫ proj n = SSet.const (InfinityCat.NFin.pt 1) :=
  ofNerve_comp_proj n

/-- The structure map sends the vertex of a manifold to the pointed set `⟨1⟩`. -/
theorem proj_app_pt (M : Mfld.{u} n) : (proj n).app _ (pt M) = InfinityCat.NFin.pt 1 :=
  proj_app_vertex (pt M)

/-- Every finite family of manifolds is the family of a vertex of `MfldOp n`, namely of the
image of the corresponding vertex of the nerve of the ordinary category of families. -/
theorem family_vertex (X : MfldOp.Fam.{u} n) :
    family ((CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app _ (nerveEquiv.symm X)) = X :=
  rfl

/-- The structure map sends the simplex of a chain of composable morphisms of families to the
chain of their index maps, a simplex of the nerve of pointed finite sets: on the nerve of the
ordinary category of families it is the nerve of the functor that sends a family to its
pointed set of indices and a morphism to its index map. -/
theorem proj_app_ofNerve_app {d : ℕ} (x : ComposableArrows (MfldOp.Fam.{u} n) d) :
    (proj n).app (op ⦋d⦌) ((CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋d⦌) x) =
      x ⋙ MfldOp.Fam.indexFunctor n :=
  CoherentNerve.toNerveApp_ofOrderFunctor (MfldOp.Fam.isConstantOnEdges_indexFunctor n) d x

/-- The structure map sends the edge of a morphism `(α, φ)` of families to the edge `α` of the
nerve of pointed finite sets. -/
theorem proj_app_edge {X Y : MfldOp.Fam.{u} n} (f : X ⟶ Y) :
    (proj n).app (op ⦋1⦌)
        ((CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      ComposableArrows.mk₁ (X₀ := InfinityCat.FinPtd.of X.1) (X₁ := InfinityCat.FinPtd.of Y.1)
        (MfldOp.Fam.Hom.index f) :=
  (proj_app_ofNerve_app (ComposableArrows.mk₁ f)).trans
    (CoherentNerve.mk₁_comp f (MfldOp.Fam.indexFunctor n))

/-- The comparison map from the nerve of manifolds and embeddings sends the edge of an
embedding `g` to the edge of the morphism of one-member families given by `g`. -/
theorem ofNerve_app_edge {M N : Mfld.{u} n} (g : M ⟶ N) :
    (ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ g) =
      (CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((MfldOp.Fam.single n).map g)) := by
  change (CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋1⦌)
    (ComposableArrows.mk₁ g ⋙ MfldOp.Fam.single n) = _
  rw [CoherentNerve.mk₁_comp]

/-- Every edge of the nerve of pointed finite sets that starts at the image of a vertex lifts
to an edge of `MfldOp n` that starts at this vertex: for a family `X` with `k` members and a
map of pointed sets `α : ⟨k⟩ → ⟨l⟩`, the structure map sends the edge of the morphism from `X`
to the family of the disjoint unions of the members of `X` along `α` to the edge `α`. -/
theorem proj_app_edge_pushHom (X : MfldOp.Fam.{u} n) {l : ℕ}
    (α : InfinityCat.FinPtd.of X.1 ⟶ InfinityCat.FinPtd.of l) :
    (proj n).app (op ⦋1⦌)
        ((CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (MfldOp.Fam.pushHom X α))) =
      ComposableArrows.mk₁ (X₀ := InfinityCat.FinPtd.of X.1) (X₁ := InfinityCat.FinPtd.of l) α :=
  proj_app_edge (MfldOp.Fam.pushHom X α)

/-- Disjoint unions are the tensor products: for a family `X` with `k` members and a map of
pointed sets `α : ⟨k⟩ → ⟨l⟩`, the edge of the morphism from `X` to the family of the disjoint
unions of the members of `X` along `α` is coCartesian for the structure map, so it is a
coCartesian lift of the edge `α` of the nerve of pointed finite sets. -/
theorem isCoCartesianEdge_pushHom (X : MfldOp.Fam.{u} n) {l : ℕ}
    (α : Fin X.1 → Option (Fin l)) :
    InfinityCat.IsCoCartesianEdge (proj.{u} n)
      ((CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (MfldOp.Fam.pushHom X α))) :=
  CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ (MfldOp.Fam.indexFunctor n)
    (MfldOp.Fam.isConstantOnEdges_indexFunctor n) (proj n) (fun _ _ => rfl) _
    (MfldOp.Fam.isStrictlyCoCartesian_pushHom X α)

/-- Every edge of the nerve of pointed finite sets whose source is the image of a vertex of
`MfldOp n` lifts to a coCartesian edge that starts at this vertex: the edge of the morphism
from the family of the vertex to the family of the disjoint unions of its members along the
given map of pointed sets. -/
theorem exists_isCoCartesianEdge_of_δ_eq (x : (MfldOp.{u} n) _⦋0⦌)
    (f : InfinityCat.NFin.{u + 1} _⦋1⦌)
    (hf : InfinityCat.NFin.{u + 1}.δ 1 f = (proj n).app _ x) :
    ∃ e : (MfldOp.{u} n) _⦋1⦌, (MfldOp.{u} n).δ 1 e = x ∧ (proj n).app _ e = f ∧
      InfinityCat.IsCoCartesianEdge (proj n) e := by
  obtain ⟨Y, hY⟩ := nerveEquiv.symm.surjective (InfinityCat.NFin.{u + 1}.δ 0 f)
  rw [proj_app_vertex] at hf
  obtain ⟨α, rfl⟩ := InfinityCat.exists_eq_mk₁ f (a := InfinityCat.FinPtd.of (family x).1)
    (b := Y) hf hY.symm
  exact ⟨_, (δ_one_ofNerve_app_mk₁ _).trans (ofNerve_app_family x),
    proj_app_edge_pushHom (family x) (l := Y.card) α,
    isCoCartesianEdge_pushHom (family x) (l := Y.card) α⟩

/-- The structure map of `MfldOp n` is an inner fibration: `MfldOp n` is a quasicategory, the
coherent nerve of a simplicial category whose mapping objects are Kan complexes, and the
target is the nerve of a category. -/
theorem innerFibration_proj (n : ℕ) : SSet.InnerFibration (proj.{u} n) :=
  InfinityCat.innerFibration_of_quasicategory_nerve (D := InfinityCat.FinPtd.{u + 1}) (proj n)

/-- The structure map of `MfldOp n` is a coCartesian fibration over the nerve of pointed finite
sets: it is an inner fibration, and the morphisms to the families of disjoint unions give the
coCartesian lifts. -/
theorem isCoCartesianFibration_proj (n : ℕ) :
    InfinityCat.IsCoCartesianFibration (proj.{u} n) :=
  ⟨innerFibration_proj n, exists_isCoCartesianEdge_of_δ_eq⟩

/-- The simplicial set of finite families of manifolds, with its structure map, is a symmetric
monoidal ∞-category: the structure map is a coCartesian fibration, and the functors that take
the members of a family, which are associated to the edges `ρ^i`, identify the fibre over `⟨m⟩`
with the `m`-fold product of the fibre over `⟨1⟩`. -/
instance isSymmetricMonoidal_proj (n : ℕ) : InfinityCat.IsSymmetricMonoidal (proj.{u} n) where
  isCoCartesianFibration := isCoCartesianFibration_proj n
  segal := segal_proj

/-- The comparison map from the nerve of manifolds and embeddings to `MfldOp n` is injective on
simplices of every dimension: a chain of composable embeddings is determined by its image. -/
theorem ofNerve_app_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((ofNerve.{u} n).app d) := by
  intro x y hxy
  have h1 : (x : ComposableArrows (Mfld.{u} n) d.unop.len) ⋙ MfldOp.Fam.single n =
      (y : ComposableArrows (Mfld.{u} n) d.unop.len) ⋙ MfldOp.Fam.single n :=
    CoherentNerve.ofNerve_app_injective (MfldOp.Fam.{u} n) d hxy
  have hobj : ∀ i, (x : ComposableArrows (Mfld.{u} n) d.unop.len).obj i =
      (y : ComposableArrows (Mfld.{u} n) d.unop.len).obj i := fun i => by
    have h2 := congrArg (fun F : ComposableArrows (MfldOp.Fam.{u} n) d.unop.len => F.obj i) h1
    exact congrFun (eq_of_heq (Sigma.mk.inj h2).2) (0 : Fin 1)
  refine CategoryTheory.Functor.ext hobj fun i j f => ?_
  have h3 := Functor.congr_hom h1 f
  apply (MfldOp.Fam.isEmbedding_single_map _ _).injective
  change (MfldOp.Fam.single n).map _ = (MfldOp.Fam.single n).map _
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact h3

/-- Two morphisms of families are the ends of an edge of the simplicial set of morphisms if and
only if they are joined by a path in the space of morphisms. -/
theorem Fam.exists_edge_iff_joined {X Y : MfldOp.Fam.{u} n} (f g : X ⟶ Y) :
    (∃ e : (SimplicialCategory.sHom X Y) _⦋1⦌,
        (SimplicialCategory.sHom X Y).δ 1 e = SimplicialCategory.homEquiv' X Y f ∧
        (SimplicialCategory.sHom X Y).δ 0 e = SimplicialCategory.homEquiv' X Y g) ↔
      Joined f g := by
  rw [Fam.homEquiv'_eq, Fam.homEquiv'_eq]
  exact exists_edge_toSSet_iff_joined (TopCat.of (X ⟶ Y)) f g

/-- Two morphisms of families `f g : X ⟶ Y` are homotopic edges of `MfldOp n` exactly when
they are isotopic: there is a 2-simplex of `MfldOp n` whose faces opposite to the vertices
`0`, `1`, `2` are the edges of the identity of `Y`, of `f` and of `g` if and only if `f` and
`g` are joined by a path in the space of morphisms. -/
theorem exists_two_simplex_iff_joined {X Y : MfldOp.Fam.{u} n} (f g : X ⟶ Y) :
    (∃ σ : (MfldOp.{u} n) _⦋2⦌,
        (MfldOp.{u} n).δ 0 σ = (CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (𝟙 Y)) ∧
        (MfldOp.{u} n).δ 1 σ = (CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋1⦌)
          (ComposableArrows.mk₁ f) ∧
        (MfldOp.{u} n).δ 2 σ = (CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋1⦌)
          (ComposableArrows.mk₁ g)) ↔
      Joined f g :=
  (CoherentNerve.exists_two_simplex_iff f g).trans (Fam.exists_edge_iff_joined f g)

/-- The morphisms of one-member families given by two embeddings are joined by a path in the
space of morphisms if and only if the embeddings are joined by a path in the space of
embeddings. -/
theorem Fam.joined_single_map_iff {M N : Mfld.{u} n} (f g : Emb M N) :
    Joined ((Fam.single n).map f : Fam.singleObj M ⟶ Fam.singleObj N) ((Fam.single n).map g) ↔
      Joined f g := by
  constructor
  · rintro ⟨γ⟩
    have hγ : ∀ t, γ t ∈ Set.range fun f : Emb M N => (Fam.single n).map f := fun t => by
      have hloc : IsLocallyConstant fun t => Fam.Hom.index (γ t) :=
        (Fam.isLocallyConstant_hom_index _ _).comp_continuous γ.continuous
      have h0 : Fam.Hom.index (γ t) = Fam.Hom.index (γ 0) :=
        hloc.apply_eq_of_preconnectedSpace t 0
      obtain ⟨g', hg', -⟩ := Fam.existsUnique_single_map_eq (γ t) ((congrFun h0 (0 : Fin 1)).trans
        (congrArg (fun k : Fam.singleObj M ⟶ Fam.singleObj N => Fam.Hom.index k (0 : Fin 1))
          γ.source))
      exact ⟨g', hg'⟩
    have h1 : JoinedIn ((fun f : Emb M N => (Fam.single n).map f) '' Set.univ)
        ((Fam.single n).map f) ((Fam.single n).map g) := by
      rw [Set.image_univ]
      exact ⟨γ, hγ⟩
    exact joinedIn_univ.1 (((Fam.isEmbedding_single_map M N).isInducing.joinedIn_image
      (Set.mem_univ _) (Set.mem_univ _)).1 h1)
  · rintro ⟨γ⟩
    exact ⟨γ.map (Fam.continuous_single_map M N)⟩

/-- Two embeddings `f g` of `M` in `N` are homotopic edges of `MfldOp n` exactly when they are
isotopic: there is a 2-simplex of `MfldOp n` whose faces opposite to the vertices `0`, `1`,
`2` are the edges of the identity of `N`, of `f` and of `g` if and only if `f` and `g` are
joined by a path in the space of embeddings, for the compact-open topology. -/
theorem exists_two_simplex_ofNerve_iff_joined {M N : Mfld.{u} n} (f g : Emb M N) :
    (∃ σ : (MfldOp.{u} n) _⦋2⦌,
        (MfldOp.{u} n).δ 0 σ = (ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 N)) ∧
        (MfldOp.{u} n).δ 1 σ =
          (ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (X₀ := M) (X₁ := N) f) ∧
        (MfldOp.{u} n).δ 2 σ =
          (ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (X₀ := M) (X₁ := N) g)) ↔
      Joined f g := by
  rw [ofNerve_app_edge, ofNerve_app_edge, ofNerve_app_edge, CategoryTheory.Functor.map_id]
  exact (exists_two_simplex_iff_joined _ _).trans (Fam.joined_single_map_iff f g)

/-- The translations of `ℝ^n` along a vector `v`, a continuous family of embeddings. -/
theorem exists_continuous_translations_euclidean (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    ∃ F : ℝ → Emb (Mfld.euclidean.{u} n) (Mfld.euclidean.{u} n),
      Continuous F ∧ ∀ t x, F t x = ⟨x.down + t • v⟩ := by
  refine ⟨fun t => ⟨⟨fun x => ⟨x.down + t • v⟩, by fun_prop⟩,
    (Homeomorph.ulift.trans ((Homeomorph.addRight (t • v)).trans
      Homeomorph.ulift.symm)).isEmbedding⟩, ?_, fun _ _ => rfl⟩
  refine Emb.continuous_of_continuous_uncurry _ ?_
  change Continuous fun p : ℝ × ULift.{u} (EuclideanSpace ℝ (Fin n)) =>
    (ULift.up (p.2.down + p.1 • v) : ULift.{u} (EuclideanSpace ℝ (Fin n)))
  fun_prop

/-- The identity of `ℝ^n` and the translation by a vector `v` are homotopic edges of
`MfldOp n`: they are the faces opposite to the vertices `1` and `2` of a 2-simplex whose face
opposite to `0` is the identity. -/
theorem exists_two_simplex_translation (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    ∃ (τ : Emb (Mfld.euclidean.{u} n) (Mfld.euclidean.{u} n)) (σ : (MfldOp.{u} n) _⦋2⦌),
      (∀ x, τ x = ⟨x.down + v⟩) ∧
      (MfldOp.{u} n).δ 0 σ =
        (ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 (Mfld.euclidean.{u} n))) ∧
      (MfldOp.{u} n).δ 1 σ =
        (ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 (Mfld.euclidean.{u} n))) ∧
      (MfldOp.{u} n).δ 2 σ = (ofNerve n).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (X₀ := Mfld.euclidean.{u} n) (X₁ := Mfld.euclidean.{u} n) τ) := by
  obtain ⟨F, hF, hFx⟩ := exists_continuous_translations_euclidean.{u} n v
  have h0 : F 0 = Emb.id _ :=
    Subtype.ext (ContinuousMap.ext fun x => by
      change F 0 x = x
      rw [hFx, zero_smul, add_zero]
      rfl)
  have hj : Joined (Emb.id (Mfld.euclidean.{u} n)) (F 1) :=
    ⟨⟨⟨fun t : unitInterval => F t, hF.comp continuous_subtype_val⟩, h0, rfl⟩⟩
  obtain ⟨σ, hσ⟩ := (exists_two_simplex_ofNerve_iff_joined _ _).2 hj
  exact ⟨F 1, σ, fun x => by rw [hFx, one_smul], hσ⟩

/-- The comparison map from the nerve of the category of families of manifolds of dimension
`n + 1` to `MfldOp (n + 1)` is not surjective on 2-simplices: the 2-simplex given by the
translations of `ℝ^(n+1)` along the first basis vector is not the simplex of a chain of two
composable morphisms, because its faces opposite to `0` and `1` are identities and its face
opposite to `2` is not. -/
theorem exists_not_mem_range_ofNerve (n : ℕ) :
    ∃ σ : (MfldOp.{u} (n + 1)) _⦋2⦌,
      σ ∉ Set.range ((CoherentNerve.ofNerve (MfldOp.Fam.{u} (n + 1))).app (op ⦋2⦌)) := by
  obtain ⟨τ, σ, hτ, h0, h1, h2⟩ :=
    exists_two_simplex_translation.{u} (n + 1) (EuclideanSpace.single 0 1)
  refine ⟨σ, ?_⟩
  rintro ⟨x, rfl⟩
  rw [ofNerve_app_edge, CategoryTheory.Functor.map_id] at h0 h1
  rw [ofNerve_app_edge] at h2
  have nat : ∀ k : Fin 3, (MfldOp.{u} (n + 1)).δ k
      ((CoherentNerve.ofNerve (MfldOp.Fam.{u} (n + 1))).app (op ⦋2⦌) x) =
      (CoherentNerve.ofNerve (MfldOp.Fam.{u} (n + 1))).app (op ⦋1⦌)
        ((nerve (MfldOp.Fam.{u} (n + 1))).δ k x) := fun k =>
    (SSet.δ_naturality_apply (CoherentNerve.ofNerve (MfldOp.Fam.{u} (n + 1))) k x).symm
  rw [nat] at h0 h1 h2
  have inj := CoherentNerve.ofNerve_app_injective (MfldOp.Fam.{u} (n + 1)) (op ⦋1⦌)
  have h3 : (MfldOp.Fam.single (n + 1)).map τ = 𝟙 _ :=
    CoherentNerve.eq_id_of_δ_eq _ x (inj h0) (inj h1) (inj h2)
  have h4 := congrArg (fun k : MfldOp.Fam.singleObj (Mfld.euclidean.{u} (n + 1)) ⟶
      MfldOp.Fam.singleObj (Mfld.euclidean.{u} (n + 1)) =>
    MfldOp.Fam.Hom.map k (Sum.inl ⟨(0 : Fin 1), ULift.up 0⟩)) h3
  have h5 : (Sum.inl ⟨(0 : Fin 1), τ (ULift.up 0)⟩ :
      (MfldOp.Fam.singleObj (Mfld.euclidean.{u} (n + 1))).pointed) =
        Sum.inl ⟨(0 : Fin 1), ULift.up 0⟩ := h4
  have h6 : τ (ULift.up 0) = ULift.up 0 := eq_of_heq (Sigma.mk.inj (Sum.inl.inj h5)).2
  have h7 := congrArg (fun q : ULift.{u} (EuclideanSpace ℝ (Fin (n + 1))) => q.down 0)
    ((hτ (ULift.up 0)).symm.trans h6)
  simp at h7

/-- The identity of the line and the reflection `x ↦ -x` are not homotopic edges of
`MfldOp 1`: no 2-simplex has them as its faces opposite to the vertices `1` and `2` and the
identity as its face opposite to `0`.  Along a path of embeddings of the line in itself the
sign of the difference of the values at two points cannot change. -/
theorem not_exists_two_simplex_reflection
    (ρ : Emb (Mfld.euclidean.{u} 1) (Mfld.euclidean.{u} 1)) (hρ : ∀ x, ρ x = ⟨-x.down⟩) :
    ¬ ∃ σ : (MfldOp.{u} 1) _⦋2⦌,
      (MfldOp.{u} 1).δ 0 σ =
        (ofNerve 1).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 (Mfld.euclidean.{u} 1))) ∧
      (MfldOp.{u} 1).δ 1 σ =
        (ofNerve 1).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 (Mfld.euclidean.{u} 1))) ∧
      (MfldOp.{u} 1).δ 2 σ = (ofNerve 1).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (X₀ := Mfld.euclidean.{u} 1) (X₁ := Mfld.euclidean.{u} 1) ρ) := by
  intro h
  obtain ⟨γ⟩ := (exists_two_simplex_ofNerve_iff_joined (Emb.id _) ρ).1 h
  let p₀ : ULift.{u} (EuclideanSpace ℝ (Fin 1)) := ⟨0⟩
  let p₁ : ULift.{u} (EuclideanSpace ℝ (Fin 1)) := ⟨EuclideanSpace.single 0 1⟩
  have hev : ∀ p : ULift.{u} (EuclideanSpace ℝ (Fin 1)),
      Continuous fun t : unitInterval => EuclideanSpace.proj (0 : Fin 1) ((γ t).1 p).down :=
    fun p => (EuclideanSpace.proj (0 : Fin 1)).continuous.comp (continuous_uliftDown.comp
      ((continuous_eval_const p).comp (continuous_subtype_val.comp γ.continuous)))
  have hΦ : Continuous fun t : unitInterval =>
      EuclideanSpace.proj (0 : Fin 1) ((γ t).1 p₁).down -
        EuclideanSpace.proj (0 : Fin 1) ((γ t).1 p₀).down := (hev p₁).sub (hev p₀)
  have h0 : EuclideanSpace.proj (0 : Fin 1) ((γ 0).1 p₁).down -
      EuclideanSpace.proj (0 : Fin 1) ((γ 0).1 p₀).down = 1 := by
    rw [γ.source]
    change (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 - (0 : EuclideanSpace ℝ (Fin 1)) 0 = 1
    simp
  have h1 : EuclideanSpace.proj (0 : Fin 1) ((γ 1).1 p₁).down -
      EuclideanSpace.proj (0 : Fin 1) ((γ 1).1 p₀).down = -1 := by
    rw [γ.target]
    have e1 : ρ.1 p₁ = ⟨-p₁.down⟩ := hρ p₁
    have e0 : ρ.1 p₀ = ⟨-p₀.down⟩ := hρ p₀
    rw [e1, e0]
    change (-EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 - (-(0 : EuclideanSpace ℝ (Fin 1))) 0 = -1
    simp
  obtain ⟨t, ht⟩ := intermediate_value_univ (1 : unitInterval) 0 hΦ
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by rw [h1]; norm_num, by rw [h0]; norm_num⟩)
  have hab : ((γ t).1 p₁).down = ((γ t).1 p₀).down := by
    ext i
    rw [Subsingleton.elim i 0]
    exact sub_eq_zero.1 ht
  have hp : p₁ = p₀ := (γ t).2.injective (ULift.ext _ _ hab)
  have h2 := congrArg (fun q : ULift.{u} (EuclideanSpace ℝ (Fin 1)) => q.down 0) hp
  simp [p₀, p₁] at h2

end MfldOp

end FactorizationHomology
