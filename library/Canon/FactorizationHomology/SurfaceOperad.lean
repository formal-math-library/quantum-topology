/-
The symmetric monoidal ∞-category of framed or oriented surfaces with corners.
-/
import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.UnitInterval
import Canon.InfinityCat.FinPointed
import Canon.InfinityCat.CoherentNerve
import Canon.Lemmas.FactorizationHomology.Finitary
import Canon.Lemmas.FactorizationHomology.OpensEmbedding
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.FactorizationHomology.Surface

/-!
# The ∞-category of framed or oriented surfaces

The symmetric monoidal ∞-categories `Mfld₂^fr` and `Mfld₂^or` of framed and of oriented
surfaces with corners and their embeddings, in the form of simplicial sets over the nerve of
pointed finite sets.  The kind `s` of the surfaces is `true` for the framed surfaces and
`false` for the oriented ones.

## The operadic nerve of a topological category of embeddings

Let `C` be a category whose sets of morphisms are topological spaces, with continuous
composition `hC`, and let `U : C ⥤ Type u` give underlying sets and maps.  The morphisms of `C`
with injective underlying maps, a common target and pairwise disjoint images are the operations
of a topological coloured operad; when `C` has disjoint unions, this is the symmetric monoidal
structure of `C` given by disjoint union.

* `InfinityCat.OperadicNerve.Fam U hC`: the category of operators: its objects are the finite
  families of objects of `C`; a morphism `(X_i)_{i < k} ⟶ (Y_j)_{j < l}` is a map of pointed
  finite sets `α : ⟨k⟩ → ⟨l⟩` together with a morphism `X_i ⟶ Y_j` of `C` with injective
  underlying map for every `i` with `α i = j`, such that morphisms with the same target have
  disjoint images.  The morphisms form a topological space and composition is continuous.
* `InfinityCat.OperadicNerve U hC`: the homotopy coherent nerve of this topological category.
* `InfinityCat.OperadicNerve.proj U hC`: its map to the nerve of pointed finite sets.
* `InfinityCat.OperadicNerve.pt U hC M`: the vertex of the family with the one member `M`.

## Surfaces

* `FactorizationHomology.Surface.FramedEmbedding`,
  `FactorizationHomology.Surface.OrientedEmbedding`: the morphisms of the category of framed,
  respectively oriented, surfaces, with the compact-open topology.
* `FactorizationHomology.Surface.forget s`: the functor to sets.
* `FactorizationHomology.Surface.homOfLE`, `FactorizationHomology.Surface.ofRestrict`: the
  inclusions of open subsets.
* `FactorizationHomology.Mfld2Op s`: the symmetric monoidal ∞-category of surfaces, a pair:
  the homotopy coherent nerve of the topological category of finite families of surfaces, in
  which a morphism embeds the members of a family disjointly in the members of another, and
  its map to the nerve of pointed finite sets.
* `FactorizationHomology.Mfld2Op.ofNerve s`: the map from the nerve of the category of finite
  families of surfaces, which sends a chain of composable morphisms of families to a simplex.
* `FactorizationHomology.Mfld2Op.pt M`: the object that a surface is.
-/

universe u

open CategoryTheory

namespace InfinityCat

open Simplicial Topology

namespace OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]

/-- A finite family of objects of `C`: a natural number `k` together with objects
`X 0, …, X (k - 1)`.  The functor `U`, which gives the underlying sets and maps, and the
continuity `hC` of composition in `C` are recorded for the morphisms of families. -/
def Fam (_U : C ⥤ Type u)
    (_hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) : Type (u + 1) :=
  Σ k : ℕ, (Fin k → C)

variable {U : C ⥤ Type u}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

namespace Fam

/-- What a morphism of families does with the member `X i`: it is discarded (the left summand),
or it is sent into a member `Y j` by a morphism `X i ⟶ Y j` of `C`. -/
abbrev Component (X Y : Fam U hC) (i : Fin X.1) : Type u :=
  PUnit.{u + 1} ⊕ (Σ j : Fin Y.1, (X.2 i ⟶ Y.2 j))

/-- The composite of what a morphism of families does with a member `X i`, a component, with a
morphism of families `G`. -/
def compComponent {X Y Z : Fam U hC} {i : Fin X.1} (c : Component X Y i)
    (G : ∀ j : Fin Y.1, Component Y Z j) : Component X Z i :=
  Sum.elim (fun _ => Sum.inl PUnit.unit)
    (fun p => Sum.map id (Sigma.map id fun _ g => p.2 ≫ g) (G p.1)) c

theorem compComponent_eq_inr_iff {X Y Z : Fam U hC} {i : Fin X.1} (c : Component X Y i)
    (G : ∀ j : Fin Y.1, Component Y Z j) (m : Fin Z.1) (h : X.2 i ⟶ Z.2 m) :
    compComponent c G = Sum.inr ⟨m, h⟩ ↔
      ∃ (j : Fin Y.1) (f : X.2 i ⟶ Y.2 j) (g : Y.2 j ⟶ Z.2 m),
        c = Sum.inr ⟨j, f⟩ ∧ G j = Sum.inr ⟨m, g⟩ ∧ f ≫ g = h := by
  constructor
  · intro hc
    rcases c with c | ⟨j, f⟩
    · exact absurd hc (by simp [compComponent])
    · rcases hG : G j with c' | ⟨m', g⟩
      · simp [compComponent, hG] at hc
      · simp only [compComponent, Sum.elim_inr, hG, Sum.map_inr, Sigma.map, id_eq,
          Sum.inr.injEq] at hc
        obtain ⟨rfl, hh⟩ := Sigma.mk.inj hc
        exact ⟨j, f, g, rfl, hG, eq_of_heq hh⟩
  · rintro ⟨j, f, g, rfl, hG, rfl⟩
    simp [compComponent, hG, Sigma.map]

/-- The condition on the components `F i` for them to make a morphism of families: the
morphisms of `C` among them have injective underlying maps, and two of them with the same
target `Y j` and different sources have underlying maps with disjoint images. -/
def IsHom {X Y : Fam U hC} (F : ∀ i : Fin X.1, Component X Y i) : Prop :=
  (∀ (i : Fin X.1) (j : Fin Y.1) (f : X.2 i ⟶ Y.2 j), F i = Sum.inr ⟨j, f⟩ →
    Function.Injective (U.map f)) ∧
  ∀ (i i' : Fin X.1) (j : Fin Y.1) (f : X.2 i ⟶ Y.2 j) (f' : X.2 i' ⟶ Y.2 j), i ≠ i' →
    F i = Sum.inr ⟨j, f⟩ → F i' = Sum.inr ⟨j, f'⟩ →
      Disjoint (Set.range (U.map f)) (Set.range (U.map f'))

/-- A morphism of families from `(X_i)_{i < k}` to `(Y_j)_{j < l}`: for every `i`, either
nothing, or an index `j` and a morphism `X_i ⟶ Y_j` of `C` whose underlying map is injective,
such that two morphisms `X_i ⟶ Y_j` and `X_i' ⟶ Y_j` with `i ≠ i'` and the same target have
underlying maps with disjoint images.  So for each `j` the members `X_i` that are sent to `Y_j`
are embedded in `Y_j` with pairwise disjoint images. -/
def Hom (X Y : Fam U hC) : Type u :=
  {F : ∀ i : Fin X.1, Component X Y i // IsHom F}

/-- The index map of a morphism of families: the map of pointed finite sets that sends `i` to
the base point `none` when the member `X_i` is discarded and to `some j` when it is sent into
`Y_j`. -/
def Hom.index {X Y : Fam U hC} (F : Hom X Y) : Fin X.1 → Option (Fin Y.1) :=
  fun i => Sum.elim (fun _ => none) (fun p => some p.1) (F.1 i)

/-- The topology on the set of morphisms between two families: that of a subspace of the
product over `i` of the disjoint unions of a point and of the spaces of morphisms
`X_i ⟶ Y_j` of `C`. -/
instance instTopologicalSpaceHom (X Y : Fam U hC) : TopologicalSpace (Hom X Y) :=
  instTopologicalSpaceSubtype

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] in
theorem range_map_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Set.range (U.map (f ≫ g)) = U.map g '' Set.range (U.map f) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨U.map f x, ⟨x, rfl⟩, (U.map_comp_apply f g x).symm⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, U.map_comp_apply f g x⟩

/-- Keeping every member, by the identity of `C`, is a morphism of families. -/
theorem isHom_id (X : Fam U hC) :
    IsHom fun i : Fin X.1 => (Sum.inr ⟨i, 𝟙 _⟩ : Component X X i) := by
  refine ⟨fun i j f h => ?_, fun i i' j f f' hii' h h' => ?_⟩
  · obtain ⟨rfl, hf⟩ := Sigma.mk.inj (Sum.inr.inj h)
    obtain rfl := eq_of_heq hf
    intro x y hxy
    rwa [U.map_id_apply, U.map_id_apply] at hxy
  · have h1 := congrArg Sigma.fst (Sum.inr.inj h)
    have h2 := congrArg Sigma.fst (Sum.inr.inj h')
    exact absurd (h1.trans h2.symm) hii'

/-- The composites of the components of two morphisms of families make a morphism of
families. -/
theorem isHom_comp {X Y Z : Fam U hC} (F : Hom X Y) (G : Hom Y Z) :
    IsHom fun i : Fin X.1 => compComponent (F.1 i) G.1 := by
  refine ⟨fun i m h hi => ?_, fun i i' m h h' hii' hi hi' => ?_⟩
  · obtain ⟨j, f, g, hf, hg, rfl⟩ := (compComponent_eq_inr_iff _ _ _ _).1 hi
    intro x y hxy
    rw [U.map_comp_apply, U.map_comp_apply] at hxy
    exact F.2.1 i j f hf (G.2.1 j m g hg hxy)
  · obtain ⟨j, f, g, hf, hg, rfl⟩ := (compComponent_eq_inr_iff _ _ _ _).1 hi
    obtain ⟨j', f', g', hf', hg', rfl⟩ := (compComponent_eq_inr_iff _ _ _ _).1 hi'
    rw [range_map_comp, range_map_comp]
    by_cases hjj' : j = j'
    · subst hjj'
      obtain rfl : g = g' := by
        have := Sum.inr.inj (hg.symm.trans hg')
        exact eq_of_heq (Sigma.mk.inj this).2
      exact Set.disjoint_image_of_injective (G.2.1 j m g hg) (F.2.2 i i' j f f' hii' hf hf')
    · exact (G.2.2 j j' m g g' hjj' hg hg').mono (Set.image_subset_range _ _)
        (Set.image_subset_range _ _)

theorem compComponent_inr_id {X Y : Fam U hC} (F : ∀ j : Fin X.1, Component X Y j)
    (i : Fin X.1) : compComponent (Sum.inr ⟨i, 𝟙 _⟩ : Component X X i) F = F i := by
  rcases hF : F i with c | ⟨j, f⟩
  · simp [compComponent, hF]
  · simp [compComponent, hF, Sigma.map]

theorem compComponent_id {X Y : Fam U hC} {i : Fin X.1} (c : Component X Y i) :
    compComponent c (fun j : Fin Y.1 => (Sum.inr ⟨j, 𝟙 _⟩ : Component Y Y j)) = c := by
  rcases c with c | ⟨j, f⟩
  · rfl
  · simp [compComponent, Sigma.map]

theorem compComponent_assoc {W X Y Z : Fam U hC} {i : Fin W.1} (c : Component W X i)
    (G : ∀ j : Fin X.1, Component X Y j) (H : ∀ m : Fin Y.1, Component Y Z m) :
    compComponent (compComponent c G) H = compComponent c fun j => compComponent (G j) H := by
  rcases c with c | ⟨j, f⟩
  · rfl
  · rcases hG : G j with c | ⟨m, g⟩
    · simp [compComponent, hG]
    · rcases hH : H m with c | ⟨n, h⟩
      · simp [compComponent, hG, hH, Sigma.map]
      · simp [compComponent, hG, hH, Sigma.map]

/-- The category of finite families of objects of `C`.  The identity keeps every member, by
the identity of `C`; the composite of two morphisms discards the members that either of them
discards and composes the morphisms of `C` on the others. -/
instance instCategory : Category.{u} (Fam U hC) where
  Hom := Hom
  id X := ⟨fun i => Sum.inr ⟨i, 𝟙 _⟩, isHom_id X⟩
  comp F G := ⟨fun i => compComponent (F.1 i) G.1, isHom_comp F G⟩
  id_comp F := Subtype.ext <| funext fun i => compComponent_inr_id F.1 i
  comp_id F := Subtype.ext <| funext fun i => compComponent_id (F.1 i)
  assoc F G H := Subtype.ext <| funext fun i => compComponent_assoc (F.1 i) G.1 H.1

instance instTopologicalSpaceQuiverHom (X Y : Fam U hC) : TopologicalSpace (X ⟶ Y) :=
  instTopologicalSpaceHom X Y

theorem continuous_compComponent {X Y Z : Fam U hC} (i : Fin X.1) :
    Continuous fun p : Component X Y i × (∀ j : Fin Y.1, Component Y Z j) =>
      compComponent p.1 p.2 := by
  have h : Continuous fun p : (∀ j : Fin Y.1, Component Y Z j) × Component X Y i =>
      compComponent p.2 p.1 := by
    refine ProdSumDom.continuous_prod_sum continuous_const ?_
    refine ProdSumDom.continuous_prod_sigma fun j => ?_
    have h2 : Continuous fun q : (X.2 i ⟶ Y.2 j) × Component Y Z j =>
        (Sum.map id (Sigma.map id fun (m : Fin Z.1) (g : Y.2 j ⟶ Z.2 m) => q.1 ≫ g) q.2 :
          Component X Z i) := by
      refine ProdSumDom.continuous_prod_sum (continuous_inl.comp continuous_snd) ?_
      refine ProdSumDom.continuous_prod_sigma fun m => ?_
      exact continuous_inr.comp (continuous_sigmaMk.comp (hC _ _ _))
    exact h2.comp (continuous_snd.prodMk ((continuous_apply j).comp continuous_fst))
  exact h.comp continuous_swap

theorem continuous_comp_hom (X Y Z : Fam U hC) :
    Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2 := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  exact (continuous_compComponent i).comp
    (((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd))

theorem isLocallyConstant_hom_index (X Y : Fam U hC) :
    IsLocallyConstant fun F : Hom X Y => F.index := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro F
  have h : ∀ i : Fin X.1, ∀ᶠ G in 𝓝 F, Hom.index G i = Hom.index F i := fun i => by
    let _ : TopologicalSpace (Option (Fin Y.1)) := ⊥
    have : DiscreteTopology (Option (Fin Y.1)) := ⟨rfl⟩
    have hc : Continuous fun G : Hom X Y => Hom.index G i :=
      (Continuous.sumElim (f := fun _ : PUnit.{u + 1} => (none : Option (Fin Y.1)))
        (g := fun p : Σ j : Fin Y.1, (X.2 i ⟶ Y.2 j) => some p.1) continuous_const
        (continuous_sigma fun j =>
          (continuous_const : Continuous fun _ : (X.2 i ⟶ Y.2 j) =>
            (some j : Option (Fin Y.1))))).comp
          ((continuous_apply i).comp continuous_subtype_val)
    exact (IsLocallyConstant.iff_eventually_eq _).1
      ((IsLocallyConstant.iff_continuous _).2 hc) F
  filter_upwards [Filter.eventually_all.2 h] with G hG
  exact funext hG

/-- The category of finite families of objects of `C` is enriched in topological spaces: the
morphisms between two families form a space and composition is continuous. -/
instance instEnrichedOrdinaryCategory : EnrichedOrdinaryCategory TopCat.{u} (Fam U hC) where
  Hom X Y := TopCat.of (X ⟶ Y)
  id X := TopCat.ofHom ⟨fun _ => 𝟙 X, continuous_const⟩
  comp X Y Z := TopCat.ofHom ⟨fun p => p.1 ≫ p.2, continuous_comp_hom X Y Z⟩
  id_comp X Y := by ext f; exact Category.id_comp (f : X ⟶ Y)
  comp_id X Y := by ext f; exact Category.comp_id (f : X ⟶ Y)
  assoc W X Y Z := by ext f; exact Category.assoc (f.1 : W ⟶ X) f.2.1 f.2.2
  homEquiv {X Y} :=
    { toFun := fun f => TopCat.ofHom ⟨fun _ => f, continuous_const⟩
      invFun := fun g => g PUnit.unit
      left_inv := fun f => rfl
      right_inv := fun g => by ext; rfl }
  homEquiv_id X := rfl
  homEquiv_comp f g := rfl

/-- The simplicial category of finite families of objects of `C`: the simplicial set of
morphisms between two families is the singular simplicial set of their space of morphisms. -/
noncomputable instance instSimplicialCategory : SimplicialCategory (Fam U hC) :=
  TransportEnrichment.enrichedOrdinaryCategory (C := Fam U hC) TopCat.toSSet
    SingularUnit.unitHomEquiv (fun _ _ => rfl)

theorem homEquiv'_eq {X Y : Fam U hC} (f : X ⟶ Y) :
    SimplicialCategory.homEquiv' X Y f = TopCat.toSSetObj₀Equiv.symm f := by
  have hs : (Functor.LaxMonoidal.ε TopCat.toSSet).app _ PUnit.unit =
      TopCat.toSSetObj₀Equiv.symm PUnit.unit :=
    TopCat.toSSetObj₀Equiv.injective (Subsingleton.elim (α := PUnit) _ _)
  change (TopCat.toSSet.map (eHomEquiv TopCat f)).app _
    ((Functor.LaxMonoidal.ε TopCat.toSSet).app _ PUnit.unit) = _
  rw [hs]
  rfl

theorem homEquiv'_symm_eq {X Y : Fam U hC} (s : (SimplicialCategory.sHom X Y) _⦋0⦌) :
    (SimplicialCategory.homEquiv' X Y).symm s = TopCat.toSSetObj₀Equiv s :=
  (SimplicialCategory.homEquiv' X Y).symm_apply_eq.2
    (by rw [homEquiv'_eq, Equiv.symm_apply_apply])

/-- The index map of a composite is the composite of the index maps, as maps of pointed
sets. -/
theorem Hom.index_comp {X Y Z : Fam U hC} (F : X ⟶ Y) (G : Y ⟶ Z) (i : Fin X.1) :
    Hom.index (F ≫ G) i = (Hom.index F i).bind (Hom.index G) := by
  change Sum.elim (fun _ => none) (fun p => some p.1) (compComponent (F.1 i) G.1) =
    (Sum.elim (fun _ => none) (fun p => some p.1) (F.1 i)).bind (Hom.index G)
  rcases F.1 i with c | ⟨j, f⟩
  · rfl
  · change _ = Sum.elim (fun _ => none) (fun p => some p.1) (G.1 j)
    rcases hG : G.1 j with c | ⟨m, g⟩
    · simp [compComponent, hG]
    · simp [compComponent, hG, Sigma.map]

variable (U hC) in
/-- The functor from finite families of objects of `C` to pointed finite sets that sends a
family `(X_i)_{i < k}` to the pointed set `⟨k⟩` and a morphism to its index map. -/
def indexFunctor : Fam U hC ⥤ FinPtd.{u + 1} where
  obj X := FinPtd.of X.1
  map F := Hom.index F
  map_id _ := rfl
  map_comp F G := funext fun i => Hom.index_comp F G i

variable (U hC) in
theorem isConstantOnEdges_indexFunctor :
    CoherentNerve.IsConstantOnEdges (indexFunctor U hC) := by
  intro X Y e
  rw [homEquiv'_symm_eq, homEquiv'_symm_eq]
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  exact ((isLocallyConstant_hom_index X Y).comp_continuous
    (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y))
      (Opposite.op ⦋1⦌) e).continuous).apply_eq_of_preconnectedSpace _ _

variable (U hC) in
/-- The family with one member `M`. -/
abbrev singleObj (M : C) : Fam U hC :=
  ⟨1, fun _ => M⟩

end Fam

end OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  (U : C ⥤ Type u) (hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)

/-- The *operadic nerve* of a topological category `C` with underlying sets and maps `U`: the
homotopy coherent nerve of its topological category of operators `OperadicNerve.Fam U hC`,
whose objects are the finite families of objects of `C`.  A vertex is a finite family
`(X_i)_{i < k}`; an edge is a morphism of families, a map of pointed finite sets
`α : ⟨k⟩ → ⟨l⟩` with a morphism `X_i ⟶ Y_j` of `C` with injective underlying map for every `i`
with `α i = j`, morphisms with the same target having disjoint images; the simplices of higher
dimension carry the homotopies in the spaces of morphisms that make composition coherent. -/
noncomputable def OperadicNerve : SSet.{u + 1} :=
  SimplicialNerve (OperadicNerve.Fam U hC)

namespace OperadicNerve

/-- The structure map of the operadic nerve, which forgets the objects: the map to the nerve
of the category of pointed finite sets that sends a vertex `(X_i)_{i < k}` to the pointed set
`⟨k⟩` and the edge of a morphism of families to its index map.  On a simplex of higher
dimension it records the index maps of the morphisms between consecutive vertices; these do
not depend on the higher coherence data because the index map is locally constant on the
spaces of morphisms. -/
noncomputable def proj : OperadicNerve U hC ⟶ NFin.{u + 1} where
  app d := ↾fun S =>
    CoherentNerve.toNerveApp (Fam.isConstantOnEdges_indexFunctor U hC) d.unop.len S
  naturality d d' g := by
    ext S
    exact CoherentNerve.toNerveApp_naturality (Fam.isConstantOnEdges_indexFunctor U hC) g.unop S

variable {U hC} in
/-- The finite family of objects that a vertex of the operadic nerve stands for. -/
def family (S : (OperadicNerve U hC) _⦋0⦌) : Fam U hC :=
  S.obj ⟨⟨0⟩⟩

/-- The vertex of the operadic nerve given by the family with the one member `M`. -/
noncomputable def pt (M : C) : (OperadicNerve U hC) _⦋0⦌ :=
  (CoherentNerve.ofNerve (Fam U hC)).app _ (nerveEquiv.symm (Fam.singleObj U hC M))

/-- On a chain of composable morphisms of families, viewed as a simplex of the operadic nerve,
the structure map is the chain of their index maps. -/
theorem proj_ofNerve (d : SimplexCategoryᵒᵖ) (x : (nerve (Fam U hC)).obj d) :
    (proj U hC).app d ((CoherentNerve.ofNerve (Fam U hC)).app d x) =
      (show ComposableArrows (Fam U hC) d.unop.len from x) ⋙ Fam.indexFunctor U hC :=
  CoherentNerve.toNerveApp_ofOrderFunctor (Fam.isConstantOnEdges_indexFunctor U hC) _ _

/-- The vertex of a one-member family lies over the pointed set `⟨1⟩`. -/
theorem proj_pt (M : C) : (proj U hC).app _ (pt U hC M) = NFin.pt 1 := by
  refine (proj_ofNerve U hC _ _).trans ?_
  refine CategoryTheory.Functor.hext (fun _ => rfl) (fun i j h => heq_of_eq ?_)
  rfl

end OperadicNerve

end InfinityCat

open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology

namespace Surface

variable {s : Bool}

/-- The continuous map `e` between surfaces is an *embedding*: it is injective and a local
diffeomorphism, so it is a diffeomorphism of its source onto an open subset of its target, and
it sends interior points to interior points and boundary points to boundary points. -/
def IsEmbedding (M N : Surface.{u} s) (e : C(M, N)) : Prop :=
  Function.Injective e ∧ IsLocalDiffeomorph M.corners N.corners ∞ e

theorem isEmbedding_id (M : Surface.{u} s) : IsEmbedding M M (ContinuousMap.id M) :=
  ⟨Function.injective_id, (Diffeomorph.refl M.corners M ∞).isLocalDiffeomorph⟩

theorem IsEmbedding.comp {M N P : Surface.{u} s} {e : C(M, N)} {e' : C(N, P)}
    (h : IsEmbedding M N e) (h' : IsEmbedding N P e') : IsEmbedding M P (e'.comp e) :=
  ⟨h'.1.comp h.1, fun x => (h.2 x).comp P.corners P (h'.2 (e x))⟩

theorem IsEmbedding.mdifferentiableAt {M N : Surface.{u} s} {e : C(M, N)}
    (h : IsEmbedding M N e) (x : M) : MDifferentiableAt M.corners N.corners e x :=
  (h.2 x).mdifferentiableAt (by simp)

/-- An *oriented embedding* of oriented surfaces: an embedding that preserves the
orientations. -/
def OrientedEmbedding (M N : Surface.{u} false) : Type u :=
  {e : C(M, N) // IsEmbedding M N e ∧ M.orientation.Preserves N.orientation e}

/-- A *framed embedding* of framed surfaces: an embedding `e : M → N` together with a homotopy
from the framing of `M` pulled back from `N` along `e` to the framing of `M`.

A framing of `M` is given, in terms of the framing `φ` of `M`, by a continuous map `A` from `M`
to the group of invertible linear maps of the plane: it is `p ↦ φ p ∘ (A p)⁻¹`.  The framing
pulled back along `e` from the framing `ψ` of `N`, `p ↦ (dₚe)⁻¹ ∘ ψ (e p)`, is given by
`A p = (ψ (e p))⁻¹ ∘ dₚe ∘ φ p`, the matrix of the differential of `e` in the two framings, and
`φ` itself by `A p = 1`.  The homotopy is a continuous map `homotopy` from `M × [0, 1]` to
the invertible linear maps of the plane, which is this matrix at time `0` and is `1` at
time `1`. -/
def FramedEmbedding (M N : Surface.{u} true) : Type u :=
  {f : C(M, N) × C(M × unitInterval, (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ) //
    IsEmbedding M N f.1 ∧
      (∀ (p : M) (v : EuclideanSpace ℝ (Fin 2)), (f.2 (p, 0)).1 v =
        (N.framing (f.1 p)).symm (mfderiv M.corners N.corners f.1 p (M.framing p v))) ∧
      ∀ p : M, f.2 (p, 1) = 1}

namespace FramedEmbedding

variable {M N : Surface.{u} true}

/-- The underlying map of a framed embedding. -/
def toContinuousMap (f : FramedEmbedding M N) : C(M, N) :=
  f.1.1

/-- The homotopy of framings of a framed embedding, in terms of the framing of the source. -/
def homotopy (f : FramedEmbedding M N) :
    C(M × unitInterval, (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ) :=
  f.1.2

theorem isEmbedding (f : FramedEmbedding M N) : IsEmbedding M N f.toContinuousMap :=
  f.2.1

/-- At time `0` the homotopy of a framed embedding is the pulled back framing. -/
theorem homotopy_zero (f : FramedEmbedding M N) (p : M) (v : EuclideanSpace ℝ (Fin 2)) :
    (f.homotopy (p, 0)).1 v = (N.framing (f.toContinuousMap p)).symm
      (mfderiv M.corners N.corners f.toContinuousMap p (M.framing p v)) :=
  f.2.2.1 p v

/-- At time `1` the homotopy of a framed embedding is the framing of the source. -/
theorem homotopy_one (f : FramedEmbedding M N) (p : M) : f.homotopy (p, 1) = 1 :=
  f.2.2.2 p

theorem ext {f g : FramedEmbedding M N} (h₁ : f.toContinuousMap = g.toContinuousMap)
    (h₂ : f.homotopy = g.homotopy) : f = g :=
  Subtype.ext (Prod.ext h₁ h₂)

end FramedEmbedding

namespace OrientedEmbedding

/-- The identity of an oriented surface preserves the orientation. -/
theorem preserves_id (M : Surface.{u} false) :
    M.orientation.Preserves M.orientation (ContinuousMap.id M) :=
  fun x => Manifold.Orientation.preservesAt_id _ x

/-- The identity of an oriented surface. -/
def id (M : Surface.{u} false) : OrientedEmbedding M M :=
  ⟨ContinuousMap.id M, isEmbedding_id M, preserves_id M⟩

/-- The composite of two orientation preserving embeddings preserves the orientations. -/
theorem preserves_comp {M N P : Surface.{u} false} (f : OrientedEmbedding M N)
    (g : OrientedEmbedding N P) : M.orientation.Preserves P.orientation (g.1.comp f.1) :=
  fun x => (g.2.2 (f.1 x)).comp (f.2.2 x) (g.2.1.mdifferentiableAt _)
    (f.2.1.mdifferentiableAt x)

/-- The composite of two oriented embeddings. -/
def comp {M N P : Surface.{u} false} (f : OrientedEmbedding M N) (g : OrientedEmbedding N P) :
    OrientedEmbedding M P :=
  ⟨g.1.comp f.1, f.2.1.comp g.2.1, preserves_comp f g⟩

end OrientedEmbedding

namespace FramedEmbedding

/-- The framing of a surface is its own pull back along the identity. -/
theorem id_homotopy_zero (M : Surface.{u} true) (p : M) (v : EuclideanSpace ℝ (Fin 2)) :
    v = (M.framing p).symm
      (mfderiv M.corners M.corners (ContinuousMap.id M) p (M.framing p v)) := by
  change v = (M.framing p).symm
    (mfderiv M.corners M.corners (_root_.id : M → M) p (M.framing p v))
  rw [mfderiv_id]
  exact ((M.framing p).symm_apply_apply v).symm

/-- The identity of a framed surface, with the constant homotopy. -/
def id (M : Surface.{u} true) : FramedEmbedding M M :=
  ⟨(ContinuousMap.id M, ContinuousMap.const _ 1), isEmbedding_id M, id_homotopy_zero M,
    fun _ => rfl⟩

variable {M N P : Surface.{u} true}

/-- The homotopy of a composite of framed embeddings is continuous. -/
theorem continuous_comp_homotopy (f : FramedEmbedding M N) (g : FramedEmbedding N P) :
    Continuous fun x : M × unitInterval => g.homotopy (f.toContinuousMap x.1, x.2) * f.homotopy x :=
  (g.homotopy.continuous.comp
    ((f.toContinuousMap.continuous.comp continuous_fst).prodMk continuous_snd)).mul
    f.homotopy.continuous

/-- At time `0` the homotopy of a composite of framed embeddings is the framing pulled back
along the composite. -/
theorem comp_homotopy_zero (f : FramedEmbedding M N) (g : FramedEmbedding N P) (p : M)
    (v : EuclideanSpace ℝ (Fin 2)) :
    (g.homotopy (f.toContinuousMap p, 0) * f.homotopy (p, 0)).1 v =
      (P.framing (g.toContinuousMap (f.toContinuousMap p))).symm
        (mfderiv M.corners P.corners (g.toContinuousMap.comp f.toContinuousMap) p
          (M.framing p v)) := by
  change (g.homotopy (f.toContinuousMap p, 0)).1 ((f.homotopy (p, 0)).1 v) = _
  rw [f.homotopy_zero, g.homotopy_zero, LinearEquiv.apply_symm_apply]
  change _ = (P.framing _).symm (mfderiv M.corners P.corners
    (g.toContinuousMap ∘ f.toContinuousMap) p (M.framing p v))
  rw [mfderiv_comp p (g.isEmbedding.mdifferentiableAt _) (f.isEmbedding.mdifferentiableAt p)]
  rfl

/-- At time `1` the homotopy of a composite of framed embeddings is the framing of the
source. -/
theorem comp_homotopy_one (f : FramedEmbedding M N) (g : FramedEmbedding N P) (p : M) :
    g.homotopy (f.toContinuousMap p, 1) * f.homotopy (p, 1) = 1 := by
  rw [g.homotopy_one, f.homotopy_one, one_mul]

/-- The composite of two framed embeddings `(e₁, K₁)` and `(e₂, K₂)`: the composite `e₂ ∘ e₁`
with the homotopy `(p, t) ↦ K₂ (e₁ p, t) ∘ K₁ (p, t)`, the product in the group of invertible
linear maps of the plane of the homotopy of `e₂`, transported to the source along `e₁`, and of
the homotopy of `e₁`.  The product of two paths in a topological group is homotopic, with
fixed ends, to the path that runs through the first and then through the second, and it is
associative. -/
def comp (f : FramedEmbedding M N) (g : FramedEmbedding N P) : FramedEmbedding M P :=
  ⟨(g.toContinuousMap.comp f.toContinuousMap,
    ⟨fun x => g.homotopy (f.toContinuousMap x.1, x.2) * f.homotopy x,
      continuous_comp_homotopy f g⟩),
    f.isEmbedding.comp g.isEmbedding, comp_homotopy_zero f g, comp_homotopy_one f g⟩

theorem id_comp (f : FramedEmbedding M N) : (id M).comp f = f :=
  FramedEmbedding.ext rfl (ContinuousMap.ext fun x => mul_one (f.homotopy x))

theorem comp_id (f : FramedEmbedding M N) : f.comp (id N) = f :=
  FramedEmbedding.ext rfl (ContinuousMap.ext fun x => one_mul (f.homotopy x))

theorem comp_assoc {Q : Surface.{u} true} (f : FramedEmbedding M N) (g : FramedEmbedding N P)
    (h : FramedEmbedding P Q) : (f.comp g).comp h = f.comp (g.comp h) :=
  FramedEmbedding.ext rfl (ContinuousMap.ext fun x =>
    (mul_assoc (h.homotopy (g.toContinuousMap (f.toContinuousMap x.1), x.2))
      (g.homotopy (f.toContinuousMap x.1, x.2)) (f.homotopy x)).symm)

end FramedEmbedding

/-- The category of oriented surfaces and oriented embeddings. -/
@[instance_reducible]
def orientedCategory : Category.{u} (Surface.{u} false) where
  Hom := OrientedEmbedding
  id := OrientedEmbedding.id
  comp := OrientedEmbedding.comp

/-- The category of framed surfaces and framed embeddings. -/
@[instance_reducible]
def framedCategory : Category.{u} (Surface.{u} true) where
  Hom := FramedEmbedding
  id := FramedEmbedding.id
  comp := FramedEmbedding.comp
  id_comp := FramedEmbedding.id_comp
  comp_id := FramedEmbedding.comp_id
  assoc := FramedEmbedding.comp_assoc

/-- The category of surfaces with a tangential structure of the kind `s`: its morphisms are the
framed embeddings when `s` is `true` and the oriented embeddings when `s` is `false`. -/
instance instCategory : (s : Bool) → Category.{u} (Surface.{u} s)
  | true => framedCategory
  | false => orientedCategory

/-- The underlying continuous map of a morphism of surfaces. -/
def Hom.toContinuousMap : {s : Bool} → {M N : Surface.{u} s} → (M ⟶ N) → C(M, N)
  | true, _, _, f => FramedEmbedding.toContinuousMap f
  | false, _, _, f => Subtype.val (p := fun e => IsEmbedding _ _ e ∧ _) f

/-- The space of framed embeddings: a subspace of the product of the space of continuous maps
`M → N` with the compact-open topology and of the space of continuous maps from `M × [0, 1]`
to the invertible linear maps of the plane with the compact-open topology. -/
instance FramedEmbedding.instTopologicalSpace (M N : Surface.{u} true) :
    TopologicalSpace (FramedEmbedding M N) :=
  instTopologicalSpaceSubtype

/-- The space of oriented embeddings: a subspace of the space of continuous maps `M → N` with
the compact-open topology. -/
instance OrientedEmbedding.instTopologicalSpace (M N : Surface.{u} false) :
    TopologicalSpace (OrientedEmbedding M N) :=
  instTopologicalSpaceSubtype

/-- The topology on the set of morphisms between two surfaces: the compact-open topology on
the embeddings and, for framed surfaces, on the homotopies of framings. -/
instance instTopologicalSpaceHom : (s : Bool) → (M N : Surface.{u} s) →
    TopologicalSpace (M ⟶ N)
  | true, M, N => FramedEmbedding.instTopologicalSpace M N
  | false, M, N => OrientedEmbedding.instTopologicalSpace M N


namespace FramedEmbedding

theorem continuous_toContinuousMap (M N : Surface.{u} true) :
    Continuous fun f : FramedEmbedding M N => f.toContinuousMap :=
  continuous_fst.comp continuous_subtype_val

theorem continuous_homotopy (M N : Surface.{u} true) :
    Continuous fun f : FramedEmbedding M N => f.homotopy :=
  continuous_snd.comp continuous_subtype_val

/-- Composition of framed embeddings is continuous. -/
theorem continuous_comp (M N P : Surface.{u} true) :
    Continuous fun p : FramedEmbedding M N × FramedEmbedding N P => p.1.comp p.2 := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · exact ContinuousMap.continuous_comp'.comp
      (((continuous_toContinuousMap M N).comp continuous_fst).prodMk
        ((continuous_toContinuousMap N P).comp continuous_snd))
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h₁ : Continuous fun q : (FramedEmbedding M N × FramedEmbedding N P) × (M × unitInterval) =>
        q.1.1.toContinuousMap q.2.1 :=
      continuous_eval.comp
        (((continuous_toContinuousMap M N).comp (continuous_fst.comp continuous_fst)).prodMk
          (continuous_fst.comp continuous_snd))
    have h₂ : Continuous fun q : (FramedEmbedding M N × FramedEmbedding N P) × (M × unitInterval) =>
        q.1.2.homotopy (q.1.1.toContinuousMap q.2.1, q.2.2) :=
      continuous_eval.comp
        (((continuous_homotopy N P).comp (continuous_snd.comp continuous_fst)).prodMk
          (h₁.prodMk (continuous_snd.comp continuous_snd)))
    have h₃ : Continuous fun q : (FramedEmbedding M N × FramedEmbedding N P) × (M × unitInterval) =>
        q.1.1.homotopy q.2 :=
      continuous_eval.comp
        (((continuous_homotopy M N).comp (continuous_fst.comp continuous_fst)).prodMk
          continuous_snd)
    exact h₂.mul h₃

end FramedEmbedding

theorem Hom.toContinuousMap_id : {s : Bool} → (M : Surface.{u} s) →
    Hom.toContinuousMap (𝟙 M) = ContinuousMap.id M
  | true, _ => rfl
  | false, _ => rfl

theorem Hom.toContinuousMap_comp : {s : Bool} → {M N P : Surface.{u} s} →
    (f : M ⟶ N) → (g : N ⟶ P) →
    Hom.toContinuousMap (f ≫ g) = (Hom.toContinuousMap g).comp (Hom.toContinuousMap f)
  | true, _, _, _, _, _ => rfl
  | false, _, _, _, _, _ => rfl

/-- The underlying map of a morphism of surfaces is an embedding. -/
theorem Hom.isEmbedding : {s : Bool} → {M N : Surface.{u} s} → (f : M ⟶ N) →
    IsEmbedding M N (Hom.toContinuousMap f)
  | true, _, _, f => FramedEmbedding.isEmbedding f
  | false, _, _, f => (Subtype.property (p := fun e => IsEmbedding _ _ e ∧ _) f).1

/-- The functor that sends a surface to its set of points and a morphism of surfaces to its
underlying map. -/
def forget (s : Bool) : Surface.{u} s ⥤ Type u where
  obj M := M
  map f := TypeCat.ofHom (Hom.toContinuousMap f)
  map_id M := by rw [Hom.toContinuousMap_id]; rfl
  map_comp f g := by rw [Hom.toContinuousMap_comp]; rfl

/-- Composition of morphisms of surfaces is continuous. -/
theorem continuous_comp : (s : Bool) → (M N P : Surface.{u} s) →
    Continuous fun p : (M ⟶ N) × (N ⟶ P) => p.1 ≫ p.2
  | true, M, N, P => FramedEmbedding.continuous_comp M N P
  | false, _, _, _ => Continuous.subtype_mk (ContinuousMap.continuous_comp'.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))) _

/-- A morphism of surfaces is *strict* when it preserves the tangential structures on the nose:
every oriented embedding is strict, and a framed embedding is strict when its homotopy is
constant, so that its differential carries the framing of the source to the framing of the
target. -/
def Hom.IsStrict : {s : Bool} → {M N : Surface.{u} s} → (M ⟶ N) → Prop
  | true, _, _, f => ∀ x, FramedEmbedding.homotopy f x = 1
  | false, _, _, _ => True

/-- The framing of an open subset of a framed surface is its own pull back along the inclusion
into a larger open subset. -/
theorem FramedEmbedding.ofLE_homotopy_zero (M : Surface.{u} true)
    {U V : TopologicalSpace.Opens M} (h : U ≤ V) (p : U) (v : EuclideanSpace ℝ (Fin 2)) :
    v = (M.framing (p : M)).symm (mfderiv M.corners M.corners
      (TopologicalSpace.Opens.inclusion h : U → V) p (M.framing (p : M) v)) := by
  rw [mfderiv_opens_inclusion]
  exact ((M.framing (p : M)).symm_apply_apply v).symm

/-- The inclusion of an open subset of a framed surface into a larger open subset, with the
constant homotopy. -/
def FramedEmbedding.ofLE (M : Surface.{u} true) {U V : TopologicalSpace.Opens M} (h : U ≤ V) :
    FramedEmbedding (M.restrict U) (M.restrict V) :=
  ⟨(⟨TopologicalSpace.Opens.inclusion h, continuous_inclusion h⟩, ContinuousMap.const _ 1),
    ⟨Set.inclusion_injective h, isLocalDiffeomorph_opens_inclusion (I := M.corners) h⟩,
    FramedEmbedding.ofLE_homotopy_zero M h, fun _ => rfl⟩

/-- The framing of an open subset of a framed surface is its own pull back along the inclusion
into the surface. -/
theorem FramedEmbedding.ofOpens_homotopy_zero (M : Surface.{u} true)
    (U : TopologicalSpace.Opens M) (p : U) (v : EuclideanSpace ℝ (Fin 2)) :
    v = (M.framing (p : M)).symm (mfderiv M.corners M.corners
      (Subtype.val : U → M) p (M.framing (p : M) v)) := by
  rw [Manifold.mfderiv_opens_subtype_val]
  exact ((M.framing (p : M)).symm_apply_apply v).symm

/-- The inclusion of an open subset of a framed surface into the surface, with the constant
homotopy. -/
def FramedEmbedding.ofOpens (M : Surface.{u} true) (U : TopologicalSpace.Opens M) :
    FramedEmbedding (M.restrict U) M :=
  ⟨(⟨Subtype.val, continuous_subtype_val⟩, ContinuousMap.const _ 1),
    ⟨Subtype.val_injective, isLocalDiffeomorph_opens_val (I := M.corners) U⟩,
    FramedEmbedding.ofOpens_homotopy_zero M U, fun _ => rfl⟩

/-- The inclusion of an open subset of an oriented surface into a larger open subset preserves
the orientations. -/
theorem OrientedEmbedding.preserves_ofLE (M : Surface.{u} false)
    {U V : TopologicalSpace.Opens M} (h : U ≤ V) :
    (M.restrict U).orientation.Preserves (M.restrict V).orientation
      (TopologicalSpace.Opens.inclusion h) :=
  preserves_opens_inclusion M.orientation h

/-- The inclusion of an open subset of an oriented surface into the surface preserves the
orientations. -/
theorem OrientedEmbedding.preserves_ofOpens (M : Surface.{u} false)
    (U : TopologicalSpace.Opens M) :
    (M.restrict U).orientation.Preserves M.orientation (Subtype.val : U → M) :=
  M.orientation.restrictOpens_preserves U

/-- The inclusion of an open subset of an oriented surface into a larger open subset. -/
def OrientedEmbedding.ofLE (M : Surface.{u} false) {U V : TopologicalSpace.Opens M} (h : U ≤ V) :
    OrientedEmbedding (M.restrict U) (M.restrict V) :=
  ⟨⟨TopologicalSpace.Opens.inclusion h, continuous_inclusion h⟩,
    ⟨Set.inclusion_injective h, isLocalDiffeomorph_opens_inclusion (I := M.corners) h⟩,
    OrientedEmbedding.preserves_ofLE M h⟩

/-- The inclusion of an open subset of an oriented surface into the surface. -/
def OrientedEmbedding.ofOpens (M : Surface.{u} false) (U : TopologicalSpace.Opens M) :
    OrientedEmbedding (M.restrict U) M :=
  ⟨⟨Subtype.val, continuous_subtype_val⟩,
    ⟨Subtype.val_injective, isLocalDiffeomorph_opens_val (I := M.corners) U⟩,
    OrientedEmbedding.preserves_ofOpens M U⟩

/-- The inclusion of an open subset of a surface into a larger open subset, as a morphism of
surfaces; for framed surfaces the homotopy is constant. -/
def homOfLE : {s : Bool} → (M : Surface.{u} s) → {U V : TopologicalSpace.Opens M} →
    U ≤ V → (M.restrict U ⟶ M.restrict V)
  | true, M, _, _, h => FramedEmbedding.ofLE M h
  | false, M, _, _, h => OrientedEmbedding.ofLE M h

/-- The inclusion of an open subset of a surface into the surface, as a morphism of surfaces;
for framed surfaces the homotopy is constant. -/
def ofRestrict : {s : Bool} → (M : Surface.{u} s) → (U : TopologicalSpace.Opens M) →
    (M.restrict U ⟶ M)
  | true, M, U => FramedEmbedding.ofOpens M U
  | false, M, U => OrientedEmbedding.ofOpens M U

theorem toContinuousMap_homOfLE : {s : Bool} → (M : Surface.{u} s) →
    {U V : TopologicalSpace.Opens M} → (h : U ≤ V) → (x : U) →
    Hom.toContinuousMap (M.homOfLE h) x = TopologicalSpace.Opens.inclusion h x
  | true, _, _, _, _, _ => rfl
  | false, _, _, _, _, _ => rfl

theorem toContinuousMap_ofRestrict : {s : Bool} → (M : Surface.{u} s) →
    (U : TopologicalSpace.Opens M) → (x : U) → Hom.toContinuousMap (M.ofRestrict U) x = (x : M)
  | true, _, _, _ => rfl
  | false, _, _, _ => rfl

theorem isStrict_homOfLE : {s : Bool} → (M : Surface.{u} s) →
    {U V : TopologicalSpace.Opens M} → (h : U ≤ V) → Hom.IsStrict (M.homOfLE h)
  | true, _, _, _, _ => fun _ => rfl
  | false, _, _, _, _ => trivial

theorem isStrict_ofRestrict : {s : Bool} → (M : Surface.{u} s) →
    (U : TopologicalSpace.Opens M) → Hom.IsStrict (M.ofRestrict U)
  | true, _, _ => fun _ => rfl
  | false, _, _ => trivial

theorem homOfLE_refl : {s : Bool} → (M : Surface.{u} s) →
    (U : TopologicalSpace.Opens M) → M.homOfLE (le_refl U) = 𝟙 (M.restrict U)
  | true, _, _ => FramedEmbedding.ext rfl rfl
  | false, _, _ => rfl

theorem homOfLE_comp : {s : Bool} → (M : Surface.{u} s) →
    {U V W : TopologicalSpace.Opens M} → (h : U ≤ V) → (h' : V ≤ W) →
    M.homOfLE h ≫ M.homOfLE h' = M.homOfLE (h.trans h')
  | true, _, _, _, _, _, _ =>
    FramedEmbedding.ext rfl (ContinuousMap.ext fun _ => one_mul _)
  | false, _, _, _, _, _, _ => rfl

theorem homOfLE_ofRestrict : {s : Bool} → (M : Surface.{u} s) →
    {U V : TopologicalSpace.Opens M} → (h : U ≤ V) →
    M.homOfLE h ≫ M.ofRestrict V = M.ofRestrict U
  | true, _, _, _, _ =>
    FramedEmbedding.ext rfl (ContinuousMap.ext fun _ => one_mul _)
  | false, _, _, _, _ => rfl

end Surface

open Simplicial

/-- The symmetric monoidal ∞-category `Mfld₂^s` of surfaces with corners that carry a framing
(`s` is `true`: `Mfld₂^fr`) or an orientation (`s` is `false`: `Mfld₂^or`), with disjoint
union as tensor product: a simplicial set together with its map to the nerve of pointed
finite sets.

The simplicial set is the homotopy coherent nerve of the topological category of finite
families of surfaces.  A vertex is a finite family `(M_i)_{i < k}` of surfaces, which stands
for their disjoint union.  An edge from `(M_i)_{i < k}` to `(N_j)_{j < l}` is a map of pointed
finite sets `α : ⟨k⟩ → ⟨l⟩` together with a framed, respectively oriented, embedding
`M_i → N_j` for every `i` with `α i = j`, such that the embeddings into the same `N_j` have
disjoint images.  The spaces of embeddings carry the compact-open topology, and the simplices
of higher dimension record paths of embeddings (isotopies), homotopies between those, and so
on.

The map sends a family `(M_i)_{i < k}` to the pointed set `⟨k⟩` and an edge to its map `α`.
So the objects over `⟨1⟩` are the surfaces, the edges between them over the identity are the
framed, respectively oriented, embeddings, and the edges over the map `⟨2⟩ → ⟨1⟩` that sends
both points to the point are the pairs of embeddings `M₁ → N`, `M₂ → N` with disjoint images:
the embeddings of the disjoint union of `M₁` and `M₂` in `N`.

See more: bzbj-integrating-quantum-groups p.16; lurie-ha p.165 ; lurie-ha p.169
Convention: the symmetric monoidal (∞,1)-category is given, as in Lurie's Higher Algebra, by the homotopy coherent nerve of its topological category of operators with the map to the nerve of pointed finite sets; a framed embedding carries a homotopy from the pulled back framing to that of its source. -/
def Mfld2Op (s : Bool) : Σ X : SSet.{u + 1}, (X ⟶ InfinityCat.NFin.{u + 1}) :=
  ⟨InfinityCat.OperadicNerve (Surface.forget.{u} s) (Surface.continuous_comp.{u} s),
    InfinityCat.OperadicNerve.proj (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)⟩

namespace Mfld2Op

/-- The map to `Mfld2Op s` from the nerve of the category of finite families of surfaces, in
which a morphism of families embeds the members of a family disjointly in the members of
another: it sends a family to its vertex, a morphism of families to its edge, and a chain of
composable morphisms of families to the simplex whose homotopies are constant.

See more: standard textbooks -/
def ofNerve (s : Bool) :
    nerve (InfinityCat.OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)) ⟶
      (Mfld2Op.{u} s).1 :=
  CoherentNerve.ofNerve _

/-- On a chain of composable morphisms of families of surfaces the structure map is the chain
of their maps of pointed finite sets. -/
theorem proj_ofNerve (s : Bool) (d : SimplexCategoryᵒᵖ)
    (x : (nerve (InfinityCat.OperadicNerve.Fam (Surface.forget.{u} s)
      (Surface.continuous_comp.{u} s))).obj d) :
    (Mfld2Op.{u} s).2.app d ((ofNerve s).app d x) =
      (show ComposableArrows (InfinityCat.OperadicNerve.Fam (Surface.forget.{u} s)
        (Surface.continuous_comp.{u} s)) d.unop.len from x) ⋙
          InfinityCat.OperadicNerve.Fam.indexFunctor _ _ :=
  InfinityCat.OperadicNerve.proj_ofNerve _ _ d x

/-- The object of `Mfld2Op s` that a surface `M` is: the vertex given by the family whose one
member is `M`.  It lies over the pointed set `⟨1⟩`.

See more: standard textbooks -/
def pt {s : Bool} (M : Surface.{u} s) : (Mfld2Op.{u} s).1 _⦋0⦌ :=
  InfinityCat.OperadicNerve.pt _ _ M

/-- The vertex of a surface lies over the pointed set `⟨1⟩`. -/
theorem proj_pt {s : Bool} (M : Surface.{u} s) :
    (Mfld2Op.{u} s).2.app _ (pt M) = InfinityCat.NFin.pt 1 :=
  InfinityCat.OperadicNerve.proj_pt _ _ M

end Mfld2Op

end FactorizationHomology
