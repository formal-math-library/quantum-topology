/-
Operadic nerves along functors that keep embeddings disjoint.
-/
import Canon.FactorizationHomology.SurfaceOperad
import Canon.Lemmas.InfinityCat.CoherentNerveMap
import Canon.Lemmas.InfinityCat.OperadicNerveMember

/-!
# Operadic nerves along functors that keep embeddings disjoint

`InfinityCat.OperadicNerve.nerveMap` asks for a functor under which the underlying sets are
carried to themselves.  It is enough that the functor carries morphisms with injective underlying
maps to morphisms of this kind, and pairs with disjoint images to pairs with disjoint images: it
then acts on finite families member by member.

## Main definitions and results

* `ChainFactorization.KeepsDisjoint`: the condition on the functor.
* `ChainFactorization.familyFunctor`: the functor that it gives on finite families.
* `ChainFactorization.operadicNerveMap`: the map of operadic nerves, with
  `operadicNerveMap_comp_proj`: it lies over the nerve of pointed finite sets.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace ChainFactorization

variable {C : Type (u + 1)} [Category.{u} C]
  {C' : Type (u + 1)} [Category.{u} C']

/-- The functor `G` keeps disjointness: it sends morphisms with injective underlying maps to
morphisms with injective underlying maps, and two such morphisms into one object with disjoint
images to morphisms with disjoint images. -/
def KeepsDisjoint (U : C ⥤ Type u) (U' : C' ⥤ Type u) (G : C ⥤ C') : Prop :=
  (∀ {X Y : C} (f : X ⟶ Y), Function.Injective (U.map f) → Function.Injective (U'.map (G.map f))) ∧
    ∀ {X X' Y : C} (f : X ⟶ Y) (g : X' ⟶ Y),
      Disjoint (Set.range (U.map f)) (Set.range (U.map g)) →
        Disjoint (Set.range (U'.map (G.map f))) (Set.range (U'.map (G.map g)))

variable [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {U' : C' ⥤ Type u} {hC' : ∀ X Y Z : C', Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {G : C ⥤ C'}

/-- The family of the images of the members of a family. -/
def familyObj (G : C ⥤ C') (X : Fam U hC) : Fam U' hC' :=
  ⟨X.1, fun i => G.obj (X.2 i)⟩

/-- The image under a functor of what a morphism of families does with one member. -/
def componentMap (G : C ⥤ C') {X Y : Fam U hC} {i : Fin X.1} (c : Fam.Component X Y i) :
    Fam.Component (familyObj (U' := U') (hC' := hC') G X) (familyObj G Y) i :=
  Sum.map id (Sigma.map id fun _ f => G.map f) c

theorem exists_of_componentMap_eq_inr {X Y : Fam U hC} {i : Fin X.1} {c : Fam.Component X Y i}
    {j : Fin Y.1} {g : G.obj (X.2 i) ⟶ G.obj (Y.2 j)}
    (h : componentMap (U' := U') (hC' := hC') G c = Sum.inr ⟨j, g⟩) :
    ∃ f : X.2 i ⟶ Y.2 j, c = Sum.inr ⟨j, f⟩ ∧ G.map f = g := by
  rcases c with c | ⟨j', f⟩
  · exact absurd h Sum.inl_ne_inr
  · obtain ⟨rfl, hg⟩ := Sigma.mk.inj (Sum.inr.inj h)
    exact ⟨f, rfl, eq_of_heq hg⟩

/-- The functor on finite families given by a functor that keeps disjointness. -/
def familyFunctor (hG : KeepsDisjoint U U' G) : Fam U hC ⥤ Fam U' hC' where
  obj := familyObj G
  map {X Y} F := ⟨fun i => componentMap G (F.1 i),
    fun i j g h => by
      obtain ⟨f, hf, rfl⟩ := exists_of_componentMap_eq_inr h
      exact hG.1 f (F.2.1 i j f hf),
    fun i i' j g g' hii' h h' => by
      obtain ⟨f, hf, rfl⟩ := exists_of_componentMap_eq_inr h
      obtain ⟨f', hf', rfl⟩ := exists_of_componentMap_eq_inr h'
      exact hG.2 f f' (F.2.2 i i' j f f' hii' hf hf')⟩
  map_id X := Subtype.ext <| funext fun i => congrArg
    (fun g => (Sum.inr ⟨i, g⟩ : Fam.Component (familyObj (U' := U') (hC' := hC') G X)
      (familyObj G X) i)) (G.map_id (X.2 i))
  map_comp {X Y Z} F H := Subtype.ext <| funext fun i => by
    change componentMap G (Fam.compComponent (F.1 i) H.1) =
      Fam.compComponent (componentMap G (F.1 i)) fun j => componentMap G (H.1 j)
    rcases F.1 i with c | ⟨j, f⟩
    · rfl
    · rcases hH : H.1 j with c | ⟨m, g⟩
      · rw [Fam.compComponent_inr_of_eq_inl f hH]
        exact (Fam.compComponent_inr_of_eq_inl _ (congrArg (componentMap G) hH)).symm
      · rw [Fam.compComponent_inr_of_eq_inr f hH]
        refine Eq.trans ?_
          (Fam.compComponent_inr_of_eq_inr _ (congrArg (componentMap G) hH)).symm
        exact congrArg (fun g' => (Sum.inr ⟨m, g'⟩ : Fam.Component
          (familyObj (U' := U') (hC' := hC') G X) (familyObj G Z) i)) (G.map_comp f g)

variable (hG : KeepsDisjoint U U' G) (hcont : ∀ X Y : C, Continuous fun f : X ⟶ Y => G.map f)

include hcont in
theorem continuous_familyFunctor_map (X Y : Fam U hC) :
    Continuous fun F : X ⟶ Y => (familyFunctor (hC' := hC') hG).map F := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  refine Continuous.comp ?_ ((continuous_apply i).comp continuous_subtype_val)
  exact continuous_id.sumMap (Continuous.sigma_map fun j => hcont _ _)

/-- The simplicial functor on finite families. -/
def familyEnrichedFunctor : EnrichedFunctor SSet.{u} (Fam U hC) (Fam U' hC') where
  obj := familyObj G
  map X Y := TopCat.toSSet.map (TopCat.ofHom ⟨fun F => (familyFunctor hG).map F,
    continuous_familyFunctor_map hG hcont X Y⟩)
  map_id X := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map f) ?_
    ext
    exact (familyFunctor hG).map_id X
  map_comp X Y Z := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map f) ?_
    ext p
    exact (familyFunctor hG).map_comp p.1 p.2

/-- The map of operadic nerves given by a continuous functor that keeps disjointness. -/
def operadicNerveMap : OperadicNerve U hC ⟶ OperadicNerve U' hC' :=
  CoherentNerve.mapOfEnriched (familyEnrichedFunctor hG hcont)

theorem index_familyFunctor_map {X Y : Fam U hC} (F : X ⟶ Y) :
    Fam.Hom.index ((familyFunctor (hC' := hC') hG).map F) = Fam.Hom.index F := by
  funext i
  change Sum.elim (fun _ => none) (fun p => some p.1)
      (componentMap (U' := U') (hC' := hC') G (F.1 i)) =
    Sum.elim (fun _ => none) (fun p => some p.1) (F.1 i)
  rcases F.1 i with c | ⟨j, f⟩ <;> rfl

theorem underlying_familyEnrichedFunctor_map {X Y : Fam U hC} (F : X ⟶ Y) :
    (CoherentNerve.underlying (familyEnrichedFunctor (hC' := hC') hG hcont)).map F =
      (familyFunctor hG).map F := by
  rw [CoherentNerve.underlying_map, OperadicNerve.Fam.homEquiv'_eq]
  exact (OperadicNerve.Fam.homEquiv'_symm_eq _).trans rfl

/-- The map of operadic nerves lies over the nerve of pointed finite sets. -/
theorem operadicNerveMap_comp_proj :
    operadicNerveMap (hC' := hC') hG hcont ≫ OperadicNerve.proj U' hC' =
      OperadicNerve.proj U hC := by
  ext d T
  change CoherentNerve.toNerveApp (Fam.isConstantOnEdges_indexFunctor U' hC') d.unop.len
    (EnrichedFunctor.comp SSet T (familyEnrichedFunctor hG hcont)) =
      CoherentNerve.toNerveApp (Fam.isConstantOnEdges_indexFunctor U hC) d.unop.len T
  unfold CoherentNerve.toNerveApp
  refine congrArg (CoherentNerve.up d.unop.len ⋙ ·)
    (CategoryTheory.Functor.hext (fun _ => rfl) fun i j h => heq_of_eq ?_)
  refine (congrArg (Fam.indexFunctor U' hC').map
    ((CoherentNerve.underlying_comp_map T (familyEnrichedFunctor hG hcont) _).trans
      (underlying_familyEnrichedFunctor_map hG hcont _))).trans ?_
  exact index_familyFunctor_map hG _

end ChainFactorization
