import Canon.Bridge.Proofs.FactorizationHomology.Finality.HomFibre
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.CoherentBottomMap
import Canon.Lemmas.InfinityCat.CoherentNerveMap
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.OperadicNerveFibreOver
import Canon.Lemmas.InfinityCat.SingularKan

/-!
# The underlying ∞-category of an operadic nerve

A simplicial functor which is injective on objects and on simplices of mapping objects gives an
injective map of coherent nerves, whose image consists of the simplices with objects and values in
its image.  For a topological category `C` all whose morphisms have injective underlying maps this
applies to `M ↦ (M)`, and identifies the coherent nerve of `C` with the underlying ∞-category of
its operadic nerve.

## Main definitions

* `InfinityCat.OperadicNerve.Objects`: the category `C` with its enrichments.

## Main results

* `CoherentNerve.mapOfEnriched_app_injective`, `CoherentNerve.exists_mapOfEnriched_eq`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite SimplicialCategory

universe w v u

noncomputable section

namespace CoherentNerve

open SSet.coneSlice (value castHom castHom_heq simplex_ext)
open CategoryTheory.SimplicialNerve.HornFilling (pt)

variable {C : Type w} [Category.{v} C] [SimplicialCategory C]
  {D : Type w} [Category.{v} D] [SimplicialCategory D] (F : EnrichedFunctor SSet.{v} C D)
  {m : SimplexCategoryᵒᵖ}

theorem enriched_map_heq_cancel (hmap : ∀ X Y L, Function.Injective ((F.map X Y).app L))
    {X X' Y Y' : C} (eX : X = X') (eY : Y = Y') {L : SimplexCategoryᵒᵖ}
    {f : (sHom X Y).obj L} {f' : (sHom X' Y').obj L}
    (h : (F.map X Y).app L f ≍ (F.map X' Y').app L f') : f ≍ f' := by
  subst eX eY
  exact heq_of_eq (hmap _ _ _ (eq_of_heq h))

variable (hobj : Function.Injective F.obj) (hmap : ∀ X Y L, Function.Injective ((F.map X Y).app L))

include hobj hmap in
/-- A simplicial functor that is injective on objects and on simplices gives an injective map of
coherent nerves. -/
theorem mapOfEnriched_app_injective (m : SimplexCategoryᵒᵖ) :
    Function.Injective ((mapOfEnriched F).app m) := by
  intro σ τ h
  have ho : ∀ a, σ.obj (pt a) = τ.obj (pt a) := fun a ↦
    hobj (congrArg (fun z : (SimplicialNerve D).obj m ↦ z.obj (pt a)) h)
  refine simplex_ext ho fun a b L p ↦ enriched_map_heq_cancel F hmap (ho a) (ho b) ?_
  exact congr_arg_heq (fun z : (SimplicialNerve D).obj m ↦ value z p) h

include hmap in
/-- A simplex with objects and values in the image of a simplicial functor comes from one. -/
theorem exists_mapOfEnriched_eq (τ : (SimplicialNerve D).obj m)
    (M : Fin (m.unop.len + 1) → C) (hM : ∀ a, F.obj (M a) = τ.obj (pt a))
    (hval : ∀ a b L (p : SimplicialNerve.HornFilling.Chain.{v} a b L),
      ∃ f, (F.map (M a) (M b)).app L f = castHom (hM a).symm (hM b).symm (value τ p)) :
    ∃ σ, (mapOfEnriched F).app m σ = τ := by
  choose f hf using hval
  refine ⟨(show Diagram fun a : ULift.{v} (Fin (m.unop.len + 1)) ↦ M a.down from
    { app := fun a b L p ↦ f a.down b.down L p
      app_map := fun a b L L' u p ↦ hmap _ _ _ <| by
        rw [hf, NatTrans.naturality_apply (F.map _ _) u, hf, SSet.coneSlice.map_castHom]
        exact congrArg (castHom _ _) (NatTrans.naturality_apply (τ.map _ _) u p)
      app_id := fun a L ↦ hmap _ _ _ <| by
        rw [hf, enriched_map_sId]
        refine eq_of_heq ((castHom_heq _ _ _).trans ?_)
        exact (heq_of_eq (SSet.coneSlice.value_self τ _)).trans
          (SSet.coneSlice.sId_heq (hM a.down).symm)
      app_comp := fun a c b L p q ↦ hmap _ _ _ <| by
        rw [hf, enriched_map_sComp, hf, hf]
        have key : ∀ {X X' Y Y' Z Z' : D} (eX : X = X') (eY : Y = Y') (eZ : Z = Z')
            (g : (sHom X Y).obj L) (g' : (sHom Y Z).obj L),
            sComp (castHom eX eY g) (castHom eY eZ g') = castHom eX eZ (sComp g g') := by
          intro X X' Y Y' Z Z' eX eY eZ g g'
          subst eX eY eZ
          rfl
        rw [key]
        exact congrArg (castHom _ _) (SSet.coneSlice.value_concat τ p q) }).toFunctor, ?_⟩
  exact simplex_ext (fun a ↦ hM a) fun a b L p ↦
    (heq_of_eq (hf a b L p)).trans (castHom_heq _ _ _)

end CoherentNerve

namespace InfinityCat.OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  (U : C ⥤ Type u) (hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)

/-- The objects of `C`, with the enrichments of `C` in spaces and in simplicial sets. -/
def Objects (_hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) :
    Type (u + 1) :=
  C

instance : Category.{u} (Objects hC) :=
  inferInstanceAs (Category.{u} C)

instance (X Y : Objects hC) : TopologicalSpace (X ⟶ Y) :=
  (inferInstance : ∀ A B : C, TopologicalSpace (A ⟶ B)) X Y

instance : EnrichedOrdinaryCategory TopCat.{u} (Objects hC) where
  Hom X Y := TopCat.of (X ⟶ Y)
  id X := TopCat.ofHom ⟨fun _ => 𝟙 X, continuous_const⟩
  comp X Y Z := TopCat.ofHom ⟨fun p => p.1 ≫ p.2, hC X Y Z⟩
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

instance : SimplicialCategory (Objects hC) :=
  TransportEnrichment.enrichedOrdinaryCategory (C := Objects hC) TopCat.toSSet
    SingularUnit.unitHomEquiv (fun _ _ => rfl)

instance (X Y : Objects hC) : SSet.KanComplex (sHom X Y) :=
  inferInstanceAs (SSet.KanComplex (TopCat.toSSet.obj (TopCat.of (X ⟶ Y))))

variable {hC}

/-- The continuous family of morphisms of a simplex of a mapping object. -/
def Objects.simplexMap {X Y : Objects hC} {d : SimplexCategoryᵒᵖ} (x : (sHom X Y).obj d) :
    C(stdSimplex ℝ (Fin (d.unop.len + 1)), X ⟶ Y) :=
  TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d x

theorem Objects.simplexMap_injective {X Y : Objects hC} {d : SimplexCategoryᵒᵖ} :
    Function.Injective (Objects.simplexMap : (sHom X Y).obj d → _) :=
  (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d).injective

theorem Objects.simplexMap_sComp {X Y Z : Objects hC} {d : SimplexCategoryᵒᵖ}
    (x : (sHom X Y).obj d) (y : (sHom Y Z).obj d) (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    Objects.simplexMap (CoherentNerve.sComp x y) t =
      Objects.simplexMap x t ≫ Objects.simplexMap y t := by
  set w := (Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of (X ⟶ Y)) (TopCat.of (Y ⟶ Z))).app d
    (x, y) with hw
  have h1 : (TopCat.toSSet.map (CartesianMonoidalCategory.fst (TopCat.of (X ⟶ Y))
      (TopCat.of (Y ⟶ Z)))).app d w = x :=
    congrArg (fun φ => φ.app d (x, y))
      (Functor.Monoidal.μ_fst TopCat.toSSet (TopCat.of (X ⟶ Y)) (TopCat.of (Y ⟶ Z)))
  have h2 : (TopCat.toSSet.map (CartesianMonoidalCategory.snd (TopCat.of (X ⟶ Y))
      (TopCat.of (Y ⟶ Z)))).app d w = y :=
    congrArg (fun φ => φ.app d (x, y))
      (Functor.Monoidal.μ_snd TopCat.toSSet (TopCat.of (X ⟶ Y)) (TopCat.of (Y ⟶ Z)))
  change (eComp TopCat X Y Z) (TopCat.toSSetObjEquiv _ d w t) = _
  rw [← h1, ← h2]
  rfl

theorem Objects.homEquiv'_eq {X Y : Objects hC} (f : X ⟶ Y) :
    homEquiv' X Y f = TopCat.toSSetObj₀Equiv.symm f := by
  have hs : (Functor.LaxMonoidal.ε TopCat.toSSet).app _ PUnit.unit =
      TopCat.toSSetObj₀Equiv.symm PUnit.unit :=
    TopCat.toSSetObj₀Equiv.injective (Subsingleton.elim (α := PUnit) _ _)
  change (TopCat.toSSet.map (eHomEquiv TopCat f)).app _
    ((Functor.LaxMonoidal.ε TopCat.toSSet).app _ PUnit.unit) = _
  rw [hs]
  rfl

theorem Objects.simplexMap_constSimplex {X Y : Objects hC} (f : X ⟶ Y) (d : SimplexCategoryᵒᵖ)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    Objects.simplexMap (CoherentNerve.constSimplex f d) t = f := by
  unfold CoherentNerve.constSimplex
  rw [Objects.homEquiv'_eq]
  rfl

variable (hinj : ∀ {X Y : C} (f : X ⟶ Y), Function.Injective (U.map f))

include hinj in
theorem isHom_single {X Y : Objects hC} (f : X ⟶ Y) :
    Fam.IsHom (U := U) (hC := hC) (X := Fam.singleObj U hC (X : C))
      (Y := Fam.singleObj U hC (Y : C)) fun _ => Sum.inr ⟨0, f⟩ :=
  ⟨fun _ _ g _ => hinj g, fun i i' _ _ _ h => absurd (Subsingleton.elim i i') h⟩

/-- A morphism as one of families with one member. -/
def singleHom {X Y : Objects hC} (f : X ⟶ Y) :
    Fam.singleObj U hC (X : C) ⟶ Fam.singleObj U hC (Y : C) :=
  ⟨fun _ => Sum.inr ⟨0, f⟩, isHom_single U hinj f⟩

theorem singleHom_id (X : Objects hC) :
    singleHom U hinj (𝟙 X) = 𝟙 (Fam.singleObj U hC (X : C)) :=
  Subtype.ext <| funext fun i => by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl

theorem continuous_singleHom (X Y : Objects hC) :
    Continuous (singleHom U hinj : (X ⟶ Y) → _) :=
  (continuous_pi fun _ => continuous_inr.comp (continuous_sigmaMk
    (σ := fun _ : Fin 1 => ((X : C) ⟶ (Y : C))) (i := (0 : Fin 1)))).subtype_mk _

/-- The simplicial functor to the families with one member. -/
def single : EnrichedFunctor SSet.{u} (Objects hC) (Fam U hC) where
  obj X := Fam.singleObj U hC (X : C)
  map X Y := TopCat.toSSet.map (TopCat.ofHom ⟨_, continuous_singleHom U hinj X Y⟩)
  map_id X := by
    show (Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map (eId TopCat X)) ≫ _ =
      Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map (eId TopCat _)
    rw [Category.assoc, ← Functor.map_comp]
    congr 2
    ext
    exact singleHom_id U hinj X
  map_comp X Y Z := by
    show (Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map (eComp TopCat X Y Z)) ≫ _ =
      _ ≫ Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map (eComp TopCat _ _ _)
    rw [Category.assoc, ← Functor.map_comp, Functor.LaxMonoidal.μ_natural_assoc,
      ← Functor.map_comp]
    congr 2

theorem single_map_injective (X Y : Objects hC) (L : SimplexCategoryᵒᵖ) :
    Function.Injective (((single U hinj).map X Y).app L) := by
  intro f g h
  refine (TopCat.toSSetObjEquiv _ L).injective (ContinuousMap.ext fun t => ?_)
  have := congrArg (fun z => ((TopCat.toSSetObjEquiv (TopCat.of (Fam.singleObj U hC (X : C) ⟶
    Fam.singleObj U hC (Y : C))) L z) t).1 (0 : Fin 1)) h
  exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj this)).2

/-- A constant simplex of morphisms goes to that of the morphism of one-member families. -/
theorem single_map_constSimplex {X Y : Objects hC} (f : X ⟶ Y) (L : SimplexCategoryᵒᵖ) :
    ((single U hinj).map X Y).app L (CoherentNerve.constSimplex f L) =
      CoherentNerve.constSimplex (singleHom U hinj f) L := by
  refine (TopCat.toSSetObjEquiv _ L).injective (ContinuousMap.ext fun t ↦ ?_)
  refine Eq.trans ?_ (Fam.simplexMap_constSimplex (singleHom U hinj f) L t).symm
  exact congrArg (singleHom U hinj) (Objects.simplexMap_constSimplex f L t)

theorem single_obj_injective : Function.Injective (single (hC := hC) U hinj).obj := fun _ _ h =>
  congrFun (eq_of_heq (Sigma.mk.inj h).2) 0

/-- The coherent nerve of `C` into its operadic nerve. -/
def singleMap : SimplicialNerve (Objects hC) ⟶ OperadicNerve U hC :=
  CoherentNerve.mapOfEnriched (single U hinj)

theorem index_simplexMap_single {X Y : Objects hC} {L : SimplexCategoryᵒᵖ}
    (f : (sHom X Y).obj L) (t : stdSimplex ℝ (Fin (L.unop.len + 1))) (i : Fin 1) :
    Fam.Hom.index (Fam.simplexMap (((single U hinj).map X Y).app L f) t) i = some (0 : Fin 1) :=
  rfl

theorem singleMap_app_mem {m : SimplexCategoryᵒᵖ} (σ : (SimplicialNerve (Objects hC)).obj m) :
    (singleMap U hinj).app m σ ∈ (underlying (proj U hC)).obj m :=
  mem_ofSimplex_of_isOver ⟨fun _ => rfl, fun a b d v t i => by
    refine (index_simplexMap_single U hinj _ t i).trans (congrArg some ?_)
    exact Subsingleton.elim (α := Fin 1) _ _⟩

/-- A family with one member is that of its member. -/
theorem singleObj_member (X : Fam U hC) (h : X.1 = 1) :
    Fam.singleObj U hC (X.2 (Fin.cast h.symm 0)) = X := by
  obtain ⟨k, g⟩ := X
  obtain rfl : k = 1 := h
  exact congrArg (Sigma.mk 1) (funext fun i => congrArg g (Subsingleton.elim _ _))

/-- A simplex of morphisms between families with one member keeping it comes from `C`. -/
theorem exists_single_map_eq {X Y : Objects hC} {L : SimplexCategoryᵒᵖ}
    (g : (sHom (Fam.singleObj U hC (X : C)) (Fam.singleObj U hC (Y : C))).obj L)
    (h : ∀ t, Fam.Hom.index (Fam.simplexMap g t) (0 : Fin 1) = some (0 : Fin 1)) :
    ∃ f, ((single U hinj).map X Y).app L f = g := by
  let G := TopCat.toSSetObjEquiv (TopCat.of
    (Fam.singleObj U hC (X : C) ⟶ Fam.singleObj U hC (Y : C))) L g
  have hne : ∀ t, ∃ f : X ⟶ Y, (G t).1 (0 : Fin 1) = Sum.inr ⟨0, f⟩ := fun t => by
    have ht := h t
    rcases hc : (G t).1 (0 : Fin 1) with c | ⟨j, f⟩
    · exact absurd (((congrArg (Sum.elim _ _) hc).symm.trans ht) :) nofun
    · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact ⟨f, rfl⟩
  choose f hf using hne
  have he : Topology.IsEmbedding fun f : X ⟶ Y =>
      (Sum.inr ⟨(0 : Fin 1), f⟩ : Fam.Component (Fam.singleObj U hC (X : C))
        (Fam.singleObj U hC (Y : C)) (0 : Fin 1)) :=
    Topology.IsEmbedding.inr.comp Topology.IsEmbedding.sigmaMk
  have hcont : Continuous f := he.continuous_iff.2 <| by
    refine (((continuous_apply (0 : Fin 1)).comp continuous_subtype_val).comp G.continuous).congr ?_
    exact hf
  refine ⟨(TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) L).symm ⟨f, hcont⟩, ?_⟩
  refine (TopCat.toSSetObjEquiv _ L).injective (ContinuousMap.ext fun t => Subtype.ext ?_)
  funext i
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact (hf t).symm

theorem singleMap_surjective {m : SimplexCategoryᵒᵖ} {τ : (OperadicNerve U hC).obj m}
    (hτ : τ ∈ (underlying (proj U hC)).obj m) : ∃ σ, (singleMap U hinj).app m σ = τ := by
  have h := isOver_of_mem_ofSimplex hτ
  refine CoherentNerve.exists_mapOfEnriched_eq (single U hinj) (single_map_injective U hinj) τ
    (fun a => (τ.obj ⟨⟨a⟩⟩).2 (Fin.cast (h.card ⟨a⟩).symm 0))
    (fun a => singleObj_member U _ (h.card ⟨a⟩)) fun a b L p => ?_
  refine exists_single_map_eq U hinj _ fun t => ?_
  have key : ∀ {X X' Y Y' : Fam U hC} (eX : X = X') (eY : Y = Y') (hX : X'.1 = 1)
      (g : (sHom X Y).obj L) (_ : ∀ (i : Fin X.1) (hX : X.1 = 1) (hY : Y.1 = 1),
        Fam.Hom.index (Fam.simplexMap g t) i = some (Fin.cast (hX.trans hY.symm) i))
      (hY : Y'.1 = 1) (i : Fin X'.1),
      Fam.Hom.index (Fam.simplexMap (SSet.coneSlice.castHom eX eY g) t) i =
        some (Fin.cast (hX.trans hY.symm) i) := by
    intro X X' Y Y' eX eY hX g hg hY i
    subst eX eY
    exact hg i hX hY
  exact key _ _ rfl _ (fun i _ _ => h.index _ _ L p t i) rfl 0

/-- The coherent nerve of `C` into the underlying ∞-category. -/
def toUnderlying : SimplicialNerve (Objects hC) ⟶ (underlying (proj U hC) : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (singleMap U hinj)
    (by rintro m - ⟨σ, rfl⟩; exact singleMap_app_mem U hinj σ)

instance isIso_toUnderlying : IsIso (toUnderlying (hC := hC) U hinj) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  refine (isIso_iff_bijective _).2 ⟨fun σ τ e => ?_, fun τ => ?_⟩
  · exact CoherentNerve.mapOfEnriched_app_injective (single U hinj)
      (single_obj_injective U hinj) (single_map_injective U hinj) m (congrArg Subtype.val e)
  · obtain ⟨σ, hσ⟩ := singleMap_surjective U hinj τ.2
    exact ⟨σ, Subtype.ext hσ⟩

end InfinityCat.OperadicNerve
