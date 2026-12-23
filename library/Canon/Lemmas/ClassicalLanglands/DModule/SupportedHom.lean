import Canon.Lemmas.ClassicalLanglands.DModule.SheafHomComplex
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Maps in the derived category out of modules supported in an open

Taking the sections supported in an open `U` is an exact idempotent functor with a map to the
identity. So in the derived category maps out of an object supported in `U` into `K` are the maps
into the sections of `K` supported in `U`, and these only see the sections of `K` inside `U`.

## Main results

* `CategoryTheory.bijective_comp_app_of_map_app_eq`
* `LanglandsStatement.bijective_comp_derivedSupportedι`
* `LanglandsStatement.isIso_sectionsSupportedInMap`
* `LanglandsStatement.extendByZeroIsoSectionsSupportedIn`
-/

universe w u v

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite SheafOfModules

namespace CategoryTheory

/-- If `G` maps to the identity and keeps this map, maps out of an object it fixes into `K` are
maps into `G K`. -/
theorem bijective_comp_app_of_map_app_eq {C : Type u} [Category.{v} C] (G : C ⥤ C) (ι : G ⟶ 𝟭 C)
    (h : ∀ X, G.map (ι.app X) = ι.app (G.obj X)) {A : C} [IsIso (ι.app A)] (K : C) :
    Function.Bijective fun u : A ⟶ G.obj K => u ≫ ι.app K := by
  refine ⟨fun a b hab => ?_, fun b => ⟨inv (ι.app A) ≫ G.map b, ?_⟩⟩
  · rw [← cancel_epi (ι.app A)]
    refine (ι.naturality a).symm.trans (Eq.trans ?_ (ι.naturality b))
    rw [← h, ← G.map_comp, ← G.map_comp]
    exact congrArg G.map hab
  · change (inv (ι.app A) ≫ G.map b) ≫ ι.app K = b
    rw [Category.assoc]
    exact (IsIso.inv_comp_eq _).2 (ι.naturality b)

section derived

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C] (G : C ⥤ C)
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- A map from a derived functor to the identity, given by maps of complexes that the functor
keeps, is kept by the derived functor. -/
private theorem mapDerivedCategory_map_app (δ : G.mapDerivedCategory ⟶ 𝟭 (DerivedCategory C))
    (c : ∀ K : CochainComplex C ℤ, (G.mapHomologicalComplex _).obj K ⟶ K)
    (hδ : ∀ K, δ.app (DerivedCategory.Q.obj K) =
      G.mapDerivedCategoryFactors.hom.app K ≫ DerivedCategory.Q.map (c K))
    (hc : ∀ K, (G.mapHomologicalComplex _).map (c K) = c ((G.mapHomologicalComplex _).obj K))
    (A : DerivedCategory C) :
    G.mapDerivedCategory.map (δ.app A) = δ.app (G.mapDerivedCategory.obj A) := by
  let G' := G.mapDerivedCategory
  refine congr_app (Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    (τ := (Functor.whiskerRight δ G' : G' ⋙ G' ⟶ 𝟭 _ ⋙ G'))
    (τ' := (Functor.whiskerLeft G' δ : G' ⋙ G' ⟶ G' ⋙ 𝟭 _)) fun K => ?_) A
  change G'.map (δ.app (DerivedCategory.Q.obj K)) = δ.app (G'.obj (DerivedCategory.Q.obj K))
  rw [hδ, Functor.map_comp, ← cancel_mono (G.mapDerivedCategoryFactors.hom.app K), Category.assoc,
    Functor.mapDerivedCategoryFactors_hom_naturality, hc]
  refine Eq.trans ?_ (δ.naturality (G.mapDerivedCategoryFactors.hom.app K))
  exact congrArg (G'.map (G.mapDerivedCategoryFactors.hom.app K) ≫ ·)
    (hδ ((G.mapHomologicalComplex _).obj K)).symm

end derived

end CategoryTheory

namespace LanglandsStatement

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} (U : Opens X)

/-- A map bijective on the sections inside an open is invertible on the stalks at its points. -/
theorem isIso_stalkAb_map_of_bijective {M N : SheafOfModules.{u} R} (f : M ⟶ N)
    (h : ∀ V ≤ U, Function.Bijective (f.val.app (op V))) {x : X} (hx : x ∈ U) :
    IsIso ((stalkAb R x).map f) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(injective_iff_map_eq_zero ((stalkAb R x).map f).hom).2 fun t ht => ?_, fun t => ?_⟩
  · obtain ⟨V, hxV, s, rfl⟩ := exists_stalkGerm_eq t
    obtain ⟨V', hxV', iV, iV', e⟩ := TopCat.Presheaf.germ_eq N.val.presheaf x hxV hxV
      (f.val.app (op V) s) 0 (((stalkAb_map_stalkGerm f V x hxV s).symm.trans ht).trans
        (map_zero _).symm)
    have e' : f.val.app (op (V' ⊓ U)) (restrictSection M (inf_le_left.trans iV.le) s) = 0 := by
      refine (restrictSection_app f _ s).symm.trans ?_
      refine (restrictSection_restrictSection N (inf_le_left : V' ⊓ U ≤ V') iV.le _).symm.trans ?_
      exact (congrArg (restrictSection N _) (e.trans (map_zero _))).trans (map_zero _)
    have e'' := (h _ inf_le_right).1 (e'.trans (map_zero (f.val.app (op (V' ⊓ U))).hom).symm)
    refine (TopCat.Presheaf.germ_res_apply M.val.presheaf
      (homOfLE ((inf_le_left : V' ⊓ U ≤ V').trans iV.le)) x ⟨hxV', hx⟩ s).symm.trans ?_
    exact (congrArg (stalkGerm M (V' ⊓ U) x ⟨hxV', hx⟩) e'').trans (map_zero _)
  · obtain ⟨V, hxV, s, rfl⟩ := exists_stalkGerm_eq t
    obtain ⟨r, hr⟩ := (h _ (inf_le_right : V ⊓ U ≤ U)).2 (restrictSection N inf_le_left s)
    refine ⟨stalkGerm M (V ⊓ U) x ⟨hxV, hx⟩ r, (stalkAb_map_stalkGerm f _ x _ r).trans ?_⟩
    exact (congrArg (stalkGerm N _ x _) hr).trans
      (TopCat.Presheaf.germ_res_apply N.val.presheaf (homOfLE inf_le_left) x _ s)

/-- A map bijective on the sections inside an open is invertible on the sections supported in
it. -/
theorem isIso_sectionsSupportedInMap {M N : SheafOfModules.{u} R} (f : M ⟶ N)
    (h : ∀ V ≤ U, Function.Bijective (f.val.app (op V))) :
    IsIso (sectionsSupportedInMap f U) := by
  refine isIso_of_stalkAb _ fun x => ?_
  by_cases hx : x ∈ U
  · have := isIso_stalkAb_sectionsSupportedInι M hx
    have := isIso_stalkAb_sectionsSupportedInι N hx
    have := isIso_stalkAb_map_of_bijective U f h hx
    exact IsIso.of_isIso_fac_right (((stalkAb R x).map_comp _ _).symm.trans
      ((congrArg (stalkAb R x).map (sectionsSupportedInMap_ι f U)).trans
        ((stalkAb R x).map_comp _ _)))
  · exact (isZero_stalkAb_sectionsSupportedIn M hx).isIso
      (isZero_stalkAb_sectionsSupportedIn N hx) _

/-- Supporting in an open twice is supporting once. -/
theorem isIso_sectionsSupportedInι_self (M : SheafOfModules.{u} R) {U' : Opens X} (hU : U' ≤ U) :
    IsIso (sectionsSupportedInι (sectionsSupportedIn M U') U) := by
  refine isIso_of_stalkAb _ fun x => ?_
  by_cases hx : x ∈ U
  · exact isIso_stalkAb_sectionsSupportedInι _ hx
  · exact (isZero_stalkAb_sectionsSupportedIn _ hx).isIso
      (isZero_stalkAb_sectionsSupportedIn M fun h => hx (hU h)) _

/-- An open lies in its coborder. -/
theorem le_coborderOpens : U ≤ coborderOpens U.isOpen.isLocallyClosed :=
  fun _ hx => subset_coborder hx

/-- The extension by zero of an open is the sheaf of sections supported in it. -/
def extendByZeroIsoSectionsSupportedIn (M : SheafOfModules.{u} R) :
    (extendByZero U.isOpen.isLocallyClosed).obj M ≅ sectionsSupportedIn M U :=
  haveI : IsIso (sectionsSupportedInOfLE M
      (le_coborderOpens U) ≫
        extendByZeroπ U.isOpen.isLocallyClosed M) := by
    refine isIso_of_stalkAb _ fun x => ?_
    by_cases hx : x ∈ U
    · have := isIso_stalkAb_extendByZeroπ U.isOpen.isLocallyClosed M (x := x) hx
      have := isIso_stalkAb_sectionsSupportedInι M hx
      have := isIso_stalkAb_sectionsSupportedInι M
        (U := coborderOpens U.isOpen.isLocallyClosed) (subset_coborder hx)
      have : IsIso ((stalkAb R x).map (sectionsSupportedInOfLE M
          (le_coborderOpens U))) :=
        IsIso.of_isIso_fac_right (((stalkAb R x).map_comp _ _).symm.trans
          (congrArg (stalkAb R x).map (sectionsSupportedInOfLE_ι M _)))
      rw [Functor.map_comp]
      infer_instance
    · exact (isZero_stalkAb_sectionsSupportedIn M hx).isIso
        (isZero_stalkAb_extendByZero U.isOpen.isLocallyClosed M hx) _
  (asIso (sectionsSupportedInOfLE M (le_coborderOpens U) ≫
    extendByZeroπ U.isOpen.isLocallyClosed M)).symm

/-- The inclusion of the supported sections, as a natural map. -/
def supportedι : sectionsSupportedInFunctor (R := R) U ⟶ 𝟭 _ where
  app M := sectionsSupportedInι M U
  naturality _ _ f := sectionsSupportedInMap_ι f U

theorem map_supportedι (M : SheafOfModules.{u} R) :
    (sectionsSupportedInFunctor U).map ((supportedι U).app M) =
      (supportedι U).app ((sectionsSupportedInFunctor U).obj M) :=
  (cancel_mono (sectionsSupportedInι M U)).1
    (sectionsSupportedInMap_ι (sectionsSupportedInι M U) U)

/-- The inclusion of the supported sections of a complex. -/
def complexSupportedι (K : CochainComplex (SheafOfModules.{u} R) ℤ) :
    ((sectionsSupportedInFunctor U).mapHomologicalComplex _).obj K ⟶ K where
  f n := (supportedι U).app (K.X n)
  comm' i j _ := ((supportedι U).naturality (K.d i j)).symm

variable [HasDerivedCategory.{w} (SheafOfModules.{u} R)]

/-- The inclusion of the supported sections, in the derived category. -/
def derivedSupportedι : (sectionsSupportedInFunctor (R := R) U).mapDerivedCategory ⟶ 𝟭 _ :=
  Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso (SheafOfModules.{u} R) (ComplexShape.up ℤ))
    ((sectionsSupportedInFunctor U).mapHomologicalComplex _ ⋙ DerivedCategory.Q)
    DerivedCategory.Q _ _
    { app := fun K => DerivedCategory.Q.map (complexSupportedι U K)
      naturality := fun K L f => by
        rw [Functor.comp_map, ← Functor.map_comp, ← Functor.map_comp]
        refine congrArg DerivedCategory.Q.map (HomologicalComplex.hom_ext _ _ fun n => ?_)
        exact (supportedι U).naturality (f.f n) }

theorem derivedSupportedι_app_Q (K : CochainComplex (SheafOfModules.{u} R) ℤ) :
    (derivedSupportedι U).app (DerivedCategory.Q.obj K) =
      (sectionsSupportedInFunctor U).mapDerivedCategoryFactors.hom.app K ≫
        DerivedCategory.Q.map (complexSupportedι U K) := by
  refine (Localization.liftNatTrans_app ..).trans ?_
  exact congrArg (_ ≫ ·) (Category.comp_id _)

theorem map_derivedSupportedι (A : DerivedCategory (SheafOfModules.{u} R)) :
    (sectionsSupportedInFunctor U).mapDerivedCategory.map ((derivedSupportedι U).app A) =
      (derivedSupportedι U).app ((sectionsSupportedInFunctor U).mapDerivedCategory.obj A) :=
  mapDerivedCategory_map_app _ _ (complexSupportedι U) (derivedSupportedι_app_Q U)
    (fun K => HomologicalComplex.hom_ext _ _ fun n => map_supportedι U (K.X n)) A

/-- **Maps out of an object supported in an open see only the supported sections of the target.** -/
theorem bijective_comp_derivedSupportedι {A : DerivedCategory (SheafOfModules.{u} R)}
    [IsIso ((derivedSupportedι U).app A)] (K : DerivedCategory (SheafOfModules.{u} R)) :
    Function.Bijective fun f :
        A ⟶ (sectionsSupportedInFunctor U).mapDerivedCategory.obj K =>
      f ≫ (derivedSupportedι U).app K :=
  bijective_comp_app_of_map_app_eq _ _ (map_derivedSupportedι U) K

/-- A module supported in an open is so in the derived category, in every degree. -/
theorem isIso_derivedSupportedι_single (N : SheafOfModules.{u} R)
    [IsIso (sectionsSupportedInι N U)] (n : ℤ) :
    IsIso ((derivedSupportedι U).app ((DerivedCategory.singleFunctor _ n).obj N)) := by
  let K := (CochainComplex.singleFunctor (SheafOfModules.{u} R) n).obj N
  have : ∀ p, IsIso ((complexSupportedι U K).f p) := fun p => by
    by_cases hp : p = n
    · subst hp
      let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) p N
      exact (NatTrans.isIso_app_iff_of_iso (supportedι U) e).2
        (inferInstanceAs (IsIso (sectionsSupportedInι N U)))
    · have h := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n N p hp
      exact ((sectionsSupportedInFunctor U).map_isZero h).isIso h _
  have := HomologicalComplex.Hom.isIso_of_components (complexSupportedι U K)
  refine (NatTrans.isIso_app_iff_of_iso (derivedSupportedι U)
    ((DerivedCategory.singleFunctorIsoCompQ _ n).app N)).2 ?_
  change IsIso ((derivedSupportedι U).app (DerivedCategory.Q.obj K))
  rw [derivedSupportedι_app_Q]
  infer_instance

end LanglandsStatement

end
