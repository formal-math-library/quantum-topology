/-
Čech complexes of smaller open sets and maps of modules.
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.PullbackComplex

/-!
# Čech complexes of smaller open sets

Let `u : M ⟶ M'` be a map of modules on a scheme, and let the open sets `U' i` lie in the open sets
`U i`.  Restriction and `u` give a map from the Čech complex of `M` to that of `M'`.  For affine
covers it is the map `RΓ(X, M) ⟶ RΓ(X, M')`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.cechModuleRefine`: the map of complexes of modules.

## Main results

* `AlgebraicGeometry.Scheme.Modules.derivedSectionsObjCechIso_hom_comp_map`
-/

universe w w' u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace CategoryTheory.FinsetComplex

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type w} [LinearOrder ι] [Fintype ι] {C : Type*} [Category* C] [Preadditive C]
  [HasFiniteProducts C] {D : Type*} [Category* D] [Preadditive D] [HasFiniteProducts D]
  {G G' : Finset ι ⥤ C} (α : G ⟶ G') (F : C ⥤ D) [F.Additive]
  [∀ n, PreservesLimit (Discrete.functor fun s : Simplex ι n ↦ G.obj s.1) F]
  [∀ n, PreservesLimit (Discrete.functor fun s : Simplex ι n ↦ G'.obj s.1) F]

/-- The comparison with the image under a functor is natural in the system. -/
theorem map_comp_mapIso_hom :
    (F.mapHomologicalComplex _).map (map α) ≫ (mapIso G' F).hom =
      (mapIso G F).hom ≫ map (Functor.whiskerRight α F) :=
  HomologicalComplex.hom_ext _ _ fun n ↦ hom_ext _ fun s _ ↦ by
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, Category.assoc,
      mapIso_hom_f_proj, Functor.mapHomologicalComplex_map_f, map_f, map_f, ← F.map_comp,
      mapObj_proj, mapObj_proj, F.map_comp, ← Category.assoc, mapIso_hom_f_proj]
    rfl

end CategoryTheory.FinsetComplex

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A : CommRingCat.{u}} {X : Scheme.{u}} {M M' : X.Modules} (u : M ⟶ M')

section Derived

/-- A map of modules as a map of complexes in degree zero. -/
def singleComplexPlusMap : singleComplexPlus M ⟶ singleComplexPlus M' :=
  ObjectProperty.homMk ((CochainComplex.singleFunctor X.Modules 0).map u)

variable (f : X ⟶ Spec A) [HasDerivedCategory.{w} X.Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} A)]

/-- The map `RΓ(X, M) ⟶ RΓ(X, M')` of a map of modules. -/
abbrev derivedSectionsObjMap : derivedSectionsObj f M ⟶ derivedSectionsObj f M' :=
  DerivedCategory.Plus.ι.map ((derivedSections f).map
    ((DerivedCategory.Plus.singleFunctor X.Modules 0).map u))

/-- The map `RΓ(X, M) ⟶ RΓ(X, M')` on resolutions. -/
theorem complexToDerivedSections_comp_map {K K' : CochainComplex.Plus X.Modules}
    (a : singleComplexPlus M ⟶ K) (a' : singleComplexPlus M' ⟶ K')
    [IsIso (DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient X.Modules).map a))]
    [IsIso (DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient X.Modules).map a'))]
    (θ : K ⟶ K') (h : a ≫ θ = singleComplexPlusMap u ≫ a') :
    complexToDerivedSections f K a ≫ derivedSectionsObjMap u f =
      DerivedCategory.Q.map (((sectionsFunctor f).mapHomologicalComplex _).map θ.hom) ≫
        complexToDerivedSections f K' a' := by
  let q := HomotopyCategory.Plus.quotient X.Modules
  have h1 : inv (DerivedCategory.Plus.Qh.map (q.map a)) ≫
      (DerivedCategory.Plus.singleFunctor X.Modules 0).map u =
        DerivedCategory.Plus.Qh.map (q.map θ) ≫ inv (DerivedCategory.Plus.Qh.map (q.map a')) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, ← Functor.map_comp,
      ← Functor.map_comp, h, Functor.map_comp, Functor.map_comp]
    rfl
  have h2 := (sectionsFunctor f).rightDerivedFunctorPlusUnit.naturality (q.map θ)
  have h3 := (DerivedCategory.quotientCompQhIso (ModuleCat.{u} A)).inv.naturality
    (((sectionsFunctor f).mapHomologicalComplex _).map θ.hom)
  have h4 : ((sectionsFunctor f).rightDerivedFunctorPlusUnit.app (q.obj K) ≫
        (derivedSections f).map (inv (DerivedCategory.Plus.Qh.map (q.map a)))) ≫
      (derivedSections f).map ((DerivedCategory.Plus.singleFunctor X.Modules 0).map u) =
        DerivedCategory.Plus.Qh.map ((sectionsFunctor f).mapHomotopyCategoryPlus.map (q.map θ)) ≫
          (sectionsFunctor f).rightDerivedFunctorPlusUnit.app (q.obj K') ≫
            (derivedSections f).map (inv (DerivedCategory.Plus.Qh.map (q.map a'))) := by
    rw [Category.assoc, ← Functor.map_comp, h1, Functor.map_comp]
    exact (reassoc_of% h2) _ |>.symm
  rw [complexToDerivedSections, Category.assoc, ← Functor.map_comp, h4, Functor.map_comp]
  exact (reassoc_of% h3) _ |>.symm

end Derived

theorem extendMap_comp {D D' D'' : X.Opens} (h : D' ≤ D) (h' : D'' ≤ D') (M : X.Modules) :
    extendMap h M ≫ extendMap h' M = extendMap (h'.trans h) M :=
  extendOpen_hom_ext fun W x ↦ by
    rw [Hom.comp_app, ConcreteCategory.comp_apply, extendEquiv_map, extendEquiv_map,
      extendEquiv_map, res_res]

variable {ι : Type} {U U' : ι → X.Opens} (h : ∀ i, U' i ≤ U i)

/-- Restriction to smaller open sets as a map of Čech systems. -/
def cechRestrictSystem (M : X.Modules) : cechSystem U M ⟶ cechSystem U' M where
  app _ := extendMap (Finset.inf_mono_fun fun i _ ↦ h i) M
  naturality _ _ k := (extendMap_comp (Finset.inf_mono k.le) _ M).trans
    (extendMap_comp _ (Finset.inf_mono k.le) M).symm

/-- Restriction to smaller open sets and a map of modules as a map of Čech systems. -/
def cechRefineSystem : cechSystem U M ⟶ cechSystem U' M' :=
  cechRestrictSystem h M ≫ cechSystemMap U' u

theorem extendEquiv_cechRefineSystem (s : Finset ι) (W : X.Opens)
    (x : Γ(extendOpen (s.inf U) M, W)) :
    extendEquiv (s.inf U') M' W (((cechRefineSystem u h).app s).app W x) =
      u.app _ (M.res (inf_le_inf_right W (Finset.inf_mono_fun fun i _ ↦ h i))
        (extendEquiv (s.inf U) M W x)) :=
  (extendEquiv_extendOpenMap _ u _).trans (congrArg _
    (extendEquiv_map (Finset.inf_mono_fun fun i _ ↦ h i) x))

theorem extendUnit_comp_cechRefineSystem (s : Finset ι) :
    extendUnit (s.inf U) M ≫ (cechRefineSystem u h).app s = u ≫ extendUnit (s.inf U') M' :=
  extendOpen_hom_ext fun W x ↦ by
    rw [Hom.comp_app, Hom.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      extendEquiv_unit]
    refine (extendEquiv_cechRefineSystem u h s W _).trans ?_
    rw [extendEquiv_unit, res_res, ← res_app]

variable [LinearOrder ι] [Fintype ι]

theorem cechAugmentation_comp_map :
    cechAugmentation U M ≫ (FinsetComplex.map (cechRefineSystem u h)).f 0 =
      u ≫ cechAugmentation U' M' := by
  refine FinsetComplex.hom_ext _ fun s hs ↦ ?_
  rw [FinsetComplex.map_f, Category.assoc, FinsetComplex.mapObj_proj, cechAugmentation,
    cechAugmentation, Category.assoc, Category.assoc, Category.assoc,
    FinsetComplex.augmentation_proj _ hs, reassoc_of% FinsetComplex.augmentation_proj _ hs,
    (cechRefineSystem u h).naturality, ← Category.assoc, ← Category.assoc,
    extendUnit_comp_cechRefineSystem]

/-- The map of Čech complexes of sheaves for smaller open sets and a map of modules. -/
def cechRefine : cechCochainComplex U M ⟶ cechCochainComplex U' M' :=
  (ComplexShape.embeddingUpNat.extendFunctor X.Modules).map
    (FinsetComplex.map (cechRefineSystem u h))

/-- The map of Čech complexes lies over that of the modules. -/
theorem cechResolution_comp_cechRefine :
    cechResolution U M ≫ cechRefine u h =
      (CochainComplex.singleFunctor X.Modules 0).map u ≫ cechResolution U' M' := by
  refine HomologicalComplex.from_single_hom_ext ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, cechResolution_f_zero,
    cechResolution_f_zero]
  refine (congrArg (_ ≫ ·) (HomologicalComplex.extendMap_f _ _
    (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl))).trans ?_
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (cechAugmentation U M), cechAugmentation_comp_map]
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ _)
    (HomologicalComplex.single_map_f_self (ComplexShape.up ℤ) 0 u).symm)
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

variable (f : X ⟶ Spec A)

/-- The map of Čech complexes of `A`-modules for smaller open sets and a map of modules. -/
def cechModuleRefine : cechModuleComplex f U M ⟶ cechModuleComplex f U' M' :=
  (ComplexShape.embeddingUpNat.extendFunctor _).map
    (FinsetComplex.map (Functor.whiskerRight (cechRefineSystem u h) (sectionsFunctor f)))

omit [LinearOrder ι] [Fintype ι] in
theorem cechTermEquiv_cechRefineSystem (s : Finset ι) (x : (cechModuleSystem f U M).obj s) :
    cechTermEquiv f U' M' s
        ((Functor.whiskerRight (cechRefineSystem u h) (sectionsFunctor f)).app s x) =
      u.app _ (M.res (Finset.inf_mono_fun fun i _ ↦ h i) (cechTermEquiv f U M s x)) := by
  let y : Γ(extendOpen (s.inf U) M, ⊤) := sectionsFunctorEquiv f _ x
  change M'.res _ (extendEquiv _ M' ⊤ (((cechRefineSystem u h).app s).app ⊤ y)) =
    u.app _ (M.res _ (M.res _ (extendEquiv _ M ⊤ y)))
  rw [extendEquiv_cechRefineSystem, res_app, res_res, res_res]

theorem cechRefine_comp_sectionsCechIso :
    ((sectionsFunctor f).mapHomologicalComplex _).map (cechRefine u h) ≫
        (sectionsCechIso f U' M').hom =
      (sectionsCechIso f U M).hom ≫ cechModuleRefine u h f := by
  rw [sectionsCechIso, sectionsCechIso, Iso.trans_hom, Iso.trans_hom, Category.assoc]
  refine ((reassoc_of% HomologicalComplex.mapExtendIso_hom_naturality) (sectionsFunctor f)
    ComplexShape.embeddingUpNat (FinsetComplex.map (cechRefineSystem u h)) _).trans
      (congrArg (_ ≫ ·) ?_)
  refine ((ComplexShape.embeddingUpNat.extendFunctor _).map_comp _ _).symm.trans
    (Eq.trans ?_ ((ComplexShape.embeddingUpNat.extendFunctor _).map_comp _ _))
  exact congrArg _ (FinsetComplex.map_comp_mapIso_hom (cechRefineSystem u h) (sectionsFunctor f))

variable [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]
  [X.IsSeparated] [M.IsQuasicoherent] [M'.IsQuasicoherent]

/-- **The map `RΓ(X, M) ⟶ RΓ(X, M')` on Čech complexes**: the affine cover of the second may be
finer. -/
theorem derivedSectionsObjCechIso_hom_comp_map (hU : ⨆ i, U i = ⊤) (haff : ∀ i, IsAffineOpen (U i))
    (hU' : ⨆ i, U' i = ⊤) (haff' : ∀ i, IsAffineOpen (U' i)) :
    (derivedSectionsObjCechIso f M hU haff).hom ≫ derivedSectionsObjMap u f =
      DerivedCategory.Q.map (cechModuleRefine u h f) ≫
        (derivedSectionsObjCechIso f M' hU' haff').hom := by
  have := isIso_Qh_cechResolutionPlus M hU
  have := isIso_Qh_cechResolutionPlus M' hU'
  rw [derivedSectionsObjCechIso_hom, derivedSectionsObjCechIso_hom, Category.assoc,
    complexToDerivedSections_comp_map u f (cechResolutionPlus U M) (cechResolutionPlus U' M')
      (ObjectProperty.homMk (cechRefine u h))
      (ObjectProperty.hom_ext _ (cechResolution_comp_cechRefine u h)), ← Category.assoc,
    ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact cechRefine_comp_sectionsCechIso u h f

end AlgebraicGeometry.Scheme.Modules
