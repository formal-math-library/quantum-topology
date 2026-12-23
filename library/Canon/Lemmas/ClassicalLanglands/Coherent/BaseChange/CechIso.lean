import Canon.Lemmas.ClassicalLanglands.Coherent.BaseChange.Formula
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Flat
import Canon.Lemmas.ClassicalLanglands.DerivedExtendScalarsFlat

/-!
# Base change of derived global sections through Čech complexes

For a flat quasi-coherent module, a map of Čech complexes of sheaves over the unit of
`g^* ⊣ g_*` whose adjunct on the Čech complexes of modules is a quasi-isomorphism shows that the
base change map of derived global sections is an isomorphism.
-/

universe w₁ w₂ w₃ w₄ u

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] ModuleCat.extendScalars_additive_of_adj

variable {A A' : CommRingCat.{u}} {φ : A ⟶ A'} {X X' : Scheme.{u}} (f : X ⟶ Spec A)
  (f' : X' ⟶ Spec A') (g : X' ⟶ X) (h : g ≫ f = f' ≫ Spec.map φ) {ι ι' : Type} [LinearOrder ι]
  [Fintype ι] [LinearOrder ι'] [Fintype ι'] {U : ι → X.Opens} {U' : ι' → X'.Opens} {F : X.Modules}

/-- The map of Čech complexes of modules induced by a map of Čech complexes of sheaves. -/
def cechModuleComplexMap
    (θ : cechCochainComplex U F ⟶ ((pushforward g).mapHomologicalComplex _).obj
      (cechCochainComplex U' ((pullback g).obj F))) :
    cechModuleComplex f U F ⟶
      ((ModuleCat.restrictScalars.{u} φ.hom).mapHomologicalComplex _).obj
        (cechModuleComplex f' U' ((pullback g).obj F)) :=
  (sectionsCechIso f U F).inv ≫ sectionsComplexMap f f' g h θ ≫
    ((ModuleCat.restrictScalars.{u} φ.hom).mapHomologicalComplex _).map
      (sectionsCechIso f' U' ((pullback g).obj F)).hom

variable [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w₃} X'.Modules] [HasDerivedCategory.{w₄} (ModuleCat.{u} A')]
  [X.IsSeparated] [X'.IsSeparated] [F.IsQuasicoherent] [((pullback g).obj F).IsQuasicoherent]

/-- The base change map is invertible if the map of Čech complexes of modules is one of base
change. -/
theorem isIso_baseChangeMap_of_cech (hF : IsFlatOverSpec f F) (hU : ⨆ i, U i = ⊤)
    (haff : ∀ i, IsAffineOpen (U i)) (hU' : ⨆ i, U' i = ⊤) (haff' : ∀ i, IsAffineOpen (U' i))
    (θ : cechCochainComplex U F ⟶ ((pushforward g).mapHomologicalComplex _).obj
      (cechCochainComplex U' ((pullback g).obj F)))
    (hθ : (cechResolution U F).f 0 ≫ θ.f 0 =
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 F).hom ≫
        (pullbackPushforwardAdjunction g).unit.app F ≫
          (pushforward g).map ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 _).inv ≫
            (cechResolution U' ((pullback g).obj F)).f 0))
    [QuasiIso ((ModuleCat.extendRestrictScalarsAdj φ.hom).transposeComplexHom
      (cechModuleComplexMap f f' g h θ))] :
    IsIso (derivedBaseChangeMap f f' g h F) := by
  have := isIso_Qh_cechResolutionPlus F hU
  have := isIso_Qh_cechResolutionPlus ((pullback g).obj F) hU'
  refine ModuleCat.isIso_homEquiv_symm_of_flat_of_iso φ (Fintype.card ι : ℤ) (flat_cechModuleComplex f hF haff)
    (cechModuleComplexMap f f' g h θ) (derivedSectionsObjCechIso f F hU haff)
    (derivedSectionsObjCechIso f' _ hU' haff') _ ?_
  rw [derivedSectionsObjCechIso_hom, Category.assoc,
    complexToDerivedSections_comp_pullbackSectionsHom f f' g h (cechResolutionPlus U F)
      (cechResolutionPlus U' ((pullback g).obj F)) (ObjectProperty.homMk θ) hθ,
    derivedSectionsObjCechIso_hom, Functor.map_comp]
  have hnat := (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategoryFactors.inv.naturality
    (sectionsCechIso f' U' ((pullback g).obj F)).inv
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
  simp only [cechModuleComplexMap, Functor.map_comp, Category.assoc]
  erw [← reassoc_of% hnat]
  rw [← DerivedCategory.Q.map_comp_assoc (((ModuleCat.restrictScalars.{u}
      φ.hom).mapHomologicalComplex _).map (sectionsCechIso f' U' ((pullback g).obj F)).hom),
    ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

end AlgebraicGeometry.Scheme.Modules
