/-
The pull back of the cohomology classes of modules on schemes.
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.PullbackComplex
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.CohomologyFinite
import Canon.Lemmas.GeometricCanonicalBasis.RightDerivedPlus

/-!
# The pull back of cohomology classes

For a morphism `g` from `X'` to `X` over a map of affine schemes the map `RΓ(X, M) ⟶ RΓ(X', g^* M)`
gives the pull back `Hⁱ(X, M) → Hⁱ(X', g^* M)`.  On the Čech complexes of affine covers it is the
pull back of sections.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.cohomologyPullback`

## Main results

* `AlgebraicGeometry.Scheme.Modules.cohomologyIsoOfIso_hom_comp_cohomologyPullback`
* `AlgebraicGeometry.Scheme.Modules.derivedSectionsObjCechIso_hom_comp_pullbackSectionsHom`
-/

universe w₁ w₂ w₃ w₄ u

open CategoryTheory Limits DerivedCategory ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

/-- The comparison of the cohomology with that of the image under an exact functor, on complexes. -/
theorem ComparisonTheorems.GeometricCanonicalBasis.mapDerivedCategoryHomologyIso_hom_app {C D : Type*}
    [Category* C] [Category* D] [Abelian C] [Abelian D] [HasDerivedCategory C]
    [HasDerivedCategory D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (n : ℤ) (K : CochainComplex C ℤ) :
    (mapDerivedCategoryHomologyIso F n).hom.app (Q.obj K) =
      (homologyFunctor D n).map (F.mapDerivedCategoryFactors.hom.app K) ≫
        (homologyFunctorFactors D n).hom.app _ ≫ ((K.sc n).mapHomologyIso F).hom ≫
          F.map ((homologyFunctorFactors C n).inv.app K) := by
  let _ : Localization.Lifting Q (HomologicalComplex.quasiIso C (.up ℤ))
      (HomologicalComplex.homologyFunctor C (.up ℤ) n ⋙ F) (homologyFunctor C n ⋙ F) :=
    ⟨Functor.isoWhiskerRight (homologyFunctorFactors C n) F⟩
  exact (Localization.liftNatTrans_app _ _ _ _ _ _ _ _).trans
    (congrArg (_ ≫ ·) (Category.assoc _ _ _))

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A A' : CommRingCat.{u}} {φ : A ⟶ A'} {X X' : Scheme.{u}} (f : X ⟶ Spec A)
  (f' : X' ⟶ Spec A') (g : X' ⟶ X) (h : g ≫ f = f' ≫ Spec.map φ)
  [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w₃} X'.Modules] [HasDerivedCategory.{w₄} (ModuleCat.{u} A')]

/-- **The pull back of cohomology classes** `Hⁱ(X, M) → Hⁱ(X', g^* M)`. -/
def cohomologyPullback (M : X.Modules) (i : ℤ) :
    cohomologyModule f M i ⟶
      (ModuleCat.restrictScalars.{u} φ.hom).obj (cohomologyModule f' ((pullback g).obj M) i) :=
  (homologyFunctor (ModuleCat.{u} A) i).map (pullbackSectionsHom f f' g h M) ≫
    (mapDerivedCategoryHomologyIso (ModuleCat.restrictScalars.{u} φ.hom) i).hom.app _

/-- The pull back of classes on complexes that compute the cohomology. -/
theorem cohomologyIsoOfIso_hom_comp_cohomologyPullback {M : X.Modules}
    {K : CochainComplex (ModuleCat.{u} A) ℤ} {K' : CochainComplex (ModuleCat.{u} A') ℤ}
    (e : Q.obj K ≅ derivedSectionsObj f M)
    (e' : Q.obj K' ≅ derivedSectionsObj f' ((pullback g).obj M))
    (ψ : K ⟶ ((ModuleCat.restrictScalars.{u} φ.hom).mapHomologicalComplex _).obj K')
    (hψ : e.hom ≫ pullbackSectionsHom f f' g h M =
      Q.map ψ ≫ (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategoryFactors.inv.app K' ≫
        (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategory.map e'.hom) (i : ℤ) :
    (cohomologyIsoOfIso f e i).hom ≫ cohomologyPullback f f' g h M i =
      HomologicalComplex.homologyMap ψ i ≫
        ((K'.sc i).mapHomologyIso (ModuleCat.restrictScalars.{u} φ.hom)).hom ≫
          (ModuleCat.restrictScalars.{u} φ.hom).map (cohomologyIsoOfIso f' e' i).hom := by
  let R := ModuleCat.restrictScalars.{u} φ.hom
  let H := homologyFunctor (ModuleCat.{u} A) i
  have h1 := congrArg H.map hψ
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at h1
  have h2 := (mapDerivedCategoryHomologyIso R i).hom.naturality e'.hom
  have h3 := mapDerivedCategoryHomologyIso_hom_app R i K'
  have h4 := (homologyFunctorFactors (ModuleCat.{u} A) i).inv.naturality ψ
  have h5 : H.map (R.mapDerivedCategoryFactors.inv.app K') ≫
      H.map (R.mapDerivedCategoryFactors.hom.app K') = 𝟙 _ := by
    rw [← H.map_comp, Iso.inv_hom_id_app, H.map_id]
  dsimp only [Functor.comp_obj, Functor.comp_map] at h2 h4
  rw [cohomologyPullback, cohomologyIsoOfIso, cohomologyIsoOfIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc, Functor.map_comp]
  rw [reassoc_of% h1]
  erw [h2]
  rw [reassoc_of% h3, reassoc_of% h5]
  refine (reassoc_of% h4.symm) _ |>.trans (congrArg (HomologicalComplex.homologyMap ψ i ≫ ·) ?_)
  exact Iso.inv_hom_id_app_assoc _ _ _

variable {ι : Type} [LinearOrder ι] [Fintype ι] {U : ι → X.Opens} {M : X.Modules} [X.IsSeparated]
  [X'.IsSeparated] [M.IsQuasicoherent] [((pullback g).obj M).IsQuasicoherent]

/-- The map `RΓ(X, M) ⟶ RΓ(X', g^* M)` on Čech complexes. -/
theorem derivedSectionsObjCechIso_hom_comp_pullbackSectionsHom (hU : ⨆ i, U i = ⊤)
    (haff : ∀ i, IsAffineOpen (U i)) (hU' : ⨆ i, preimageCover g U i = ⊤)
    (haff' : ∀ i, IsAffineOpen (preimageCover g U i)) :
    (derivedSectionsObjCechIso f M hU haff).hom ≫ pullbackSectionsHom f f' g h M =
      Q.map (cechModuleComplexMap f f' g h (cechPullbackComplex g M U)) ≫
        (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategoryFactors.inv.app _ ≫
          (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategory.map
            (derivedSectionsObjCechIso f' _ hU' haff').hom := by
  have := isIso_Qh_cechResolutionPlus M hU
  have := isIso_Qh_cechResolutionPlus ((pullback g).obj M) hU'
  rw [derivedSectionsObjCechIso_hom, Category.assoc,
    complexToDerivedSections_comp_pullbackSectionsHom f f' g h (cechResolutionPlus U M)
      (cechResolutionPlus (preimageCover g U) ((pullback g).obj M))
      (ObjectProperty.homMk (cechPullbackComplex g M U)) (cechResolution_pullback g M U),
    derivedSectionsObjCechIso_hom, Functor.map_comp]
  have hnat := (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategoryFactors.inv.naturality
    (sectionsCechIso f' (preimageCover g U) ((pullback g).obj M)).inv
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
  simp only [cechModuleComplexMap, Functor.map_comp, Category.assoc]
  erw [← reassoc_of% hnat]
  rw [← Q.map_comp_assoc (((ModuleCat.restrictScalars.{u}
      φ.hom).mapHomologicalComplex _).map (sectionsCechIso f' (preimageCover g U)
        ((pullback g).obj M)).hom),
    ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

end AlgebraicGeometry.Scheme.Modules
