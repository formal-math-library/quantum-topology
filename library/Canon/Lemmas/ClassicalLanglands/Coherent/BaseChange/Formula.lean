import Canon.ClassicalLanglands.CohomologyBaseChange
import Canon.Lemmas.ClassicalLanglands.Coherent.BaseChange.Resolution
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Comparison

/-!
# The map `RΓ(X, F) ⟶ RΓ(X', g^* F)` on complexes

If complexes `K` on `X` and `L` on `X'` resolve `F` and `g^* F` and `θ : K ⟶ g_* L` lifts the
unit of the adjunction, the map of derived global sections is given by the map of complexes of
sections that `θ` induces.
-/

universe w₁ w₂ w₃ w₄ u

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A A' : CommRingCat.{u}} {φ : A ⟶ A'} {X X' : Scheme.{u}} (f : X ⟶ Spec A)
  (f' : X' ⟶ Spec A') (g : X' ⟶ X) (h : g ≫ f = f' ≫ Spec.map φ)

/-- The map of complexes of sections induced by a map into a pushforward. -/
def sectionsComplexMap {K : CochainComplex X.Modules ℤ} {L : CochainComplex X'.Modules ℤ}
    (θ : K ⟶ ((pushforward g).mapHomologicalComplex _).obj L) :
    ((sectionsFunctor f).mapHomologicalComplex _).obj K ⟶
      ((ModuleCat.restrictScalars.{u} φ.hom).mapHomologicalComplex _).obj
        (((sectionsFunctor f').mapHomologicalComplex _).obj L) :=
  ((sectionsFunctor f).mapHomologicalComplex _).map θ ≫
    (NatTrans.mapHomologicalComplex (sectionsPushforwardIso f f' g h).hom _).app L

variable [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w₃} X'.Modules] [HasDerivedCategory.{w₄} (ModuleCat.{u} A')]

/-- The map from the sections of a resolution of `F` to `RΓ(X, F)`. -/
def complexToDerivedSections {F : X.Modules} (K : CochainComplex.Plus X.Modules)
    (a : singleComplexPlus F ⟶ K)
    [IsIso (DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient X.Modules).map a))] :
    DerivedCategory.Q.obj (((sectionsFunctor f).mapHomologicalComplex _).obj K.obj) ⟶
      derivedSectionsObj f F :=
  (DerivedCategory.quotientCompQhIso _).inv.app _ ≫
    DerivedCategory.Plus.ι.map
      ((sectionsFunctor f).rightDerivedFunctorPlusUnit.app
          ((HomotopyCategory.Plus.quotient X.Modules).obj K) ≫
        (derivedSections f).map
          (inv (DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient X.Modules).map a))))

omit [HasDerivedCategory.{w₂} (ModuleCat.{u} A)] in
/-- The comparison of `RΓ(X, M)` with the Čech complex, through the resolution. -/
theorem derivedSectionsObjCechIso_hom [HasDerivedCategory.{w₂} (ModuleCat.{u} A)] {ι : Type}
    [LinearOrder ι] [Fintype ι] {U : ι → X.Opens} (M : X.Modules) [X.IsSeparated]
    [M.IsQuasicoherent] (hU : ⨆ i, U i = ⊤) (haff : ∀ i, IsAffineOpen (U i))
    [IsIso (DerivedCategory.Plus.Qh.map
      ((HomotopyCategory.Plus.quotient X.Modules).map (cechResolutionPlus U M)))] :
    (derivedSectionsObjCechIso f M hU haff).hom =
      DerivedCategory.Q.map (sectionsCechIso f U M).inv ≫
        complexToDerivedSections f (cechComplexPlus U M) (cechResolutionPlus U M) :=
  rfl

variable {F : X.Modules} {K : CochainComplex.Plus X.Modules} {L : CochainComplex.Plus X'.Modules}
  (a : singleComplexPlus F ⟶ K) (b : singleComplexPlus ((pullback g).obj F) ⟶ L)
  (θ : K ⟶ (pushforward g).mapCochainComplexPlus.obj L)

/-- The map `RΓ(X, F) ⟶ RΓ(X', g^* F)` on resolutions. -/
theorem complexToDerivedSections_comp_pullbackSectionsHom
    [IsIso (DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient X.Modules).map a))]
    [IsIso (DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient X'.Modules).map b))]
    (hθ : a.hom.f 0 ≫ θ.hom.f 0 =
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 F).hom ≫
        (pullbackPushforwardAdjunction g).unit.app F ≫
          (pushforward g).map ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 _).inv ≫ b.hom.f 0)) :
    complexToDerivedSections f K a ≫ pullbackSectionsHom f f' g h F =
      DerivedCategory.Q.map (sectionsComplexMap f f' g h θ.hom) ≫
        (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategoryFactors.inv.app _ ≫
          (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategory.map
            (complexToDerivedSections f' L b) :=
  have := isIso_derivedSections_comp f g (sectionsPushforwardIso f f' g h)
  Functor.unit_map_mapDerivedCategory _ a b θ (sectionsPushforwardIso f f' g h) hθ

end AlgebraicGeometry.Scheme.Modules
