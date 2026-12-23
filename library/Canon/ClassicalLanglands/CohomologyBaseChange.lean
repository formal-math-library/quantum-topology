import Canon.ClassicalLanglands.CoherentCohomology
import Canon.ClassicalLanglands.DerivedExtendScalars
import Canon.Lemmas.ClassicalLanglands.FlasqueModules
import Canon.Lemmas.ClassicalLanglands.RightDerivedComposition
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-!
# The base change map in coherent cohomology

For a commutative square of `g : X' ⟶ X` over `Spec φ : Spec A' ⟶ Spec A` and an `O_X`-module
`F`, this file constructs the natural map `RΓ(X, F) ⊗^L_A A' ⟶ RΓ(X', g^* F)`. It is adjoint to
the composite of `RΓ(X, F) ⟶ RΓ(X, g_* g^* F) ⟶ RΓ(X, Rg_* g^* F)` with the identification of
the last object with `RΓ(X', g^* F)`, restricted to `A`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.sectionsPushforwardIso`: `Γ(X, g_* N) = Γ(X', N)`.
* `AlgebraicGeometry.Scheme.Modules.derivedBaseChangeMap`: the map
  `RΓ(X, F) ⊗^L_A A' ⟶ RΓ(X', g^* F)`.
-/

universe w₁ w₂ w₃ w₄ u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Modules

variable {A A' : CommRingCat.{u}} {φ : A ⟶ A'} {X X' : Scheme.{u}} (f : X ⟶ Spec A)
  (f' : X' ⟶ Spec A') (g : X' ⟶ X)

/-- Global sections of a pushforward from `Spec A'` to `Spec A` are the global sections with
scalars restricted. -/
noncomputable def pushforwardSpecSectionsIso (φ : A ⟶ A') :
    pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor (R := A) ≅
      moduleSpecΓFunctor (R := A') ⋙ ModuleCat.restrictScalars.{u} φ.hom :=
  let e := Functor.isoWhiskerRight (pushforwardCompModulesSpecToSheafIso φ)
    (TopCat.Sheaf.forget _ _ ⋙ (evaluation _ _).obj (.op ⊤))
  NatIso.ofComponents (fun M ↦ e.app M) (fun u ↦ e.hom.naturality u)

/-- Global sections of `g_* N` on `X` are those of `N` on `X'`, with scalars restricted to `A`. -/
noncomputable def sectionsPushforwardIso (h : g ≫ f = f' ≫ Spec.map φ) :
    pushforward g ⋙ sectionsFunctor f ≅
      sectionsFunctor f' ⋙ ModuleCat.restrictScalars.{u} φ.hom :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (pushforwardComp g f ≪≫ pushforwardCongr h ≪≫
      (pushforwardComp f' (Spec.map φ)).symm) moduleSpecΓFunctor ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (pushforward f') (pushforwardSpecSectionsIso φ) ≪≫
    (Functor.associator _ _ _).symm

variable [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w₃} X'.Modules] [HasDerivedCategory.{w₄} (ModuleCat.{u} A')]

omit [HasDerivedCategory.{w₄} (ModuleCat.{u} A')] in
/-- Derived global sections of the derived pushforward agree with the right derived functor of
the composite, as pushforwards of injective modules are flasque. -/
theorem isIso_derivedSections_comp {H : X'.Modules ⥤ ModuleCat.{u} A} [H.Additive]
    (e : pushforward g ⋙ sectionsFunctor f ≅ H) :
    IsIso (Functor.rightDerivedPlusCompHom e) :=
  Functor.isIso_rightDerivedPlusCompHom e (isAcyclicClass_isFlasque f) fun N _ _ _ h ↦
    isFlasque_of_injective N (g.preimage_mono h)

/-- Restriction of scalars commutes with derived global sections. -/
theorem isIso_derivedSections_restrictScalars :
    IsIso (Functor.rightDerivedPlusCompHom
      (Iso.refl (sectionsFunctor f' ⋙ ModuleCat.restrictScalars.{u} φ.hom))) :=
  Functor.isIso_rightDerivedPlusCompHom _
    (Functor.isAcyclicClass_top (ModuleCat.restrictScalars.{u} φ.hom)) fun _ _ ↦ trivial

/-- The map `RΓ(X, F) ⟶ RΓ(X', g^* F)` of complexes of `A`-modules: the unit of `(g^*, g_*)`,
followed by `g_* ⟶ Rg_*` and by `RΓ(X, Rg_* -) = RΓ(X', -)`. -/
noncomputable def pullbackSectionsHom (h : g ≫ f = f' ≫ Spec.map φ) (F : X.Modules) :
    derivedSectionsObj f F ⟶
      (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategory.obj
        (derivedSectionsObj f' ((pullback g).obj F)) :=
  let H := sectionsFunctor f' ⋙ ModuleCat.restrictScalars.{u} φ.hom
  have := isIso_derivedSections_comp f g (sectionsPushforwardIso f f' g h)
  DerivedCategory.Plus.ι.map
      ((derivedSections f).map
          ((DerivedCategory.Plus.singleFunctor _ 0).map
              ((pullbackPushforwardAdjunction g).unit.app F) ≫
            (pushforward g).toRightDerivedPlusSingle.app ((pullback g).obj F)) ≫
        (inv (Functor.rightDerivedPlusCompHom (sectionsPushforwardIso f f' g h))).app _ ≫
        (Functor.rightDerivedPlusCompHom (Iso.refl H)).app _) ≫
    (ModuleCat.restrictScalars.{u} φ.hom).rightDerivedPlusIsoMapDerivedCategory.hom.app
      ((derivedSections f').obj ((DerivedCategory.Plus.singleFunctor _ 0).obj ((pullback g).obj F)))

/-- The base change map `RΓ(X, F) ⊗^L_A A' ⟶ RΓ(X', g^* F)` of a commutative square of
`g : X' ⟶ X` over `Spec A' ⟶ Spec A`: the adjoint of `RΓ(X, F) ⟶ RΓ(X', g^* F)`.
See more: Grothendieck–Dieudonné, EGA III, 7.7 (standard) -/
noncomputable def derivedBaseChangeMap (h : g ≫ f = f' ≫ Spec.map φ) (F : X.Modules) :
    (ModuleCat.derivedExtendScalars φ).obj (derivedSectionsObj f F) ⟶
      derivedSectionsObj f' ((pullback g).obj F) :=
  ((ModuleCat.derivedExtendScalarsAdj φ).homEquiv _ _).symm (pullbackSectionsHom f f' g h F)

end AlgebraicGeometry.Scheme.Modules
