import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.Single

/-!
# Right derived functors after an exact functor

If `Q` is exact and preserves injective objects, then `(R^n P)(Q X) ≅ R^n (Q ⋙ P) X`, naturally
in `X`.

## Main definitions

* `ComplementaryLemmas.rightDerivedCompIso`: this isomorphism of functors.
-/

open CategoryTheory Limits

noncomputable section

namespace ComplementaryLemmas

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
  [Abelian C] (Q : A ⥤ B) [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
  [Q.PreservesInjectiveObjects] (P : B ⥤ C) [P.Additive]

/-- The image of an injective resolution under an exact functor that preserves injectives. -/
@[simps cocomplex]
def mapInjectiveResolution {X : A} (J : InjectiveResolution X) :
    InjectiveResolution (Q.obj X) where
  cocomplex := (Q.mapHomologicalComplex _).obj J.cocomplex
  injective n := Q.injective_obj (J.cocomplex.X n)
  ι := ((HomologicalComplex.singleMapHomologicalComplex Q (ComplexShape.up ℕ) 0).inv.app X) ≫
    (Q.mapHomologicalComplex _).map J.ι
  quasiIso := inferInstance

lemma mapInjectiveResolution_ι_f_zero {X : A} (J : InjectiveResolution X) :
    (mapInjectiveResolution Q J).ι.f 0 = Q.map (J.ι.f 0) := by
  have h : ((HomologicalComplex.singleMapHomologicalComplex Q (ComplexShape.up ℕ) 0).inv.app X).f 0
      = 𝟙 (Q.obj X) := by
    rw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
    change 𝟙 (Q.obj X) ≫ Q.map (𝟙 X) = _
    rw [Q.map_id, Category.comp_id]
  change ((HomologicalComplex.singleMapHomologicalComplex Q (ComplexShape.up ℕ) 0).inv.app X).f 0 ≫
    Q.map (J.ι.f 0) = _
  rw [h]
  exact Category.id_comp _

variable [HasInjectiveResolutions A] [HasInjectiveResolutions B]

/-- If `Q` is exact and preserves injectives, then `(R^n P)(Q X) ≅ R^n (Q ⋙ P) X`. -/
def rightDerivedCompIso (n : ℕ) : Q ⋙ P.rightDerived n ≅ (Q ⋙ P).rightDerived n :=
  NatIso.ofComponents (fun X ↦
      (mapInjectiveResolution Q (injectiveResolution X)).isoRightDerivedObj P n ≪≫
      (HomologicalComplex.homologyFunctor C _ n).mapIso
        ((Functor.mapHomologicalComplexCompIso (Iso.refl (Q ⋙ P)) (ComplexShape.up ℕ)).app
          (injectiveResolution X).cocomplex) ≪≫
      ((injectiveResolution X).isoRightDerivedObj (Q ⋙ P) n).symm) fun {X Y} f ↦ by
    have h1 := InjectiveResolution.isoRightDerivedObj_hom_naturality (Q.map f)
      (mapInjectiveResolution Q (injectiveResolution X))
      (mapInjectiveResolution Q (injectiveResolution Y))
      ((Q.mapHomologicalComplex _).map (InjectiveResolution.desc f _ _)) (by
        rw [mapInjectiveResolution_ι_f_zero, mapInjectiveResolution_ι_f_zero]
        exact (Q.map_comp _ _).symm.trans ((congrArg Q.map
          (InjectiveResolution.desc_commutes_zero f _ _)).trans (Q.map_comp _ _))) P n
    have h2 := InjectiveResolution.isoRightDerivedObj_inv_naturality f
      (injectiveResolution X) (injectiveResolution Y) (InjectiveResolution.desc f _ _)
        (InjectiveResolution.desc_commutes_zero f _ _) (Q ⋙ P) n
    have h3 := (HomologicalComplex.homologyFunctor C _ n).congr_map
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (Q ⋙ P)) (ComplexShape.up ℕ)).hom.naturality
        (InjectiveResolution.desc f (injectiveResolution Y) (injectiveResolution X)))
    rw [Functor.map_comp, Functor.map_comp] at h3
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, h2]
    rw [Functor.comp_map, reassoc_of% h1]
    congr 1
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h3).trans (Category.assoc _ _ _))

/-- Isomorphic functors have isomorphic right derived functors. -/
@[simps]
def rightDerivedMapIso {P P' : B ⥤ C} [P.Additive] [P'.Additive] (e : P ≅ P') (n : ℕ) :
    P.rightDerived n ≅ P'.rightDerived n where
  hom := NatTrans.rightDerived e.hom n
  inv := NatTrans.rightDerived e.inv n
  hom_inv_id := by rw [← NatTrans.rightDerived_comp, e.hom_inv_id, NatTrans.rightDerived_id]
  inv_hom_id := by rw [← NatTrans.rightDerived_comp, e.inv_hom_id, NatTrans.rightDerived_id]

end ComplementaryLemmas
