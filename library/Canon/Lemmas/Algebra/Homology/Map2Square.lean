import Canon.Lemmas.Algebra.Homology.Map2CochainComplex
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Bifunctors on complexes in a square of additive functors

An isomorphism between a bifunctor read along additive functors in both variables and a bifunctor
followed by an additive functor that preserves direct sums gives one of the total complexes.

## Main results

* `CategoryTheory.Functor.map₂CochainComplexSquareIso`
* `CategoryTheory.Functor.nonempty_map₂_derived_iso_of_square`: the values of the bifunctors
  induced on derived categories.
-/

open CategoryTheory Limits HomologicalComplex ComplexShape

noncomputable section

namespace CategoryTheory.Functor

variable {C₁ C₂ D C₁' C₂' D' : Type*} [Category* C₁] [Category* C₂] [Category* D] [Category* C₁']
  [Category* C₂'] [Category* D'] [Preadditive C₁] [Preadditive C₂] [Preadditive D]
  [Preadditive C₁'] [Preadditive C₂'] [Preadditive D']
  [∀ K : HomologicalComplex₂ D (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ D' (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  {r₁ : C₁ ⥤ C₁'} [r₁.Additive] {r₂ : C₂ ⥤ C₂'} [r₂.Additive] {G : D ⥤ D'} [G.Additive]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) G]
  {F : C₁ ⥤ C₂ ⥤ D} [F.Additive] [∀ X, (F.obj X).Additive]
  {F' : C₁' ⥤ C₂' ⥤ D'} [F'.Additive] [∀ X, (F'.obj X).Additive]

instance (M : C₁) : ((r₁ ⋙ F' ⋙ (whiskeringLeft _ _ _).obj r₂).obj M).Additive :=
  inferInstanceAs (r₂ ⋙ F'.obj (r₁.obj M)).Additive

/-- **The total complex of a bifunctor in a square.** -/
def map₂CochainComplexSquareIso
    (e : r₁ ⋙ F' ⋙ (whiskeringLeft _ _ _).obj r₂ ≅ F ⋙ (whiskeringRight _ _ _).obj G)
    (K : CochainComplex C₁ ℤ) (L : CochainComplex C₂ ℤ) :
    (F'.map₂CochainComplex.obj ((r₁.mapHomologicalComplex (up ℤ)).obj K)).obj
        ((r₂.mapHomologicalComplex (up ℤ)).obj L) ≅
      (G.mapHomologicalComplex (up ℤ)).obj ((F.map₂CochainComplex.obj K).obj L) :=
  haveI : (r₁ ⋙ F' ⋙ (whiskeringLeft _ _ _).obj r₂).Additive := Functor.additive_of_iso e.symm
  ((Functor.map₂CochainComplexMapIso e).app K).app L ≪≫
    ((Functor.map₂CochainComplexCompIso F G).app K).app L

section Derived

variable {A₁ A₂ B A₁' A₂' B' : Type*} [Category* A₁] [Category* A₂] [Category* B] [Category* A₁']
  [Category* A₂'] [Category* B'] [Abelian A₁] [Abelian A₂] [Abelian B] [Abelian A₁'] [Abelian A₂']
  [Abelian B'] [HasDerivedCategory A₁] [HasDerivedCategory A₂] [HasDerivedCategory B]
  [HasDerivedCategory A₁'] [HasDerivedCategory A₂'] [HasDerivedCategory B']
  [∀ K : HomologicalComplex₂ B (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  [∀ K : HomologicalComplex₂ B' (up ℤ) (up ℤ), K.HasTotal (up ℤ)]
  {s₁ : A₁ ⥤ A₁'} [s₁.Additive] [PreservesFiniteLimits s₁] [PreservesFiniteColimits s₁]
  {s₂ : A₂ ⥤ A₂'} [s₂.Additive] [PreservesFiniteLimits s₂] [PreservesFiniteColimits s₂]
  {H : B ⥤ B'} [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) H]
  {E : A₁ ⥤ A₂ ⥤ B} [E.Additive] [∀ X, (E.obj X).Additive]
  {E' : A₁' ⥤ A₂' ⥤ B'} [E'.Additive] [∀ X, (E'.obj X).Additive]
  (LE : DerivedCategory A₁ ⥤ DerivedCategory A₂ ⥤ DerivedCategory B)
  [Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
    (quasiIso A₁ (up ℤ)) (quasiIso A₂ (up ℤ))
    (E.map₂CochainComplex ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q) LE]
  (LE' : DerivedCategory A₁' ⥤ DerivedCategory A₂' ⥤ DerivedCategory B')
  [Localization.Lifting₂ DerivedCategory.Q DerivedCategory.Q
    (quasiIso A₁' (up ℤ)) (quasiIso A₂' (up ℤ))
    (E'.map₂CochainComplex ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q) LE']

/-- **The values of the induced bifunctors on derived categories in a square.** -/
theorem nonempty_map₂_derived_iso_of_square
    (e : s₁ ⋙ E' ⋙ (whiskeringLeft _ _ _).obj s₂ ≅ E ⋙ (whiskeringRight _ _ _).obj H)
    (A : DerivedCategory A₁) (B₂ : DerivedCategory A₂) :
    Nonempty ((LE'.obj (s₁.mapDerivedCategory.obj A)).obj (s₂.mapDerivedCategory.obj B₂) ≅
      H.mapDerivedCategory.obj ((LE.obj A).obj B₂)) := by
  let K := DerivedCategory.Q.objPreimage A
  let L := DerivedCategory.Q.objPreimage B₂
  let eA : DerivedCategory.Q.obj K ≅ A := DerivedCategory.Q.objObjPreimageIso A
  let eB : DerivedCategory.Q.obj L ≅ B₂ := DerivedCategory.Q.objObjPreimageIso B₂
  let K' := (s₁.mapHomologicalComplex (up ℤ)).obj K
  let L' := (s₂.mapHomologicalComplex (up ℤ)).obj L
  let fA : s₁.mapDerivedCategory.obj A ≅ DerivedCategory.Q.obj K' :=
    s₁.mapDerivedCategory.mapIso eA.symm ≪≫ s₁.mapDerivedCategoryFactors.app K
  let fB : s₂.mapDerivedCategory.obj B₂ ≅ DerivedCategory.Q.obj L' :=
    s₂.mapDerivedCategory.mapIso eB.symm ≪≫ s₂.mapDerivedCategoryFactors.app L
  let l := Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
    (quasiIso A₁ (up ℤ)) (quasiIso A₂ (up ℤ))
    (E.map₂CochainComplex ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q) LE
  let l' := Localization.Lifting₂.iso DerivedCategory.Q DerivedCategory.Q
    (quasiIso A₁' (up ℤ)) (quasiIso A₂' (up ℤ))
    (E'.map₂CochainComplex ⋙ (whiskeringRight _ _ _).obj DerivedCategory.Q) LE'
  exact ⟨(LE'.mapIso fA).app _ ≪≫ (LE'.obj _).mapIso fB ≪≫ (l'.app K').app L' ≪≫
    DerivedCategory.Q.mapIso (map₂CochainComplexSquareIso e K L) ≪≫
    (H.mapDerivedCategoryFactors.app _).symm ≪≫
    H.mapDerivedCategory.mapIso (((l.app K).app L).symm ≪≫
      (LE.mapIso eA).app _ ≪≫ (LE.obj _).mapIso eB)⟩

end Derived

end CategoryTheory.Functor

end
