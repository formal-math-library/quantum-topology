import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.DerivedPullback
import Canon.Lemmas.ClassicalLanglands.DerivedAdjunction
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# The direct image along a map of rings

The direct image of derived categories along a map `φ : R → S` of commutative rings is restriction
of scalars. It is right adjoint to the derived inverse image.
-/

universe w w' u

open CategoryTheory Limits MonoidalCategory HomologicalComplex

noncomputable section

namespace ComplementaryLemmas.TensorComplexes

section Adjunction

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C}

/-- Two functors are adjoint if there is a natural map `X ⟶ G (F X)` through which every map
`X ⟶ G Y` factors uniquely. -/
def adjunctionOfUnit (η : 𝟭 C ⟶ F ⋙ G)
    (h : ∀ X Y, Function.Bijective fun g : F.obj X ⟶ Y => η.app X ≫ G.map g) : F ⊣ G :=
  .mkOfHomEquiv
    { homEquiv X Y := Equiv.ofBijective _ (h X Y)
      homEquiv_naturality_left_symm {X X' Y} f g := (h X Y).1 <| by
        have h₁ := Equiv.ofBijective_apply_symm_apply _ (h X Y) (f ≫ g)
        have h₂ := Equiv.ofBijective_apply_symm_apply _ (h X' Y) g
        have h₃ := η.naturality f
        dsimp at h₁ h₂ h₃ ⊢
        rw [h₁, G.map_comp, ← Category.assoc, ← h₃, Category.assoc, h₂]
      homEquiv_naturality_right {X Y Y'} f g := by
        simp }

/-- If every map `X ⟶ G Y` factors uniquely through a natural map `X ⟶ G (F X)`, the same holds for
isomorphic `X`. -/
lemma bijective_unit_comp_of_iso (η : 𝟭 C ⟶ F ⋙ G) {X X' : C} (e : X ≅ X') (Y : D)
    (h : Function.Bijective fun g : F.obj X ⟶ Y => η.app X ≫ G.map g) :
    Function.Bijective fun g : F.obj X' ⟶ Y => η.app X' ≫ G.map g := by
  refine (iff_of_eq (congrArg Function.Bijective (funext fun g => ?_))).2
    ((e.homFromEquiv.bijective.comp h).comp (F.mapIso e).symm.homFromEquiv.bijective)
  have := η.naturality e.hom
  dsimp [Iso.homFromEquiv] at this ⊢
  rw [G.map_comp, ← Category.assoc (η.app X), ← this]
  simp

end Adjunction

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} S)]

/-- The direct image along a map of rings. -/
abbrev derivedPush : DerivedCategory (ModuleCat.{u} S) ⥤ DerivedCategory (ModuleCat.{u} R) :=
  (ModuleCat.restrictScalars φ).mapDerivedCategory

/-- The map from a K-flat complex to the restriction of its extension. -/
def kFlatUnit : kFlatQ R ⟶ (kFlatExtend φ ⋙ kFlatQ S) ⋙ derivedPush φ where
  app K := (ModuleCat.extendRestrictScalarsAdj φ).derivedUnitAt K.obj
  naturality K L f := by
    have h := (ModuleCat.extendRestrictScalarsAdj φ).derivedUnitAt_comp
      (((ModuleCat.extendScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom)
    refine Eq.trans ?_ h.symm
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    refine (DerivedCategory.Q.map_comp _ _).symm.trans (congrArg _ ?_)
    ext n : 1
    refine ((ModuleCat.extendRestrictScalarsAdj φ).homEquiv_naturality_left _ _).symm.trans ?_
    exact congrArg _ (Category.comp_id _)

/-- The map from an object to the direct image of its inverse image. -/
def derivedUnit : 𝟭 (DerivedCategory (ModuleCat.{u} R)) ⟶ derivedPull φ ⋙ derivedPush φ :=
  Localization.liftNatTrans (kFlatQ R) (kFlatQuasiIso R) (kFlatQ R)
    ((kFlatExtend φ ⋙ kFlatQ S) ⋙ derivedPush φ) _ _ (kFlatUnit φ)

/-- The unit at a K-flat complex. -/
lemma derivedUnit_app (K : (kFlat R).FullSubcategory) :
    (derivedUnit φ).app ((kFlatQ R).obj K) =
      (ModuleCat.extendRestrictScalarsAdj φ).derivedUnitAt K.obj ≫ (derivedPush φ).map
        ((Localization.Lifting.iso (kFlatQ R) (kFlatQuasiIso R) (kFlatExtend φ ⋙ kFlatQ S)
          (derivedPull φ)).inv.app K) := by
  refine (Localization.liftNatTrans_app _ _ _ _ _ _ _ K).trans ?_
  exact Category.id_comp _

/-- Every map from a K-projective K-flat complex to a direct image factors uniquely through the
unit. -/
lemma bijective_derivedUnit_comp_kFlat (P : (kFlat R).FullSubcategory) [P.obj.IsKProjective]
    (Y : DerivedCategory (ModuleCat.{u} S)) :
    Function.Bijective fun g : (derivedPull φ).obj ((kFlatQ R).obj P) ⟶ Y =>
      (derivedUnit φ).app ((kFlatQ R).obj P) ≫ (derivedPush φ).map g := by
  let i := (Localization.Lifting.iso (kFlatQ R) (kFlatQuasiIso R) (kFlatExtend φ ⋙ kFlatQ S)
    (derivedPull φ)).app P
  refine (iff_of_eq (congrArg Function.Bijective (funext fun g => ?_))).2
    (((ModuleCat.extendRestrictScalarsAdj φ).bijective_derivedUnitAt_comp P.obj Y).comp
      (i.homFromEquiv (Z := Y)).bijective)
  refine (congrArg (· ≫ (derivedPush φ).map g) (derivedUnit_app φ P)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((derivedPush φ).map_comp _ _).symm)

/-- Every map from an object to a direct image factors uniquely through the unit. -/
lemma bijective_derivedUnit_comp (X : DerivedCategory (ModuleCat.{u} R))
    (Y : DerivedCategory (ModuleCat.{u} S)) :
    Function.Bijective fun g : (derivedPull φ).obj X ⟶ Y =>
      (derivedUnit φ).app X ≫ (derivedPush φ).map g := by
  let K := DerivedCategory.Q.objPreimage X
  let P := (kFlatResolution R).obj K
  have : P.obj.IsKProjective := CochainComplex.SemifreeResolution.isKProjective_complex K
  let p : P.obj ⟶ K := (CochainComplex.SemifreeResolution.augmentation R).app K
  have : QuasiIso p := CochainComplex.SemifreeResolution.quasiIso_augmentation_app R K
  exact bijective_unit_comp_of_iso _
    (asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso X) Y
    (bijective_derivedUnit_comp_kFlat φ P Y)

/-- The derived inverse image is left adjoint to the direct image. -/
def derivedAdjunction : derivedPull φ ⊣ derivedPush φ :=
  adjunctionOfUnit (derivedUnit φ) (bijective_derivedUnit_comp φ)

/-- The derived inverse image commutes with shifts. -/
@[implicit_reducible]
def derivedPullCommShift : (derivedPull φ).CommShift ℤ :=
  (derivedAdjunction φ).leftAdjointCommShift ℤ

attribute [local instance] derivedPullCommShift

/-- The derived inverse image is triangulated, and so is its adjunction with the direct image. -/
lemma derivedAdjunction_isTriangulated : (derivedAdjunction φ).IsTriangulated :=
  have := (derivedAdjunction φ).commShift_of_rightAdjoint ℤ
  .mk'' _

end ComplementaryLemmas.TensorComplexes
