/-
The slide of a torus to the first input is a map of right modules.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.ReopenedSegment
import Canon.Lemmas.BordismPresentation.Presentation.Planar.ActShift
import Canon.Lemmas.BordismPresentation.Presentation.Planar.CopantsLinear
import Canon.Lemmas.BordismPresentation.Presentation.Planar.ModuleAssoc
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The slide to the first input is a map of right modules

By the pentagon, `iotaL : m ≫ T ≅ (T ⊗ 1) ≫ m` is compatible with the associator: on three
inputs, sliding the torus after reassociating is sliding it twice, then reassociating.  Hence it
is a map of right modules.

## Main definitions

* `Planar.tensoredSlide`, `rightModuleCell`: a slide tensored with an identity, and carried to the
  multiplication on the right.

## Main results

* `Planar.iotaL_assoc`, `rightModuleCell_iotaL`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Planar

section Carried

variable {B : Type u} [Bicategory.{w, v} B]

/-- A comparison carried past an inverse equivalence, followed by the equivalence. -/
theorem carriedShift_whiskerRight {X X' Y Y' : B} {T : X ⟶ Y} {h' : X' ⟶ Y'} {A₀ : Y ⟶ Y'}
    {A₁ : Y' ⟶ Y} {I₀ : X ⟶ X'} {I₁ : X' ⟶ X} (unitA : 𝟙 Y ≅ A₀ ≫ A₁)
    (counitA : A₁ ≫ A₀ ≅ 𝟙 Y') (counitI : I₁ ≫ I₀ ≅ 𝟙 X') (nat : T ≫ A₀ ≅ I₀ ≫ h')
    (hA : leftZigzag unitA.hom counitA.hom = (λ_ A₀).hom ≫ (ρ_ A₀).inv) :
    𝟙 (h' ≫ A₁ ≫ A₀) ⊗≫ (carriedShift unitA counitI nat).hom ▷ A₀ ⊗≫ I₁ ◁ nat.hom ⊗≫
        𝟙 ((I₁ ≫ I₀) ≫ h') =
      𝟙 _ ⊗≫ h' ◁ counitA.hom ⊗≫ counitI.inv ▷ h' ⊗≫ 𝟙 _ := by
  have hA' : 𝟙 ((A₀ ≫ A₁) ≫ A₀) ⊗≫ unitA.inv ▷ A₀ ⊗≫ 𝟙 A₀ =
      𝟙 _ ⊗≫ A₀ ◁ counitA.hom ⊗≫ 𝟙 A₀ := by
    calc _ = 𝟙 _ ⊗≫ unitA.inv ▷ A₀ ⊗≫ ((λ_ A₀).hom ≫ (ρ_ A₀).inv) ⊗≫ 𝟙 A₀ := by bicategory
      _ = 𝟙 _ ⊗≫ (unitA.inv ≫ unitA.hom) ▷ A₀ ⊗≫ A₀ ◁ counitA.hom ⊗≫ 𝟙 A₀ := by
          rw [← hA]; simp only [leftZigzag]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  simp only [carriedShift, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ counitI.inv ▷ (h' ≫ A₁ ≫ A₀) ⊗≫ I₁ ◁ nat.inv ▷ (A₁ ≫ A₀) ⊗≫
        (I₁ ≫ T) ◁ (𝟙 ((A₀ ≫ A₁) ≫ A₀) ⊗≫ unitA.inv ▷ A₀ ⊗≫ 𝟙 A₀) ⊗≫
        I₁ ◁ nat.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ counitI.inv ▷ (h' ≫ A₁ ≫ A₀) ⊗≫
        I₁ ◁ (nat.inv ▷ (A₁ ≫ A₀) ≫ (T ≫ A₀) ◁ counitA.hom) ⊗≫
        I₁ ◁ nat.hom ⊗≫ 𝟙 _ := by rw [hA']; bicategory
    _ = 𝟙 _ ⊗≫ (counitI.inv ▷ (h' ≫ A₁ ≫ A₀) ≫ (I₁ ≫ I₀) ◁ (h' ◁ counitA.hom)) ⊗≫
        I₁ ◁ (nat.inv ≫ nat.hom) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = _ := by rw [← whisker_exchange, Iso.inv_hom_id]; bicategory

end Carried

section Module

variable {B : Type u} [Bicategory.{w, v} B] (S : TensorAssociator B) {A : B}
  (m : S.tensorObj A A ⟶ A) {P : A ⟶ A}
  (ι : m ≫ P ≅ S.tensorHom P (𝟙 A) ≫ m)

/-- A slide through `m`, tensored with an identity. -/
def tensoredSlide :
    S.tensorHom m (𝟙 A) ≫ S.tensorHom P (𝟙 A) ≅
      S.tensorHom (S.tensorHom P (𝟙 A)) (𝟙 A) ≫ S.tensorHom m (𝟙 A) :=
  (S.tensorCompRight m P A).symm ≪≫ S.tensorHomIso ι (Iso.refl _) ≪≫
    S.tensorCompRight _ m A

/-- The slide carried to the right multiplication on three inputs: the naturality of the inverse
associator, then the slide tensored with an identity. -/
def rightModuleCell :
    S.tensorHom P (𝟙 (S.tensorObj A A)) ≫ S.assocInvApp A A A ≫ S.tensorHom m (𝟙 A) ≅
      S.assocInvApp A A A ≫ S.tensorHom m (𝟙 A) ≫ S.tensorHom P (𝟙 A) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (carriedShift (S.assocUnitIso A A A)
    (S.assocCounitIso A A A) (assocShift S P A A)) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (tensoredSlide S m ι).symm

/-- A slide compatible with an associator is a map of right modules. -/
theorem rightModuleCell_spec
    (α : S.tensorHom m (𝟙 A) ≫ m ≅ S.assocApp A A A ≫ S.tensorHom (𝟙 A) m ≫ m)
    (hι : 𝟙 ((S.tensorHom m (𝟙 A) ≫ m) ≫ P) ⊗≫ α.hom ▷ P ⊗≫
        (S.assocApp A A A ≫ S.tensorHom (𝟙 A) m) ◁ ι.hom ⊗≫
          𝟙 (((S.assocApp A A A ≫ S.tensorHom (𝟙 A) m) ≫ S.tensorHom P (𝟙 A)) ≫ m) =
      𝟙 _ ⊗≫ S.tensorHom m (𝟙 A) ◁ ι.hom ⊗≫ (tensoredSlide S m ι).hom ▷ m ⊗≫
        S.tensorHom (S.tensorHom P (𝟙 A)) (𝟙 A) ◁ α.hom ⊗≫
          (actShift S P m).hom ▷ m ⊗≫ 𝟙 _) :
    (rightModuleCell S m ι).hom ▷ m =
      𝟙 _ ⊗≫ S.tensorHom P (𝟙 (S.tensorObj A A)) ◁ (Pseudomonoid.assocInv m α).inv ⊗≫
        (S.tensorInterchange P m).hom ▷ m ⊗≫ S.tensorHom (𝟙 A) m ◁ ι.inv ⊗≫
          (Pseudomonoid.assocInv m α).hom ▷ P ⊗≫
            (S.assocInvApp A A A ≫ S.tensorHom m (𝟙 A)) ◁ ι.hom ⊗≫ 𝟙 _ := by
  let n₁ := S.tensorHom m (𝟙 A)
  let a := S.assocApp A A A
  let b := S.assocInvApp A A A
  let n := S.tensorHom (𝟙 A) m
  let P' := S.tensorHom P (𝟙 (S.tensorObj A A))
  let T := S.tensorHom (S.tensorHom P (𝟙 A)) (𝟙 A)
  let κ := S.assocCounitIso A A A
  let c := carriedShift (S.assocUnitIso A A A) κ (assocShift S P A A)
  let t := tensoredSlide S m ι
  have hι' : 𝟙 (((a ≫ n) ≫ m) ≫ P) ⊗≫ α.inv ▷ P ⊗≫ n₁ ◁ ι.hom ⊗≫
      𝟙 ((n₁ ≫ S.tensorHom P (𝟙 A)) ≫ m) =
    𝟙 _ ⊗≫ (a ≫ n) ◁ ι.hom ⊗≫ (actShift S P m).inv ▷ m ⊗≫ T ◁ α.inv ⊗≫ t.inv ▷ m ⊗≫ 𝟙 _ := by
    symm
    calc _ = 𝟙 _ ⊗≫ (α.inv ≫ α.hom) ▷ P ⊗≫ (a ≫ n) ◁ ι.hom ⊗≫
          (actShift S P m).inv ▷ m ⊗≫ T ◁ α.inv ⊗≫ t.inv ▷ m ⊗≫ 𝟙 _ := by
          rw [Iso.inv_hom_id]; bicategory
      _ = 𝟙 _ ⊗≫ α.inv ▷ P ⊗≫ (𝟙 ((n₁ ≫ m) ≫ P) ⊗≫ α.hom ▷ P ⊗≫ (a ≫ n) ◁ ι.hom ⊗≫
            𝟙 (((a ≫ n) ≫ S.tensorHom P (𝟙 A)) ≫ m)) ⊗≫
          (actShift S P m).inv ▷ m ⊗≫ T ◁ α.inv ⊗≫ t.inv ▷ m ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ α.inv ▷ P ⊗≫ n₁ ◁ ι.hom ⊗≫ t.hom ▷ m ⊗≫ T ◁ α.hom ⊗≫
          ((actShift S P m).hom ≫ (actShift S P m).inv) ▷ m ⊗≫ T ◁ α.inv ⊗≫ t.inv ▷ m ⊗≫
            𝟙 _ := by rw [hι]; bicategory
      _ = 𝟙 _ ⊗≫ α.inv ▷ P ⊗≫ n₁ ◁ ι.hom ⊗≫ t.hom ▷ m ⊗≫ T ◁ (α.hom ≫ α.inv) ⊗≫
          t.inv ▷ m ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
      _ = 𝟙 _ ⊗≫ α.inv ▷ P ⊗≫ n₁ ◁ ι.hom ⊗≫ (t.hom ≫ t.inv) ▷ m ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  have hc := carriedShift_whiskerRight (S.assocUnitIso A A A) κ κ (assocShift S P A A)
    (S.assocAdjunction A A A).left_triangle
  have hc' : 𝟙 (P' ≫ b ≫ a) ⊗≫ c.hom ▷ a ⊗≫ 𝟙 (b ≫ T ≫ a) =
      𝟙 _ ⊗≫ P' ◁ κ.hom ⊗≫ κ.inv ▷ P' ⊗≫ b ◁ (assocShift S P A A).inv ⊗≫ 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ c.hom ▷ a ⊗≫
          b ◁ ((assocShift S P A A).hom ≫ (assocShift S P A A).inv) ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id]; bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 (P' ≫ b ≫ a) ⊗≫ c.hom ▷ a ⊗≫ b ◁ (assocShift S P A A).hom ⊗≫
            𝟙 ((b ≫ a) ≫ P')) ⊗≫ b ◁ (assocShift S P A A).inv ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [hc]; bicategory
  symm
  simp only [Pseudomonoid.assocInv, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  calc _ = 𝟙 _ ⊗≫ (P' ≫ b) ◁ α.hom ⊗≫ P' ◁ κ.hom ▷ (n ≫ m) ⊗≫
        (S.tensorInterchange P m).hom ▷ m ⊗≫
        ((n ◁ ι.inv) ⊗≫ κ.inv ▷ (n ≫ m ≫ P)) ⊗≫
        b ◁ (𝟙 (((a ≫ n) ≫ m) ≫ P) ⊗≫ α.inv ▷ P ⊗≫ n₁ ◁ ι.hom ⊗≫
          𝟙 ((n₁ ≫ S.tensorHom P (𝟙 A)) ≫ m)) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (P' ≫ b) ◁ α.hom ⊗≫ P' ◁ κ.hom ▷ (n ≫ m) ⊗≫
        (S.tensorInterchange P m).hom ▷ m ⊗≫
        (𝟙 (S.tensorObj A (S.tensorObj A A)) ◁ (n ◁ ι.inv) ≫ κ.inv ▷ (n ≫ m ≫ P)) ⊗≫
        (b ≫ a ≫ n) ◁ ι.hom ⊗≫ b ◁ (actShift S P m).inv ▷ m ⊗≫
          (b ≫ T) ◁ α.inv ⊗≫ b ◁ t.inv ▷ m ⊗≫ 𝟙 _ := by rw [hι']; bicategory
    _ = 𝟙 _ ⊗≫ (P' ≫ b) ◁ α.hom ⊗≫ P' ◁ κ.hom ▷ (n ≫ m) ⊗≫
        (S.tensorInterchange P m).hom ▷ m ⊗≫ κ.inv ▷ (n ≫ S.tensorHom P (𝟙 A) ≫ m) ⊗≫
        ((b ≫ a) ≫ n) ◁ (ι.inv ≫ ι.hom) ⊗≫ b ◁ (actShift S P m).inv ▷ m ⊗≫
          (b ≫ T) ◁ α.inv ⊗≫ b ◁ t.inv ▷ m ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (P' ≫ b) ◁ α.hom ⊗≫ P' ◁ κ.hom ▷ (n ≫ m) ⊗≫
        (𝟙 (S.tensorObj A (S.tensorObj A A)) ◁ (S.tensorInterchange P m).hom ≫
          κ.inv ▷ (n ≫ S.tensorHom P (𝟙 A))) ▷ m ⊗≫
        b ◁ (actShift S P m).inv ▷ m ⊗≫
          (b ≫ T) ◁ α.inv ⊗≫ b ◁ t.inv ▷ m ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ (P' ≫ b) ◁ α.hom ⊗≫ P' ◁ κ.hom ▷ (n ≫ m) ⊗≫
        κ.inv ▷ ((P' ≫ n) ≫ m) ⊗≫
        (b ≫ a) ◁ ((S.tensorInterchange P m).hom ≫ (S.tensorInterchange P m).inv) ▷ m ⊗≫
        b ◁ (assocShift S P A A).inv ▷ (n ≫ m) ⊗≫
          (b ≫ T) ◁ α.inv ⊗≫ b ◁ t.inv ▷ m ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        simp only [actShift, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
        bicategory
    _ = 𝟙 _ ⊗≫ (P' ≫ b) ◁ α.hom ⊗≫
        (𝟙 (P' ≫ b ≫ a) ⊗≫ P' ◁ κ.hom ⊗≫ κ.inv ▷ P' ⊗≫
          b ◁ (assocShift S P A A).inv ⊗≫ 𝟙 (b ≫ T ≫ a)) ▷ (n ≫ m) ⊗≫
          (b ≫ T) ◁ α.inv ⊗≫ b ◁ t.inv ▷ m ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ ((P' ≫ b) ◁ α.hom ≫ c.hom ▷ (a ≫ n ≫ m)) ⊗≫
          (b ≫ T) ◁ α.inv ⊗≫ b ◁ t.inv ▷ m ⊗≫ 𝟙 _ := by rw [← hc']; bicategory
    _ = 𝟙 _ ⊗≫ c.hom ▷ (n₁ ≫ m) ⊗≫ (b ≫ T) ◁ (α.hom ≫ α.inv) ⊗≫
          b ◁ t.inv ▷ m ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = _ := by
        rw [Iso.hom_inv_id]
        simp only [rightModuleCell, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom]
        bicategory

end Module

section Torus

open MappingClass MappingClass.Position

/-- The comparison of stacked multiplications, as an interchange of a multiplication and
`a ≫ (1 ⊗ m)`. -/
theorem pentagonSwap_eq {B : Type u} [Bicategory.{w, v} B] (S : TensorAssociator B) {A : B}
    (m : S.tensorObj A A ⟶ A) :
    pentagonSwap S m =
      whiskerRightIso (whiskerLeftIso (S.assocApp (S.tensorObj A A) A A)
          (S.tensorHomIso (S.tensorIdIso A A) (Iso.refl m))) (S.tensorHom m (𝟙 A)) ≪≫
        (actShift S m m).symm := by
  refine Iso.ext ?_
  simp only [pentagonSwap, actShift, assocShift, TensorAssociator.tensorInterchange₂,
    TensorAssociator.tensorHomIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv,
    Iso.refl_hom, Iso.refl_inv]
  bicategory

variable {N : SymMonBicat.{w, v, u}} {D : ModularObjectData N}

/-- The tensored slide of the right Frobeniusator is the slide of the tensored seam. -/
theorem tensoredSlide_iotaL (h : D.IsRibbon) :
    (tensoredSlide N.monoidal.toTensorAssociator D.mul (iotaL h)).hom =
      N.monoidal.tensorHom D.mul (𝟙 D.obj) ◁
          (N.monoidal.tensorCompRight D.comul D.mul D.obj).hom ≫
        (moduleSlide ((N.monoidal.tensorCompRight (N.monoidal.tensorHom D.comul (𝟙 D.obj))
              (N.monoidal.assocApp D.obj D.obj D.obj ≫
                N.monoidal.tensorHom (𝟙 D.obj) D.mul) D.obj).symm ≪≫
            N.monoidal.tensorHomIso (frobeniusatorRightIso D (rigidityLaw_of_isRibbon h))
                (Iso.refl (𝟙 D.obj)) ≪≫
              N.monoidal.tensorCompRight D.mul D.comul D.obj)
          (tensoredAssoc N.monoidal.toTensorAssociator D.mul D.assoc).symm).hom ≫
        (tensorCompRightTwice N.monoidal.toTensorAssociator D.comul D.mul D.obj D.obj).inv ▷
          N.monoidal.tensorHom D.mul (𝟙 D.obj) := by
  have hT {X Y : N.carrier} {f g : X ⟶ Y} (i : f ≅ g) :
      (N.monoidal.tensorHomIso i (Iso.refl (𝟙 D.obj))).hom =
        tensorMap₂ N.monoidal.tensor i.hom (𝟙 (𝟙 D.obj)) := rfl
  have hT' {X Y : N.carrier} {f g : X ⟶ Y} (i : f ≅ g) :
      (N.monoidal.tensorHomIso i (Iso.refl (𝟙 D.obj))).inv =
        tensorMap₂ N.monoidal.tensor i.inv (𝟙 (𝟙 D.obj)) := rfl
  simp only [tensoredSlide, tensorCompRightTwice, moduleSlide, iotaL, slide, tensoredAssoc,
    hT, hT', Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  have ha (x : D.obj ⟶ N.monoidal.tensorObj D.obj D.obj) :=
    tensorMap₂_inv_left N.monoidal.toTensorAssociator (X := D.obj) (α_ D.mul x D.mul)
    (N.monoidal.tensorCompRight (D.mul ≫ x) D.mul D.obj ≪≫
      whiskerRightIso (N.monoidal.tensorCompRight D.mul x D.obj) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (N.monoidal.tensorCompRight x D.mul D.obj).symm ≪≫
        (N.monoidal.tensorCompRight D.mul (x ≫ D.mul) D.obj).symm)
    ((tensorMap₂_associator_left N.monoidal.toTensorAssociator D.mul x D.mul).trans (by simp))
  have hb := tensorMap₂_inv_left N.monoidal.toTensorAssociator (X := D.obj)
    (α_ (N.monoidal.tensorHom D.comul (𝟙 D.obj)) (N.monoidal.tensorHom D.mul (𝟙 D.obj)) D.mul)
    (N.monoidal.tensorCompRight _ D.mul D.obj ≪≫
      whiskerRightIso (N.monoidal.tensorCompRight _ _ D.obj) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _
          (N.monoidal.tensorCompRight (N.monoidal.tensorHom D.mul (𝟙 D.obj)) D.mul D.obj).symm ≪≫
        (N.monoidal.tensorCompRight (N.monoidal.tensorHom D.comul (𝟙 D.obj)) _ D.obj).symm)
    ((tensorMap₂_associator_left N.monoidal.toTensorAssociator _ _ _).trans (by simp))
  simp only [tensorMap₂_comp_id, tensorMap₂_whiskerRight_left, tensorMap₂_whiskerLeft_left,
    tensorMap₂_associator_left, ha, hb, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv]
  simp [torus]

/-- **The slide to the first input is compatible with the associator.** -/
theorem iotaL_assoc (h : D.IsRibbon) :
    𝟙 ((N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul) ≫ torus D) ⊗≫ D.assoc.hom ▷ torus D ⊗≫
        (N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul) ◁
          (iotaL h).hom ⊗≫
        𝟙 (((N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul) ≫
          N.monoidal.tensorHom (torus D) (𝟙 D.obj)) ≫ D.mul) =
      𝟙 _ ⊗≫ N.monoidal.tensorHom D.mul (𝟙 D.obj) ◁ (iotaL h).hom ⊗≫
        (tensoredSlide N.monoidal.toTensorAssociator D.mul (iotaL h)).hom ▷ D.mul ⊗≫
        N.monoidal.tensorHom (N.monoidal.tensorHom (torus D) (𝟙 D.obj)) (𝟙 D.obj) ◁
          D.assoc.hom ⊗≫
        (actShift N.monoidal.toTensorAssociator (torus D) D.mul).hom ▷ D.mul ⊗≫ 𝟙 _ := by
  set S := N.monoidal.toTensorAssociator
  set o := D.obj
  have hR := rigidityLaw_of_isRibbon h
  have hB := biadjointLaw_of_isRibbon h
  obtain ⟨θ, hθ⟩ := exists_pentagonComparison (pentagonLaw_of_isRibbon h)
  let adj := rightTensorAdjunction S (mulAdjunction D hB) o
  let C₁ := S.rightTensorCounit (S.rightTensorCounit D.epsilon o) o
  let F := frobeniusatorRightIso D hR
  let a := α_ (S.assocApp o o o) (S.tensorHom (𝟙 o) D.mul) D.mul ≪≫ D.assoc.symm
  let J := whiskerLeftIso (S.assocApp (S.tensorObj o o) o o)
    (S.tensorHomIso (S.tensorIdIso o o) (Iso.refl D.mul))
  let φ₂ := (S.tensorCompRight (S.tensorHom D.comul (𝟙 o))
      (S.assocApp o o o ≫ S.tensorHom (𝟙 o) D.mul) o).symm ≪≫
      S.tensorHomIso F (Iso.refl (𝟙 o)) ≪≫ S.tensorCompRight D.mul D.comul o
  let La := (tensoredAssoc S D.mul D.assoc).symm
  let V := (actShift S D.comul D.mul).symm ≪≫
    whiskerLeftIso (S.tensorHom (S.tensorHom D.comul (𝟙 o)) (𝟙 o)) J.symm
  have hbend : actBend (S.rightTensorUnit D.eta o) C₁ (pentagonSwap S D.mul).hom = V.inv := by
    refine actBend_eq C₁ (S.rightTensorCounit D.epsilon o) _ _ V adj.right_triangle ?_
    have e := actShift_counit N.monoidal D.epsilon D.mul (P := o) (Q := o)
    let d₁ := S.tensorHom D.comul (𝟙 o)
    let n₁ := S.tensorHom D.mul (𝟙 o)
    let n₂ := S.assocApp o o o ≫ S.tensorHom (𝟙 o) D.mul
    let D₁ := S.tensorHom (S.tensorHom D.comul (𝟙 o)) (𝟙 o)
    rw [pentagonSwap_eq S D.mul]
    calc _ = 𝟙 (n₂ ≫ d₁ ≫ n₁) ⊗≫ (actShift S D.comul D.mul).inv ▷ n₁ ⊗≫
          D₁ ◁ (J.inv ≫ J.hom) ▷ n₁ ⊗≫ D₁ ◁ (actShift S D.mul D.mul).inv ⊗≫
          (C₁ ▷ n₂ ≫ (λ_ n₂).hom) ⊗≫ 𝟙 n₂ := by
          simp only [V, J, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
            whiskerRightIso_hom]
          bicategory
      _ = 𝟙 (n₂ ≫ d₁ ≫ n₁) ⊗≫ (actShift S D.comul D.mul).inv ▷ n₁ ⊗≫
          D₁ ◁ ((actShift S D.mul D.mul).inv ≫ (actShift S D.mul D.mul).hom) ⊗≫
          (actShift S D.comul D.mul).hom ▷ n₁ ⊗≫ n₂ ◁ S.rightTensorCounit D.epsilon o ⊗≫
            𝟙 n₂ := by
          rw [← e, Iso.inv_hom_id]; bicategory
      _ = 𝟙 (n₂ ≫ d₁ ≫ n₁) ⊗≫
          ((actShift S D.comul D.mul).inv ≫ (actShift S D.comul D.mul).hom) ▷ n₁ ⊗≫
            n₂ ◁ S.rightTensorCounit D.epsilon o ⊗≫ 𝟙 n₂ := by
          rw [Iso.inv_hom_id]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  have hc := closeSeam_whiskerRight D.eta D.epsilon hB.1.1
    (d₁ := S.tensorHom D.comul (𝟙 o)) (a₀ := S.assocApp o o o)
    (n := S.tensorHom (𝟙 o) D.mul) (S.rightTensorCounit D.epsilon o) D.assoc.inv
  rw [← frobeniusatorRight_eq_closeSeam D] at hc
  have hmate : 𝟙 ((S.tensorHom D.comul (𝟙 o) ≫ S.assocApp o o o ≫
          S.tensorHom (𝟙 o) D.mul) ≫ D.mul) ⊗≫
        F.hom ▷ D.mul ⊗≫ D.mul ◁ D.epsilon ⊗≫ 𝟙 D.mul =
      𝟙 _ ⊗≫ S.tensorHom D.comul (𝟙 o) ◁ (D.assoc ≪≫ (α_ _ _ _).symm).inv ⊗≫
        S.rightTensorCounit D.epsilon o ▷ D.mul ⊗≫ 𝟙 D.mul := by
    refine hc.trans ?_
    simp only [Iso.trans_inv, Iso.symm_inv]
    bicategory
  have hm := rightTensor_mate S (X := o) F (D.assoc ≪≫ (α_ _ _ _).symm)
    (S.rightTensorCounit D.epsilon o) D.epsilon hmate
  have hL : ClosesHole (S.rightTensorCounit D.epsilon o) C₁ φ₂.hom La.hom := by
    refine Eq.trans ?_ ((congrArg (fun t => (α_ _ _ _).inv ≫ t) hm).trans ?_) <;>
      simp [φ₂, La, C₁, tensoredAssoc, TensorAssociator.tensorHomIso, bicategoricalComp] <;> rfl
  have hP : IsAssociative a (pentagonSwap S D.mul).hom θ.symm La.hom := by
    dsimp only [IsAssociative]
    let M' := S.assocApp (S.tensorObj o o) o o ≫ S.tensorHom (S.tensorHom (𝟙 o) (𝟙 o)) D.mul
    let M := S.tensorHom (S.assocApp o o o ≫ S.tensorHom (𝟙 o) D.mul) (𝟙 o)
    let N₁ := S.tensorHom (S.tensorHom D.mul (𝟙 o)) (𝟙 o)
    let n₂ := S.assocApp o o o ≫ S.tensorHom (𝟙 o) D.mul
    let n₁ := S.tensorHom D.mul (𝟙 o)
    unfold SeamComparison at hθ
    symm
    calc _ = 𝟙 (M' ≫ n₂ ≫ D.mul) ⊗≫ θ.inv ▷ D.mul ⊗≫
          (𝟙 ((M ≫ n₂) ≫ D.mul) ⊗≫ M ◁ D.assoc.inv ⊗≫
            La.hom ▷ D.mul ⊗≫ 𝟙 (N₁ ≫ n₁ ≫ D.mul)) ⊗≫ 𝟙 (N₁ ≫ n₁ ≫ D.mul) := by
          simp only [a, La, M, M', N₁, n₁, n₂, Iso.trans_hom, Iso.symm_hom]; bicategory
      _ = 𝟙 (M' ≫ n₂ ≫ D.mul) ⊗≫ (θ.inv ≫ θ.hom) ▷ D.mul ⊗≫ M' ◁ D.assoc.inv ⊗≫
          (pentagonSwap S D.mul).hom ▷ D.mul ⊗≫ N₁ ◁ D.assoc.inv ⊗≫
            𝟙 (N₁ ≫ n₁ ≫ D.mul) := by
          simp only [La, Iso.symm_hom]
          rw [hθ]; bicategory
      _ = _ := by
          rw [Iso.inv_hom_id]; simp only [a, Iso.trans_hom, Iso.symm_hom]; bicategory
  have hξ := close_coherent D.eta (S.rightTensorUnit D.eta o) (S.rightTensorCounit D.epsilon o)
    C₁ a (pentagonSwap S D.mul).hom θ.symm (d := D.comul) adj.left_triangle La.hom φ₂.hom hL hP
  have hF : F.hom = closePaste D.eta (S.rightTensorCounit D.epsilon o) a.hom := by
    change D.frobeniusatorRight = _
    rw [frobeniusatorRight_eq_closeSeam D]
    simp only [closePaste, closeSeam, a, Iso.trans_hom, Iso.symm_hom]
    bicategory
  rw [← hF] at hξ
  have key := slide_coherent hξ hP
  have hshift : slideShift (pentagonSwap S D.mul)
      (actBend (S.rightTensorUnit D.eta o) C₁ (pentagonSwap S D.mul).hom) =
      (tensorCompRightTwice S D.comul D.mul o o).inv ▷ _ ≫ (actShift S (torus D) D.mul).hom ≫
        (S.assocApp o o o ≫ S.tensorHom (𝟙 o) D.mul) ◁
          (S.tensorCompRight D.comul D.mul o).hom := by
    rw [hbend, actShift_comp]
    simp only [slideShift, V, pentagonSwap_eq S D.mul, Iso.trans_inv, Iso.symm_inv,
      whiskerLeftIso_inv, whiskerRightIso_inv]
    calc _ = 𝟙 _ ⊗≫ S.tensorHom (S.tensorHom D.comul (𝟙 o)) (𝟙 o) ◁
            (actShift S D.mul D.mul).hom ⊗≫
          S.tensorHom (S.tensorHom D.comul (𝟙 o)) (𝟙 o) ◁ (J.inv ≫ J.hom) ▷
            S.tensorHom D.mul (𝟙 o) ⊗≫
          (actShift S D.comul D.mul).hom ▷ S.tensorHom D.mul (𝟙 o) ⊗≫ 𝟙 _ := by
          simp only [J, whiskerLeftIso_hom, whiskerLeftIso_inv]; bicategory
      _ = 𝟙 _ ⊗≫ S.tensorHom (S.tensorHom D.comul (𝟙 o)) (𝟙 o) ◁
            (actShift S D.mul D.mul).hom ⊗≫
          (actShift S D.comul D.mul).hom ▷ S.tensorHom D.mul (𝟙 o) ⊗≫
          (S.assocApp o o o ≫ S.tensorHom (𝟙 o) D.mul) ◁
            ((S.tensorCompRight D.comul D.mul o).inv ≫
              (S.tensorCompRight D.comul D.mul o).hom) := by
          rw [Iso.inv_hom_id, Iso.inv_hom_id]; bicategory
      _ = 𝟙 _ ⊗≫ ((tensorCompRightTwice S D.comul D.mul o o).inv ≫
            (tensorCompRightTwice S D.comul D.mul o o).hom) ▷
              (S.assocApp o o o ≫ S.tensorHom (𝟙 o) D.mul) ⊗≫
          S.tensorHom (S.tensorHom D.comul (𝟙 o)) (𝟙 o) ◁
            (actShift S D.mul D.mul).hom ⊗≫
          (actShift S D.comul D.mul).hom ▷ S.tensorHom D.mul (𝟙 o) ⊗≫
          (S.assocApp o o o ≫ S.tensorHom (𝟙 o) D.mul) ◁
            ((S.tensorCompRight D.comul D.mul o).inv ≫
              (S.tensorCompRight D.comul D.mul o).hom) := by
          rw [(tensorCompRightTwice S D.comul D.mul o o).inv_hom_id]; bicategory
      _ = _ := by bicategory
  rw [hshift] at key
  have hslide : (moduleSlide F a).hom ≫
      (S.tensorCompRight D.comul D.mul o).inv ▷ D.mul = (iotaL h).hom := by
    simp [moduleSlide, iotaL, slide, a, F, S, o]
  have hts := tensoredSlide_iotaL h
  rw [← hslide, hts]
  let n₁ := S.tensorHom D.mul (𝟙 o)
  let n₂ := S.assocApp o o o ≫ S.tensorHom (𝟙 o) D.mul
  let e := S.tensorCompRight D.comul D.mul o
  let e₂ := tensorCompRightTwice S D.comul D.mul o o
  let D₁ := S.tensorHom (S.tensorHom D.comul (𝟙 o)) (𝟙 o)
  let N₁ := S.tensorHom (S.tensorHom D.mul (𝟙 o)) (𝟙 o)
  symm
  calc _ = 𝟙 _ ⊗≫ n₁ ◁ (moduleSlide F a).hom ⊗≫ n₁ ◁ (e.inv ≫ e.hom) ▷ D.mul ⊗≫
        (moduleSlide φ₂ La).hom ▷ D.mul ⊗≫ (e₂.inv ▷ (n₁ ≫ D.mul) ≫
          S.tensorHom (S.tensorHom (torus D) (𝟙 o)) (𝟙 o) ◁ D.assoc.hom) ⊗≫
        (actShift S (torus D) D.mul).hom ▷ D.mul ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ n₁ ◁ (moduleSlide F a).hom ⊗≫ (moduleSlide φ₂ La).hom ▷ D.mul ⊗≫
        (D₁ ≫ N₁) ◁ D.assoc.hom ⊗≫
        (e₂.inv ▷ n₂ ≫ (actShift S (torus D) D.mul).hom) ▷ D.mul ⊗≫
        n₂ ◁ (𝟙 (S.tensorHom (torus D) (𝟙 o))) ▷ D.mul ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ n₁ ◁ (moduleSlide F a).hom ⊗≫ (moduleSlide φ₂ La).hom ▷ D.mul ⊗≫
        (D₁ ≫ N₁) ◁ D.assoc.hom ⊗≫
        (e₂.inv ▷ n₂ ≫ (actShift S (torus D) D.mul).hom) ▷ D.mul ⊗≫
        n₂ ◁ (e.hom ≫ e.inv) ▷ D.mul ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]
    _ = 𝟙 _ ⊗≫ (𝟙 ((n₁ ≫ D.mul) ≫ D.comul ≫ D.mul) ⊗≫
        n₁ ◁ (moduleSlide F a).hom ⊗≫ (moduleSlide φ₂ La).hom ▷ D.mul ⊗≫
        (D₁ ≫ N₁) ◁ a.inv ⊗≫
        (e₂.inv ▷ n₂ ≫ (actShift S (torus D) D.mul).hom ≫ n₂ ◁ e.hom) ▷ D.mul ⊗≫
          𝟙 ((n₂ ≫ S.tensorHom D.comul (𝟙 o) ≫ n₁) ≫ D.mul)) ⊗≫
        n₂ ◁ e.inv ▷ D.mul ⊗≫ 𝟙 _ := by
        simp only [a, Iso.trans_inv, Iso.symm_inv]
        bicategory
    _ = _ := by
        refine Eq.trans ?_ ((congrArg (fun t => 𝟙 ((n₁ ≫ D.mul) ≫ torus D) ⊗≫ t ⊗≫
          n₂ ◁ e.inv ▷ D.mul ⊗≫
            𝟙 ((n₂ ≫ S.tensorHom (torus D) (𝟙 o)) ≫ D.mul)) key).symm.trans ?_)
        · dsimp only [n₁, n₂, e, e₂, D₁, N₁, S, o, torus]
          simp [bicategoricalComp]
        · simp only [a, n₁, n₂, e, Iso.trans_inv, Iso.symm_inv]
          dsimp only [S, o]
          bicategory

/-- **The slide to the first input is a map of right modules.** -/
theorem rightModuleCell_iotaL (h : D.IsRibbon) :
    (rightModuleCell N.monoidal.toTensorAssociator D.mul (iotaL h)).hom ▷ D.mul =
      𝟙 _ ⊗≫ N.monoidal.tensorHom (torus D) (𝟙 (N.monoidal.tensorObj D.obj D.obj)) ◁
          (Pseudomonoid.assocInv D.mul D.assoc).inv ⊗≫
        (N.monoidal.tensorInterchange (torus D) D.mul).hom ▷ D.mul ⊗≫
        N.monoidal.tensorHom (𝟙 D.obj) D.mul ◁ (iotaL h).inv ⊗≫
        (Pseudomonoid.assocInv D.mul D.assoc).hom ▷ torus D ⊗≫
        (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ◁
          (iotaL h).hom ⊗≫ 𝟙 _ :=
  rightModuleCell_spec N.monoidal.toTensorAssociator D.mul (iotaL h) D.assoc (iotaL_assoc h)

end Torus

end BordismPresentation.Planar
