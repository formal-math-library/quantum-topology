/-
The slide of the left frame is the frame slide of the pair.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.FrameLinear
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Proofs.FrameSlide
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Composites
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Respects
import Canon.Bridge.Proofs.SymmetricMonoidal.Structure
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The left Frobeniusator as the frame slide of a pair

The left frame slides through a product in three steps which carry the multiplications on the
left, and the slides of `u` and of `Δ` compose to that of the pair `u ≫ Δ`.  So the left
Frobeniusator is the frame slide of the pair, read between frames, once the unit at the second
input is carried without defect.

## Main results

* `BordismPresentation.MappingClass.frameSlide_eq`.
* `BordismPresentation.MappingClass.frobeniusatorLeftIso_eq_frameSlide`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod
open Canon.SymmetricMonoidalBicategoryData (tensorObj tensorHom tensorIso tensorId compTensorLeft
  associator interchange)
open BordismPresentation.Push.Forest (pantsHead pantsHeadNat)

noncomputable section

namespace BordismPresentation.MappingClass

open Planar

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u}} (D : ModularObjectData N)

/-- The comparison of composites tensored on the left is that of the data. -/
theorem tensorCompLeft_eq (c : N.carrier) {x y z : N.carrier} (f : x ⟶ y) (g : y ⟶ z) :
    N.monoidal.tensorCompLeft c f g = (compTensorLeft c f g).symm := by
  rfl

/-- Maps of actions compose as carrying 1-morphisms. -/
theorem carryComp_eq {Z X Y W : N.carrier} {μX : tensorObj Z X ⟶ X}
    {μY : tensorObj Z Y ⟶ Y} {μW : tensorObj Z W ⟶ W} {P : X ⟶ Y} {Q : Y ⟶ W}
    (i : tensorHom (𝟙 Z) P ≫ μY ≅ μX ≫ P) (j : tensorHom (𝟙 Z) Q ≫ μW ≅ μY ≫ Q) :
    Planar.carryComp (S := N.monoidal.toTensorAssociator) i j = Push.Forest.Carries.comp i j := by
  ext
  simp [Planar.carryComp, tensorCompLeft_eq]
  rfl

/-- The action on the actions of the product. -/
abbrev fixAction :
    N.monoidal.assocInvApp D.obj D.obj (N.monoidal.tensorObj D.obj D.obj) ≫
        N.monoidal.tensorHom D.mul (N.monoidal.tensorHom (𝟙 D.obj) (𝟙 D.obj)) ≅
      pantsHead D.mul (tensorObj D.obj D.obj) :=
  whiskerLeftIso _ (tensorIso (Iso.refl D.mul) (tensorId D.obj D.obj))

/-- The unit constraint of tensoring on the left. -/
theorem leftTensor_mapId (Y : N.carrier) :
    (leftTensor D).mapId Y = tensorId D.obj Y := by
  refine Iso.ext ?_
  change Canon.SymmetricMonoidalBicategoryData.tensor.map₂ (𝟙 (𝟙 D.obj) ×ₘ 𝟙 (𝟙 Y)) ≫
      (tensorId D.obj Y).hom = _
  erw [PrelaxFunctor.map₂_id]
  simp

/-- The product at the head carries by the associativity of the action on four inputs. -/
theorem productCarries_eq :
    productCarries D.mul D.assoc =
      (leftTwice D).symm ≪≫ whiskerRightIso (fixAction D) _ := by
  have e₁ : (((leftTensor D).mapId _).symm ≪≫
      (leftTensor D).map₂Iso (N.monoidal.assocUnitIso D.obj D.obj D.obj) ≪≫
        (leftTensor D).mapComp _ _) =
      (Canon.WeakInverse.tensorLeft D.obj
        (Canon.WeakInverse.ofEquivalence (associator D.obj D.obj D.obj))).unit := by
    rw [leftTensor_mapId, leftTensor_mapComp, tensorCompLeft_eq]
    ext
    rfl
  have e₂ : ((leftTensor D).mapComp (N.monoidal.assocInvApp D.obj D.obj D.obj)
      (N.monoidal.tensorHom D.mul (𝟙 D.obj))).symm =
      compTensorLeft D.obj (associator D.obj D.obj D.obj).inv (tensorHom D.mul (𝟙 D.obj)) := by
    rw [leftTensor_mapComp, tensorCompLeft_eq]
    rfl
  simp only [productCarries, leftTwice]
  erw [e₁, e₂]
  rfl

/-- An identity square tensored with that of a 1-cell is an interchange. -/
theorem tensor_idSquare {B : Type u} [Bicategory.{w, v} B]
    [Canon.SymmetricMonoidalBicategory B] {a b x y : B} (m : tensorObj a b ⟶ a) (g : x ⟶ y) :
    BicatSquare.tensor
        (whiskerRightIso (tensorId a b) m ≪≫ λ_ m ≪≫ (ρ_ m).symm : BicatSquare m m _ (𝟙 a))
        (BicatSquare.id g) =
      whiskerRightIso (tensorIso (tensorId a b) (Iso.refl g)) _ ≪≫ (interchange m g).symm := by
  ext
  have h := Canon.HomFunctor.tensorComp_natural (tensorId a b).hom (𝟙 g) (𝟙 m) (𝟙 (𝟙 y))
  simp [BicatSquare.tensor] at h ⊢
  rw [Canon.HomFunctor.tensorHom₂_id, Bicategory.whiskerLeft_id, Category.id_comp] at h
  erw [reassoc_of% h]
  rw [← Category.assoc (Canon.SymmetricMonoidalBicategoryData.tensorHom₂ _ _)]
  erw [← PrelaxFunctor.map₂_comp]
  congr 2
  congr 1
  apply Prod.ext <;> simp

/-- A product passes a unit at the second input by the square of the pants at the head. -/
theorem unitPass_eq : unitPass D = pantsHeadNat D.mul D.unit := by
  rw [pantsHeadNat, tensor_idSquare, Canon.Bridge.associatorInvNat_eq]
  rfl

/-- Two ways to move a comparison to inverse equivalences agree. -/
theorem inverseShift_eq {B : Type u} [Bicategory.{w, v} B] {x y z : B} {R : x ⟶ z} {R' : z ⟶ x}
    {A : x ⟶ y} {A' : y ⟶ x} {S : y ⟶ z} {S' : z ⟶ y} (ηR : 𝟙 x ≅ R ≫ R') (εR : R' ≫ R ≅ 𝟙 z)
    (ηA : 𝟙 x ≅ A ≫ A') (εA : A' ≫ A ≅ 𝟙 y) (ηS : 𝟙 y ≅ S ≫ S') (εS : S' ≫ S ≅ 𝟙 z)
    (hR : leftZigzag ηR.hom εR.hom = (λ_ R).hom ≫ (ρ_ R).inv)
    (hA : leftZigzag ηA.hom εA.hom = (λ_ A).hom ≫ (ρ_ A).inv)
    (hS : leftZigzag ηS.hom εS.hom = (λ_ S).hom ≫ (ρ_ S).inv) (ρ' : R ≅ A ≫ S) :
    whiskerLeftIso S' ((ρ_ _).symm ≪≫ whiskerLeftIso A' (ηR ≪≫ whiskerRightIso ρ' R' ≪≫
        α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso εA _ ≪≫ λ_ _) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso εS _ ≪≫ λ_ _ =
      whiskerRightIso ((λ_ S').symm ≪≫ whiskerRightIso εR.symm S' ≪≫
          whiskerRightIso (whiskerLeftIso R' ρ') S' ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso R' (α_ _ _ _ ≪≫ whiskerLeftIso A ηS.symm ≪≫ ρ_ _)) A' ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso R' ηA.symm ≪≫ ρ_ _ := by
  have zA : 𝟙 ((A ≫ A') ≫ A) ⊗≫ ηA.inv ▷ A ⊗≫ 𝟙 A = 𝟙 _ ⊗≫ A ◁ εA.hom ⊗≫ 𝟙 _ := by
    calc _ = 𝟙 ((A ≫ A') ≫ A) ⊗≫ ηA.inv ▷ A ⊗≫ ((λ_ A).hom ≫ (ρ_ A).inv) ⊗≫ 𝟙 A := by
          bicategory
      _ = 𝟙 _ ⊗≫ (ηA.inv ≫ ηA.hom) ▷ A ⊗≫ A ◁ εA.hom ⊗≫ 𝟙 _ := by
          rw [← hA]; simp only [leftZigzag]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  have zS : 𝟙 ((S ≫ S') ≫ S) ⊗≫ ηS.inv ▷ S ⊗≫ 𝟙 S = 𝟙 _ ⊗≫ S ◁ εS.hom ⊗≫ 𝟙 _ := by
    calc _ = 𝟙 ((S ≫ S') ≫ S) ⊗≫ ηS.inv ▷ S ⊗≫ ((λ_ S).hom ≫ (ρ_ S).inv) ⊗≫ 𝟙 S := by
          bicategory
      _ = 𝟙 _ ⊗≫ (ηS.inv ≫ ηS.hom) ▷ S ⊗≫ S ◁ εS.hom ⊗≫ 𝟙 _ := by
          rw [← hS]; simp only [leftZigzag]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  refine Iso.ext (BordismPresentation.whiskerRight_injective R R' ηR
    ((cancel_mono εR.hom).1 ?_))
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  trans 𝟙 _ ⊗≫ (S' ≫ A') ◁ ρ'.hom ⊗≫ S' ◁ εA.hom ▷ S ⊗≫ εS.hom ⊗≫ 𝟙 _
  · calc _ = 𝟙 _ ⊗≫ (S' ≫ A') ◁ ηR.hom ▷ R ⊗≫ (S' ≫ A') ◁ ρ'.hom ▷ (R' ≫ R) ⊗≫
          S' ◁ εA.hom ▷ (S ≫ R' ≫ R) ⊗≫ (εS.hom ▷ (R' ≫ R) ≫ 𝟙 z ◁ εR.hom) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (S' ≫ A') ◁ ηR.hom ▷ R ⊗≫ (S' ≫ A') ◁ ρ'.hom ▷ (R' ≫ R) ⊗≫
          S' ◁ (εA.hom ▷ (S ≫ R' ≫ R) ≫ 𝟙 y ◁ (S ◁ εR.hom)) ⊗≫ εS.hom ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (S' ≫ A') ◁ ηR.hom ▷ R ⊗≫
          (S' ≫ A') ◁ (ρ'.hom ▷ (R' ≫ R) ≫ (A ≫ S) ◁ εR.hom) ⊗≫
            S' ◁ εA.hom ▷ S ⊗≫ εS.hom ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (S' ≫ A') ◁ leftZigzag ηR.hom εR.hom ⊗≫ (S' ≫ A') ◁ ρ'.hom ⊗≫
            S' ◁ εA.hom ▷ S ⊗≫ εS.hom ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; simp only [leftZigzag]; bicategory
      _ = _ := by rw [hR]; bicategory
  · symm
    calc _ = 𝟙 _ ⊗≫ εR.inv ▷ (S' ≫ A' ≫ R) ⊗≫ R' ◁ ρ'.hom ▷ (S' ≫ A' ≫ R) ⊗≫
          (R' ≫ A) ◁ ηS.inv ▷ (A' ≫ R) ⊗≫ R' ◁ ηA.inv ▷ R ⊗≫
            R' ◁ (ρ'.hom ≫ ρ'.inv) ⊗≫ εR.hom ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id]; bicategory
      _ = 𝟙 _ ⊗≫ εR.inv ▷ (S' ≫ A' ≫ R) ⊗≫ R' ◁ ρ'.hom ▷ (S' ≫ A' ≫ R) ⊗≫
          (R' ≫ A) ◁ ηS.inv ▷ (A' ≫ R) ⊗≫ R' ◁ (ηA.inv ▷ R ≫ 𝟙 x ◁ ρ'.hom) ⊗≫
            R' ◁ ρ'.inv ⊗≫ εR.hom ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ εR.inv ▷ (S' ≫ A' ≫ R) ⊗≫ R' ◁ ρ'.hom ▷ (S' ≫ A' ≫ R) ⊗≫
          (R' ≫ A) ◁ (ηS.inv ▷ (A' ≫ R) ≫ 𝟙 y ◁ (A' ◁ ρ'.hom)) ⊗≫
            R' ◁ (ηA.inv ▷ A) ▷ S ⊗≫ R' ◁ ρ'.inv ⊗≫ εR.hom ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ εR.inv ▷ (S' ≫ A' ≫ R) ⊗≫
          (R' ◁ ρ'.hom ▷ (S' ≫ A' ≫ R) ≫ R' ◁ (A ≫ S) ◁ (S' ◁ (A' ◁ ρ'.hom))) ⊗≫
          (R' ≫ A) ◁ ηS.inv ▷ (A' ≫ A ≫ S) ⊗≫
            R' ◁ (𝟙 ((A ≫ A') ≫ A) ⊗≫ ηA.inv ▷ A ⊗≫ 𝟙 A) ▷ S ⊗≫
              R' ◁ ρ'.inv ⊗≫ εR.hom ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (εR.inv ▷ (S' ≫ A' ≫ R) ≫ (R' ≫ R) ◁ (S' ◁ (A' ◁ ρ'.hom))) ⊗≫
          R' ◁ ρ'.hom ▷ (S' ≫ A' ≫ A ≫ S) ⊗≫
          (R' ≫ A) ◁ (ηS.inv ▷ ((A' ≫ A) ≫ S) ≫ 𝟙 y ◁ (εA.hom ▷ S)) ⊗≫
              R' ◁ ρ'.inv ⊗≫ εR.hom ⊗≫ 𝟙 _ := by
          rw [zA, ← whiskerLeft_comp, ← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (S' ≫ A') ◁ ρ'.hom ⊗≫ εR.inv ▷ (S' ≫ A' ≫ A ≫ S) ⊗≫
          R' ◁ (ρ'.hom ▷ (S' ≫ (A' ≫ A) ≫ S) ≫ (A ≫ S) ◁ (S' ◁ (εA.hom ▷ S))) ⊗≫
          (R' ≫ A) ◁ (𝟙 ((S ≫ S') ≫ S) ⊗≫ ηS.inv ▷ S ⊗≫ 𝟙 S) ⊗≫
              R' ◁ ρ'.inv ⊗≫ εR.hom ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange, ← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (S' ≫ A') ◁ ρ'.hom ⊗≫
          (εR.inv ▷ (S' ≫ (A' ≫ A) ≫ S) ≫ (R' ≫ R) ◁ (S' ◁ (εA.hom ▷ S))) ⊗≫
          R' ◁ (ρ'.hom ▷ (S' ≫ S) ≫ (A ≫ S) ◁ εS.hom) ⊗≫
              R' ◁ ρ'.inv ⊗≫ εR.hom ⊗≫ 𝟙 _ := by
          rw [zS, ← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (S' ≫ A') ◁ ρ'.hom ⊗≫ S' ◁ εA.hom ▷ S ⊗≫
          (εR.inv ▷ (S' ≫ S) ≫ (R' ≫ R) ◁ εS.hom) ⊗≫
              R' ◁ (ρ'.hom ≫ ρ'.inv) ⊗≫ εR.hom ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange, ← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (S' ≫ A') ◁ ρ'.hom ⊗≫ S' ◁ εA.hom ▷ S ⊗≫ εS.hom ⊗≫
          (εR.inv ≫ εR.hom) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange, Iso.hom_inv_id]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A unit tensored on the left. -/
theorem leftTensorUnit_eq {B : Type u} [Bicategory.{w, v} B] (S : TensorAssociator B) (X : B)
    {Y Y' : B} {f : Y ⟶ Y'} {g : Y' ⟶ Y} (η : 𝟙 Y ≅ f ≫ g) :
    (tensorator S.tensor (𝟙 X) (𝟙 X) f g ≪≫ S.tensorHomIso (λ_ (𝟙 X)) η.symm ≪≫
        S.tensorIdIso X Y).symm.hom = S.leftTensorUnit X η.hom := by
  simp [TensorAssociator.leftTensorUnit, TensorAssociator.tensorCompLeft,
    TensorAssociator.tensorHomIso, tensorMap₂, ← PrelaxFunctor.map₂_comp_assoc]

/-- The right unit 2-cell before the inverse associator. -/
theorem rightUnitorInvTensor_eq (X : N.carrier) :
    rightUnitorInvTensor (N := N) X X = BordismPresentation.unitorShift (c := X) := by
  let S := N.monoidal.toTensorAssociator
  let U := N.monoidal.tensorUnit
  have hS := leftZigzag_leftTensor S (U.rightUnitor.appAdjunction X) X
  refine (congrArg (fun t => t) ?_).trans (inverseShift_eq (R := U.rApp (S.tensorObj X X))
    (R' := U.rightUnitor.inv.app (S.tensorObj X X)) (A := S.assocApp X X U.unit)
    (A' := S.assocInvApp X X U.unit) (S := S.tensorHom (𝟙 X) (U.rApp X))
    (S' := S.tensorHom (𝟙 X) (U.rightUnitor.inv.app X))
    (rightUnitorUnitApp (S.tensorObj X X)) (rightUnitorCounitApp (S.tensorObj X X))
    (S.assocUnitIso X X U.unit) (S.assocCounitIso X X U.unit)
    (tensorator S.tensor (𝟙 X) (𝟙 X) (U.rApp X) (U.rightUnitor.inv.app X) ≪≫
      S.tensorHomIso (λ_ (𝟙 X)) (U.rightUnitor.unitAppIso X).symm ≪≫ S.tensorIdIso X _).symm
    ((S.tensorCompLeft X _ _).symm ≪≫ S.tensorHomIso (Iso.refl _) (rightUnitorCounitApp X) ≪≫
      S.tensorIdIso X X)
    (U.rightUnitor.appAdjunction (S.tensorObj X X)).left_triangle
    (S.assocAdjunction X X U.unit).left_triangle ?_ (N.monoidal.twoUnitors.rho X X))
  · rfl
  · refine Eq.trans ?_ hS
    congr 1
    · exact leftTensorUnit_eq S X (U.rightUnitor.unitAppIso X)

/-- A unit at the second input is slid by the right unitor and then the unit. -/
theorem unitSecondSlide_eq :
    unitSecondSlide D =
      Push.Forest.Carries.comp (unitorCarries D.mul) (pantsHeadNat D.mul D.unit) := by
  rw [← unitPass_eq]
  refine Eq.trans ?_ (carryComp_eq _ _)
  simp only [unitorCarries, ← rightUnitorInvTensor_eq]
  rfl

/-- The comparison of the actions, with the changes of its sides first. -/
theorem actSwap_symm {B : Type u} [Bicategory.{w, v} B] {z' z z₂ t y₁ y₂ : B} {a₁ : z' ⟶ z}
    {b₁ : z ⟶ z'} {q : z₂ ⟶ t} {q' : t ⟶ z₂} (ι : 𝟙 z' ≅ a₁ ≫ b₁) (κ : q' ≫ q ≅ 𝟙 t)
    {N₁ : t ⟶ z} {p₁ : z₂ ⟶ y₁} {g : y₁ ⟶ y₂} {P P₀ : z₂ ⟶ z'} {p p₀ : z' ⟶ y₂}
    (K : p₁ ≫ g ≅ P₀ ≫ p₀) (τ : P₀ ≅ P) (σ : p₀ ≅ p) (nat : P ≫ a₁ ≅ q ≫ N₁) :
    (actSwap ι κ (K ≪≫ whiskerRightIso τ p₀ ≪≫ whiskerLeftIso P σ) nat).symm =
      whiskerLeftIso N₁ (whiskerLeftIso b₁ σ.symm) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso ((λ_ _).symm ≪≫ whiskerRightIso κ.symm _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso q' ((α_ _ _ _).symm ≪≫ whiskerRightIso nat.symm b₁ ≪≫ α_ _ _ _ ≪≫
            whiskerLeftIso P ι.symm ≪≫ ρ_ _)) p₀ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso q' (whiskerRightIso τ.symm p₀ ≪≫ K.symm) ≪≫ (α_ _ _ _).symm := by
  ext
  simp only [actSwap, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv, whiskerLeftIso_hom, whiskerRightIso_hom]
  generalize κ.inv = k, nat.inv = n, ι.inv = i, σ.inv = s₀, τ.inv = t₀, K.inv = K₀
  calc _ = 𝟙 _ ⊗≫ k ▷ (N₁ ≫ b₁ ≫ p) ⊗≫ q' ◁ (n ▷ (b₁ ≫ p) ⊗≫ P ◁ i ▷ p ⊗≫ P ◁ s₀ ⊗≫
        t₀ ▷ p₀ ⊗≫ K₀) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ k ▷ (N₁ ≫ b₁ ≫ p) ⊗≫ q' ◁ (n ▷ (b₁ ≫ p) ⊗≫
        P ◁ (i ▷ p ≫ 𝟙 z' ◁ s₀) ⊗≫ t₀ ▷ p₀ ⊗≫ K₀) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ k ▷ (N₁ ≫ b₁ ≫ p) ⊗≫ q' ◁ ((n ▷ (b₁ ≫ p) ≫ (P ≫ a₁) ◁ (b₁ ◁ s₀)) ⊗≫
        P ◁ i ▷ p₀ ⊗≫ t₀ ▷ p₀ ⊗≫ K₀) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (k ▷ (N₁ ≫ b₁ ≫ p) ≫ (q' ≫ q) ◁ (N₁ ◁ (b₁ ◁ s₀))) ⊗≫
        q' ◁ (n ▷ (b₁ ≫ p₀) ⊗≫ P ◁ i ▷ p₀ ⊗≫ t₀ ▷ p₀ ⊗≫ K₀) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The copants at the second input carry as behind the pants at the head. -/
theorem comulLinear_eq :
    comulLinear D = whiskerLeftIso _ (fixAction D) ≪≫ pantsHeadNat D.mul D.comul := by
  rw [pantsHeadNat, tensor_idSquare]
  refine (actSwap_symm (N.monoidal.assocUnitIso D.obj D.obj (N.monoidal.tensorObj D.obj D.obj))
    (N.monoidal.assocCounitIso D.obj D.obj D.obj) (N.monoidal.tensorInterchange D.mul D.comul)
    (N.monoidal.tensorHomIso (N.monoidal.tensorIdIso D.obj D.obj).symm (Iso.refl D.comul))
    (N.monoidal.tensorHomIso (Iso.refl D.mul) (N.monoidal.tensorIdIso D.obj D.obj).symm)
    (N.monoidal.assocNat (𝟙 D.obj) (𝟙 D.obj) D.comul)).trans ?_
  rfl

/-- A change of the middle action moves between the factors of a composite. -/
theorem comp_changeAction {B : Type u} [Bicategory.{w, v} B]
    [Canon.SymmetricMonoidalBicategory B] {a X Y Z : B} {p : tensorObj a X ⟶ X}
    {q q' : tensorObj a Y ⟶ Y} {r : tensorObj a Z ⟶ Z} {F : X ⟶ Y} {G : Y ⟶ Z}
    (e : Push.Forest.Carries p q' F) (j : Push.Forest.Carries q r G) (f : q ≅ q') :
    Push.Forest.Carries.comp (whiskerLeftIso _ f ≪≫ e : Push.Forest.Carries p q F) j =
      Push.Forest.Carries.comp e (j ≪≫ whiskerRightIso f G : Push.Forest.Carries q' r G) := by
  ext
  simp [Push.Forest.Carries.comp, BicatSquare.comp]

/-- The slide of the copants followed by that of the product. -/
theorem comulTwice_eq :
    carryComp (comulLinear D) (leftTwice D).symm =
      Push.Forest.Carries.comp (pantsHeadNat D.mul D.comul) (productCarries D.mul D.assoc) := by
  refine (carryComp_eq _ _).trans ?_
  rw [comulLinear_eq, productCarries_eq]
  exact comp_changeAction _ _ _

/-- A map read along a respecting isomorphism is the map itself. -/
theorem carryAlong_eq {X Y : N.carrier} {μX : tensorObj D.obj X ⟶ X}
    {μY : tensorObj D.obj Y ⟶ Y} {P P' : X ⟶ Y} (f : P ≅ P')
    {e : Push.Forest.Carries μX μY P} {e' : Push.Forest.Carries μX μY P'}
    (h : Push.Forest.Respects f e e') :
    Planar.carryAlong (S := N.monoidal.toTensorAssociator) f e' = e := by
  ext
  simp only [Planar.carryAlong, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom,
    whiskerLeftIso_inv]
  rw [← Category.assoc]
  erw [h]
  simp

/-- **The slide of the left frame is the frame slide of the pair.** -/
theorem frameSlide_eq (hd : carryDefect (unitSecondSlide D) (leftAssoc D).symm (unitSecondMul D) =
      Iso.refl _) :
    MappingClass.frameSlide D = BordismPresentation.frameSlide D.mul (D.unit ≫ D.comul)
      D.assoc := by
  have hu : unitSecondSlide D ≪≫ whiskerRightIso (Iso.refl D.mul) (unitSecond D) =
      unitSecondSlide D := by ext; simp
  unfold MappingClass.frameSlide
  rw [hd, hu]
  erw [comulTwice_eq, carryComp_eq, unitSecondSlide_eq]
  refine carryAlong_eq D _ ?_
  exact (((((Push.Forest.respects_pantsHeadNat_comp D.mul D.unit D.comul).whiskerRight
    (productCarries D.mul D.assoc)).symm).trans
      (Push.Forest.respects_assoc _ _ _)).whiskerLeft (unitorCarries D.mul)).trans
        (Push.Forest.respects_assoc _ _ _).symm

/-- **The left Frobeniusator is the frame slide of the pair**, read between frames. -/
theorem frobeniusatorLeftIso_eq_frameSlide (h : D.IsRibbon)
    (hd : carryDefect (unitSecondSlide D) (leftAssoc D).symm (unitSecondMul D) = Iso.refl _) :
    frobeniusatorLeftIso D (rigidityLaw_of_isRibbon h) =
      whiskerRightIso
          (tensorIso (Iso.refl (𝟙 D.obj)) (leftFrameIso D (rigidityLaw_of_isRibbon h)).symm)
          ((associator D.obj D.obj D.obj).inv ≫ tensorHom D.mul (𝟙 D.obj)) ≪≫
        BordismPresentation.frameSlide D.mul (D.unit ≫ D.comul) D.assoc ≪≫
          whiskerLeftIso D.mul (leftFrameIso D (rigidityLaw_of_isRibbon h)) := by
  rw [← frameSlide_eq D hd]
  exact Iso.ext (frobeniusatorLeft_eq_frameSlide D h)

end BordismPresentation.MappingClass
