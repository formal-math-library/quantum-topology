/-
Strands beside the legs of the coend.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.States
import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lyubashenko.Proofs.Contraction.Merge

/-!
# Strands beside the coend

A strand on either side of a leg of the coend makes it the leg of a product, and through these
maps a dotted unknot around a strand and a closed arc becomes a maximum on the strand.

## Main results

* `Kirby.KL.exists_cable`: two strands beside a leg as the leg of a product.
* `Kirby.KL.cable_ring`: the closed arc with a strand through a dotted unknot.
* `Kirby.KL.cable_unit`: the product with the unit.
-/

open CategoryTheory MonoidalCategory ExactPairing
open Canon Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction (existsUnique_whisker_comp)

noncomputable section

namespace Kirby.KL

universe v u

-- the dual of the unit is the chosen one
attribute [local instance 10000] unitChosenDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A pairing comes from the evaluation by a morphism into the dual. -/
theorem exists_pairing_mate {E B : C} (e : B ⊗ E ⟶ 𝟙_ C) :
    ∃ R : B ⟶ (Eᘁ : C), R ▷ E ≫ ε_ E (Eᘁ : C) = e := by
  refine ⟨𝟙 _ ⊗≫ B ◁ η_ E (Eᘁ : C) ⊗≫ e ▷ (Eᘁ : C) ⊗≫ 𝟙 _, ?_⟩
  calc
    _ = 𝟙 _ ⊗≫ B ◁ η_ E (Eᘁ : C) ▷ E ⊗≫
          (e ▷ ((Eᘁ : C) ⊗ E) ≫ 𝟙_ C ◁ ε_ E (Eᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ B ◁ (η_ E (Eᘁ : C) ▷ E ⊗≫ E ◁ ε_ E (Eᘁ : C)) ⊗≫ e ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [evaluation_coevaluation'']; monoidal

variable [BraidedCategory C] [Canon.RibbonCategory C]

/-- Twisting a pairing twice gives it back. -/
theorem twistedPairing_twistedPairing {A B : C} (e : B ⊗ A ⟶ 𝟙_ C) :
    twistedPairing (twistedPairing e) = e := by
  have h := twist_naturality e
  rw [twist_tensor, twist_tensorUnit] at h
  simp only [Iso.refl_hom, Category.comp_id, tensorHom_def, Category.assoc] at h
  conv_rhs => rw [h]
  unfold twistedPairing
  rw [BraidedCategory.braiding_naturality_left_assoc,
    BraidedCategory.braiding_naturality_left_assoc,
    BraidedCategory.braiding_naturality_right_assoc]

variable {F : C} (j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F)

/-- The leg on a pair whose left strand points up. -/
abbrev upLeg (X : C) : X ⊗ (Xᘁ : C) ⟶ F :=
  (twist X).hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ j X

variable {j}

/-- The legs on such pairs are dinatural. -/
theorem upLeg_dinatural (hj : IsRightDualCoend F j) {X Y : C} (g : X ⟶ Y) :
    g ▷ (Yᘁ : C) ≫ upLeg j Y = X ◁ (gᘁ) ≫ upLeg j X := by
  unfold upLeg
  rw [← comp_whiskerRight_assoc, twist_naturality, comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_left_assoc, ← hj.dinatural g,
    ← BraidedCategory.braiding_naturality_right_assoc, whisker_exchange_assoc]

/-- An endomorphism of the identity on the upward strand of a pair is absorbed by `φ`. -/
theorem upLeg_natural {h : ∀ X : C, X ⟶ X}
    (hnat : ∀ {X Y : C} (g : X ⟶ Y), g ≫ h Y = h X ≫ g) {f : F ⟶ F}
    (hf : ∀ X : C, (Xᘁ : C) ◁ h X ≫ j X = j X ≫ f) (X : C) :
    h X ▷ (Xᘁ : C) ≫ upLeg j X = upLeg j X ≫ f := by
  have ht : h X ≫ (twist X).hom = (twist X).hom ≫ h X :=
    (hnat (twist X).hom).symm
  unfold upLeg
  rw [← comp_whiskerRight_assoc, ht, comp_whiskerRight_assoc]
  simp only [Category.assoc]
  rw [BraidedCategory.braiding_naturality_left_assoc]
  exact congrArg (fun m => _ ≫ _ ≫ m) (hf X)

/-- Two strands beside a leg make it the leg of a product. -/
theorem exists_cable (hj : IsRightDualCoend F j) (P Q : C) (ψ : Q ⟶ (Pᘁ : C)) :
    ∃ Φ : P ⊗ (F ⊗ Q) ⟶ F, ∀ X : C, P ◁ (upLeg j X ▷ Q) ≫ Φ =
      𝟙 _ ⊗≫ (P ⊗ X) ◁ ((Xᘁ : C) ◁ ψ ≫ (rightDualTensorIso P X).inv) ≫ upLeg j (P ⊗ X) := by
  let N (X : C) : P ⊗ ((X ⊗ (Xᘁ : C)) ⊗ Q) ⟶ F :=
    𝟙 _ ⊗≫ (P ⊗ X) ◁ ((Xᘁ : C) ◁ ψ ≫ (rightDualTensorIso P X).inv) ≫ upLeg j (P ⊗ X)
  let T (X : C) : X ⊗ (Xᘁ : C) ≅ (Xᘁ : C) ⊗ X := whiskerRightIso (twist X) _ ≪≫ β_ X (Xᘁ : C)
  have hN : ∀ ⦃X Y : C⦄ (g : X ⟶ Y),
      P ◁ ((g ▷ (Yᘁ : C)) ▷ Q) ≫ N Y = P ◁ ((X ◁ (gᘁ)) ▷ Q) ≫ N X := fun X Y g => by
    calc
      _ = 𝟙 _ ⊗≫ ((P ◁ g) ▷ ((Yᘁ : C) ⊗ Q) ≫
            (P ⊗ Y) ◁ ((Yᘁ : C) ◁ ψ ≫ (rightDualTensorIso P Y).inv)) ≫ upLeg j (P ⊗ Y) := by
        simp only [N]; monoidal
      _ = 𝟙 _ ⊗≫ (P ⊗ X) ◁ ((Yᘁ : C) ◁ ψ ≫ (rightDualTensorIso P Y).inv ≫ (P ◁ g)ᘁ) ≫
            upLeg j (P ⊗ X) := by
        rw [← whisker_exchange, Category.assoc, upLeg_dinatural hj]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = 𝟙 _ ⊗≫ (P ⊗ X) ◁ (((gᘁ) ▷ Q ≫ (Xᘁ : C) ◁ ψ) ≫ (rightDualTensorIso P X).inv) ≫
            upLeg j (P ⊗ X) := by
        rw [← rightAdjointMate_whiskerRight_comp_rightDualTensorIso_inv, ← whisker_exchange,
          Category.assoc]
      _ = _ := by
        simp only [N]; monoidal
  obtain ⟨Φ, hΦ, -⟩ := existsUnique_whisker_comp hj P Q
    (fun X => P ◁ ((T X).inv ▷ Q) ≫ N X) fun X Y g => by
      have ht : g ≫ (twist Y).inv = (twist X).inv ≫ g := by
        rw [Iso.comp_inv_eq, Category.assoc, twist_naturality, Iso.inv_hom_id_assoc]
      simp only [T, Iso.trans_inv, whiskerRightIso_inv]
      have l : (gᘁ) ▷ X ≫ (β_ X (Xᘁ : C)).inv ≫ (twist X).inv ▷ (Xᘁ : C) =
          ((β_ X (Yᘁ : C)).inv ≫ (twist X).inv ▷ (Yᘁ : C)) ≫ X ◁ (gᘁ) := by
        rw [BraidedCategory.braiding_inv_naturality_left_assoc, whisker_exchange, Category.assoc]
      have r : (Yᘁ : C) ◁ g ≫ (β_ Y (Yᘁ : C)).inv ≫ (twist Y).inv ▷ (Yᘁ : C) =
          ((β_ X (Yᘁ : C)).inv ≫ (twist X).inv ▷ (Yᘁ : C)) ≫ g ▷ (Yᘁ : C) := by
        rw [BraidedCategory.braiding_inv_naturality_right_assoc, ← comp_whiskerRight, ht,
          comp_whiskerRight, Category.assoc]
      rw [← whiskerLeft_comp_assoc, ← comp_whiskerRight, l,
        ← whiskerLeft_comp_assoc P ((_ ◁ g) ▷ Q), ← comp_whiskerRight, r]
      simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      exact congrArg (fun m => _ ≫ _ ≫ m) (hN g).symm
  refine ⟨Φ, fun X => ?_⟩
  change P ◁ (upLeg j X ▷ Q) ≫ Φ = N X
  have e : upLeg j X = (T X).hom ≫ j X := (Category.assoc _ _ _).symm
  rw [e, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, hΦ,
    ← whiskerLeft_comp_assoc, hom_inv_whiskerRight, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- A strand through the dotted unknot of a closed arc: the ring on the strand and the arc, then
a maximum on the strand. -/
theorem cable_ring (hj : IsRightDualCoend F j) {E B : C} {e : E ⊗ B ⟶ 𝟙_ C} {R : B ⟶ (Eᘁ : C)}
    (hR : E ◁ R ≫ leftEvaluation E = e) {h : ∀ X : C, X ⟶ X}
    (hnat : ∀ {X Y : C} (g : X ⟶ Y), g ≫ h Y = h X ≫ g) {f : F ⟶ F}
    (hf : ∀ X : C, (Xᘁ : C) ◁ h X ≫ j X = j X ≫ f)
    {ΦB : B ⊗ (F ⊗ (Bᘁ : C)) ⟶ F}
    (hB : ∀ X : C, B ◁ (upLeg j X ▷ (Bᘁ : C)) ≫ ΦB =
      𝟙 _ ⊗≫ (B ⊗ X) ◁ ((Xᘁ : C) ◁ 𝟙 (Bᘁ : C) ≫ (rightDualTensorIso B X).inv) ≫
        upLeg j (B ⊗ X))
    {ΦE : E ⊗ (F ⊗ B) ⟶ F}
    (hE : ∀ X : C, E ◁ (upLeg j X ▷ B) ≫ ΦE =
      𝟙 _ ⊗≫ (E ⊗ X) ◁ ((Xᘁ : C) ◁ R ≫ (rightDualTensorIso E X).inv) ≫ upLeg j (E ⊗ X))
    (U : C) :
    E ◁ B ◁ upLeg j U ⊗≫ E ◁ B ◁ F ◁ leftCoevaluation B ⊗≫ E ◁ (ΦB ≫ f) ▷ B ⊗≫ ΦE =
      𝟙 _ ⊗≫ E ◁ h (B ⊗ U) ▷ (Uᘁ : C) ⊗≫ e ▷ U ▷ (Uᘁ : C) ⊗≫ upLeg j U := by
  let e' : B ⊗ E ⟶ 𝟙_ C := R ▷ E ≫ ε_ E (Eᘁ : C)
  have hee : twistedPairing e' = e := by
    have k := twistedPairing_naturality (𝟙 E) R (e := ε_ E (Eᘁ : C)) (e' := e') (by simp [e'])
    rw [id_whiskerRight, Category.id_comp] at k
    exact k.trans hR
  obtain ⟨S, hS⟩ := exists_pairing_mate e
  have hS' : B ◁ S ≫ leftEvaluation B = e' := by
    have k := twistedPairing_naturality (𝟙 B) S (e := ε_ B (Bᘁ : C)) (e' := e) (by simp [hS])
    rw [id_whiskerRight, Category.id_comp, ← hee, twistedPairing_twistedPairing] at k
    exact k.symm
  have hm : 𝟙 _ ⊗≫ leftCoevaluation B ▷ E ⊗≫ (Bᘁ : C) ◁ e' ⊗≫ 𝟙 _ = S := by
    let Q := leftExactPairing B
    calc
      _ = 𝟙 _ ⊗≫ (leftCoevaluation B ▷ E ≫ ((Bᘁ : C) ⊗ B) ◁ S) ⊗≫
            (Bᘁ : C) ◁ leftEvaluation B ⊗≫ 𝟙 _ := by
        rw [← hS']; monoidal
      _ = 𝟙 _ ⊗≫ S ⊗≫ (@ExactPairing.coevaluation _ _ _ (Bᘁ : C) B Q ▷ (Bᘁ : C) ⊗≫
            (Bᘁ : C) ◁ @ExactPairing.evaluation _ _ _ (Bᘁ : C) B Q) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, leftExactPairing_coevaluation]
        change _ = 𝟙 _ ⊗≫ S ⊗≫ (leftCoevaluation B ▷ (Bᘁ : C) ⊗≫
          (Bᘁ : C) ◁ leftEvaluation B) ⊗≫ 𝟙 _
        monoidal
      _ = _ := by
        rw [@evaluation_coevaluation'' _ _ _ (Bᘁ : C) B Q]; monoidal
  let g : E ⊗ (B ⊗ U) ⟶ U := 𝟙 _ ⊗≫ e ▷ U ⊗≫ 𝟙 _
  let M : (Uᘁ : C) ⟶ ((E ⊗ (B ⊗ U) : C)ᘁ : C) :=
    𝟙 _ ⊗≫ (Uᘁ : C) ◁ leftCoevaluation B ⊗≫ (rightDualTensorIso B U).inv ▷ B ⊗≫
      ((B ⊗ U : C)ᘁ : C) ◁ R ≫ (rightDualTensorIso E (B ⊗ U)).inv
  have hM : M = gᘁ := by
    apply hom_rightDual_ext (X := E ⊗ (B ⊗ U))
    rw [rightAdjointMate_comp_evaluation]
    calc
      _ = 𝟙 _ ⊗≫ (Uᘁ : C) ◁ leftCoevaluation B ▷ (E ⊗ (B ⊗ U)) ⊗≫
            (((rightDualTensorIso B U).inv ▷ B ▷ (E ⊗ (B ⊗ U)) ≫
              (((B ⊗ U : C)ᘁ : C) ◁ R) ▷ (E ⊗ (B ⊗ U)))) ≫
            (rightDualTensorIso E (B ⊗ U)).inv ▷ (E ⊗ (B ⊗ U)) ≫
              ε_ (E ⊗ (B ⊗ U)) ((E ⊗ (B ⊗ U) : C)ᘁ : C) := by
        simp only [M]; monoidal
      _ = 𝟙 _ ⊗≫ (Uᘁ : C) ◁ leftCoevaluation B ▷ (E ⊗ (B ⊗ U)) ⊗≫
            (((rightDualTensorIso B U).inv ▷ (B ⊗ E) ≫ ((B ⊗ U : C)ᘁ : C) ◁ e') ▷ (B ⊗ U)) ⊗≫
            ε_ (B ⊗ U) ((B ⊗ U : C)ᘁ : C) := by
        rw [rightDualTensorIso_inv_comp_evaluation, Canon.tensor_evaluation]
        simp only [e']; monoidal
      _ = 𝟙 _ ⊗≫ (Uᘁ : C) ◁ (𝟙 E ⊗≫ leftCoevaluation B ▷ E ⊗≫ (Bᘁ : C) ◁ e' ⊗≫ 𝟙 (Bᘁ : C)) ▷
            (B ⊗ U) ⊗≫
            ((rightDualTensorIso B U).inv ▷ (B ⊗ U) ≫ ε_ (B ⊗ U) ((B ⊗ U : C)ᘁ : C)) := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (Uᘁ : C) ◁ (S ▷ B ≫ ε_ B (Bᘁ : C)) ▷ U ⊗≫ ε_ U (Uᘁ : C) := by
        rw [hm, rightDualTensorIso_inv_comp_evaluation, Canon.tensor_evaluation]; monoidal
      _ = _ := by
        rw [hS]; simp only [g]; monoidal
  calc
    _ = 𝟙 _ ⊗≫ E ◁ B ◁ (upLeg j U ▷ 𝟙_ C ≫ F ◁ leftCoevaluation B) ⊗≫
          E ◁ (ΦB ≫ f) ▷ B ⊗≫ ΦE := by monoidal
    _ = 𝟙 _ ⊗≫ E ◁ B ◁ (U ⊗ (Uᘁ : C)) ◁ leftCoevaluation B ⊗≫
          E ◁ ((B ◁ (upLeg j U ▷ (Bᘁ : C)) ≫ ΦB) ≫ f) ▷ B ⊗≫ ΦE := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ E ◁ B ◁ (U ⊗ (Uᘁ : C)) ◁ leftCoevaluation B ⊗≫
          E ◁ (B ⊗ U) ◁ (rightDualTensorIso B U).inv ▷ B ⊗≫
            E ◁ (upLeg j (B ⊗ U) ≫ f) ▷ B ⊗≫ ΦE := by
      rw [hB]; monoidal
    _ = 𝟙 _ ⊗≫ E ◁ (((B ⊗ U) ◁ (𝟙 (Uᘁ : C) ⊗≫ (Uᘁ : C) ◁ leftCoevaluation B ⊗≫
            (rightDualTensorIso B U).inv ▷ B)) ≫
              h (B ⊗ U) ▷ (((B ⊗ U : C)ᘁ : C) ⊗ B)) ⊗≫
          (E ◁ (upLeg j (B ⊗ U) ▷ B) ≫ ΦE) := by
      rw [← upLeg_natural hnat hf]; monoidal
    _ = 𝟙 _ ⊗≫ E ◁ h (B ⊗ U) ▷ (Uᘁ : C) ⊗≫
          ((E ⊗ (B ⊗ U)) ◁ M ≫ upLeg j (E ⊗ (B ⊗ U))) := by
      rw [whisker_exchange, hE]
      simp only [M]
      monoidal
    _ = _ := by
      rw [hM, ← upLeg_dinatural hj]
      simp only [g]; monoidal

/-- The product with the unit: the unit leg between two strands is the leg of their pair. -/
theorem cable_unit (hj : IsRightDualCoend F j) {E B : C} {R : B ⟶ (Eᘁ : C)}
    {ΦE : E ⊗ (F ⊗ B) ⟶ F}
    (hE : ∀ X : C, E ◁ (upLeg j X ▷ B) ≫ ΦE =
      𝟙 _ ⊗≫ (E ⊗ X) ◁ ((Xᘁ : C) ◁ R ≫ (rightDualTensorIso E X).inv) ≫ upLeg j (E ⊗ X)) :
    𝟙 _ ⊗≫ E ◁ (η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ≫ (β_ (𝟙_ C) ((𝟙_ C)ᘁ : C)).hom ≫ j (𝟙_ C)) ▷ B ⊗≫
      ΦE = E ◁ R ≫ upLeg j E := by
  have hu : η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ≫ (β_ (𝟙_ C) ((𝟙_ C)ᘁ : C)).hom ≫ j (𝟙_ C) =
      η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ≫ upLeg j (𝟙_ C) := by
    simp [upLeg, twist_tensorUnit]
  let ι : B ⟶ ((E ⊗ 𝟙_ C : C)ᘁ : C) :=
    𝟙 _ ⊗≫ η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ▷ B ⊗≫ ((𝟙_ C)ᘁ : C) ◁ R ≫ (rightDualTensorIso E (𝟙_ C)).inv
  have hι : ι = R ≫ ((ρ_ E).hom)ᘁ := by
    apply hom_rightDual_ext (X := E ⊗ 𝟙_ C)
    calc
      _ = 𝟙 _ ⊗≫ η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ▷ B ▷ (E ⊗ 𝟙_ C) ⊗≫
            (((𝟙_ C)ᘁ : C) ◁ R) ▷ (E ⊗ 𝟙_ C) ≫
            (rightDualTensorIso E (𝟙_ C)).inv ▷ (E ⊗ 𝟙_ C) ≫
              ε_ (E ⊗ 𝟙_ C) ((E ⊗ 𝟙_ C : C)ᘁ : C) := by
        simp only [ι]; monoidal
      _ = 𝟙 _ ⊗≫ (η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ▷ (B ⊗ E) ≫
            (𝟙_ C ⊗ ((𝟙_ C)ᘁ : C)) ◁ (R ▷ E ≫ ε_ E (Eᘁ : C))) ⊗≫
            ε_ (𝟙_ C) ((𝟙_ C)ᘁ : C) := by
        rw [rightDualTensorIso_inv_comp_evaluation, Canon.tensor_evaluation]
        monoidal
      _ = 𝟙 _ ⊗≫ (R ▷ E ≫ ε_ E (Eᘁ : C)) ⊗≫
            (η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ▷ 𝟙_ C ≫ (α_ (𝟙_ C) ((𝟙_ C)ᘁ : C) (𝟙_ C)).hom ≫
              𝟙_ C ◁ ε_ (𝟙_ C) ((𝟙_ C)ᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by
        rw [evaluation_coevaluation, comp_whiskerRight R, Category.assoc,
          rightAdjointMate_comp_evaluation]
        monoidal
  rw [hu]
  calc
    _ = 𝟙 _ ⊗≫ E ◁ η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ▷ B ⊗≫
          (E ◁ (upLeg j (𝟙_ C) ▷ B) ≫ ΦE) := by monoidal
    _ = (ρ_ E).inv ▷ B ≫ (E ⊗ 𝟙_ C) ◁ ι ≫ upLeg j (E ⊗ 𝟙_ C) := by
      rw [hE]; simp only [ι]; monoidal
    _ = (ρ_ E).inv ▷ B ≫ (E ⊗ 𝟙_ C) ◁ R ≫ (ρ_ E).hom ▷ (Eᘁ : C) ≫ upLeg j E := by
      rw [hι, upLeg_dinatural hj, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = _ := by
      rw [whisker_exchange_assoc, inv_hom_whiskerRight_assoc]

end Kirby.KL
