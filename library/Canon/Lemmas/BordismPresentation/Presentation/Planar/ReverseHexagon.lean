/-
The second hexagon is the first for the reverse braiding.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.ModularPresentation
import Canon.Lemmas.BordismPresentation.Presentation.Category.ConjugateCounit
import Canon.Lemmas.BordismPresentation.Presentation.Planar.Lantern
import Canon.Lemmas.BordismPresentation.Presentation.Planar.TensorWhisker

/-!
# The hexagon of the reverse braiding

In a sylleptic monoidal bicategory the hexagon equation for braiding a product past a factor says
that the reverse braiding satisfies the hexagon equation for braiding a factor past a product.
The structural content is that the two hexagonators, with the syllepsis, cancel a round trip
(`BordismPresentation.Planar.roundTrip`), which is the compatibility of the syllepsis with the
hexagonators read through the mates.

## Main results

* `BordismPresentation.Planar.hexagonLaw_reverseBraid`: the equation for the reverse braiding.
* `BordismPresentation.Planar.lantern_of_hexagons`: the lantern from the two hexagon equations and
  the balance equation.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace BordismPresentation.Planar

variable {B : Type u} [Bicategory.{w, v} B] {S : TensorAssociator B} {A : B} {β : Braiding S}
  (σ : Syllepsis β)

/-- The syllepsis on the last two of three factors undoes the inserted inverse braiding. -/
theorem counit_last :
    (S.tensorHomIso (Iso.refl (𝟙 A)) (σ.app A A).symm).hom ▷ S.tensorHom (𝟙 A) (β.bApp A A) ≫
        S.leftTensorCounit A (σ.fullTwistIso A A).hom =
      (S.tensorAdjunction (Adjunction.id A) (β.bAdjunction A A)).counit := by
  have h := tensorMap₂_whiskerRight_right S (X := A) (σ.app A A).inv (β.bApp A A)
  have h' : (S.tensorHomIso (Iso.refl (𝟙 A)) (σ.app A A).symm).hom ▷
      S.tensorHom (𝟙 A) (β.bApp A A) = (S.tensorCompLeft A _ (β.bApp A A)).inv ≫
        tensorMap₂ S.tensor (𝟙 (𝟙 A)) ((σ.app A A).inv ▷ β.bApp A A) ≫
          (S.tensorCompLeft A _ (β.bApp A A)).hom := by
    rw [h]; simp [TensorAssociator.tensorHomIso]
  rw [h']
  simp only [TensorAssociator.leftTensorCounit, Category.assoc, Iso.hom_inv_id_assoc,
    TensorAssociator.tensorAdjunction, Pseudofunctor.mapAdjunction_counit]
  simp only [TensorAssociator.tensorCompLeft, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    TensorAssociator.tensorHomIso, PrelaxFunctor.map₂Iso_inv, TensorAssociator.tensorIdIso,
    Syllepsis.fullTwistIso, Iso.trans_hom, whiskerRightIso_hom]
  rw [tensorator, Iso.symm_hom]
  congr 1
  change tensorMap₂ S.tensor (λ_ (𝟙 A)).hom (𝟙 _) ≫ _ = _
  simp only [← Category.assoc, ← tensorMap₂_comp, Category.comp_id, Category.id_comp,
    inv_hom_whiskerRight]
  rw [unitors_equal]
  rfl

/-- The syllepsis on the first two of three factors undoes the inserted inverse braiding. -/
theorem counit_first :
    (S.tensorHomIso (σ.app A A).symm (Iso.refl (𝟙 A))).hom ▷ S.tensorHom (β.bApp A A) (𝟙 A) ≫
        S.rightTensorCounit (σ.fullTwistIso A A).hom A =
      (S.tensorAdjunction (β.bAdjunction A A) (Adjunction.id A)).counit := by
  have h := tensorMap₂_whiskerRight_left S (X := A) (σ.app A A).inv (β.bApp A A)
  have h' : (S.tensorHomIso (σ.app A A).symm (Iso.refl (𝟙 A))).hom ▷
      S.tensorHom (β.bApp A A) (𝟙 A) = (S.tensorCompRight _ (β.bApp A A) A).inv ≫
        tensorMap₂ S.tensor ((σ.app A A).inv ▷ β.bApp A A) (𝟙 (𝟙 A)) ≫
          (S.tensorCompRight _ (β.bApp A A) A).hom := by
    rw [h]; simp [TensorAssociator.tensorHomIso]
  rw [h']
  simp only [TensorAssociator.rightTensorCounit, Category.assoc, Iso.hom_inv_id_assoc,
    TensorAssociator.tensorAdjunction, Pseudofunctor.mapAdjunction_counit]
  simp only [TensorAssociator.tensorCompRight, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    TensorAssociator.tensorHomIso, PrelaxFunctor.map₂Iso_inv, TensorAssociator.tensorIdIso,
    Syllepsis.fullTwistIso, Iso.trans_hom, whiskerRightIso_hom]
  rw [tensorator, Iso.symm_hom]
  congr 1
  change tensorMap₂ S.tensor (𝟙 _) (λ_ (𝟙 A)).hom ≫ _ = _
  simp only [← Category.assoc, ← tensorMap₂_comp, Category.comp_id, Category.id_comp,
    inv_hom_whiskerRight]
  rw [unitors_equal]
  rfl

variable (H : Hexagonators β)

/-- The two hexagonators and the syllepsis cancel a round trip. -/
theorem roundTrip (hR : σ.CompatR H) :
    (H.hexR A A A).hom ▷ (S.tensorHom (𝟙 A) (β.bApp A A) ≫ S.assocInvApp A A A ≫
          S.tensorHom (β.bApp A A) (𝟙 A)) ⊗≫
        (S.tensorHom (β.bApp A A) (𝟙 A) ≫ S.assocApp A A A) ◁
          S.leftTensorCounit A (σ.fullTwistIso A A).hom ▷
            (S.assocInvApp A A A ≫ S.tensorHom (β.bApp A A) (𝟙 A)) ⊗≫
        S.tensorHom (β.bApp A A) (𝟙 A) ◁ (S.assocUnitIso A A A).inv ▷
          S.tensorHom (β.bApp A A) (𝟙 A) ⊗≫
        S.rightTensorCounit (σ.fullTwistIso A A).hom A =
      (S.assocApp A A A ≫ β.bApp A (S.tensorObj A A) ≫ S.assocApp A A A) ◁
          (H.hexS A A A).inv ⊗≫
        (S.assocApp A A A ≫ β.bApp A (S.tensorObj A A)) ◁ (S.assocUnitIso A A A).inv ▷
          (β.bApp (S.tensorObj A A) A ≫ S.assocInvApp A A A) ⊗≫
        S.assocApp A A A ◁ (σ.fullTwistIso A (S.tensorObj A A)).hom ▷ S.assocInvApp A A A ⊗≫
        (S.assocUnitIso A A A).inv := by
  let adj₁ := (S.tensorAdjunction (Adjunction.id A) (β.bAdjunction A A)).comp
    ((S.assocInvAdjunction A A A).comp
      (S.tensorAdjunction (β.bAdjunction A A) (Adjunction.id A)))
  let adj₂ := (S.assocInvAdjunction A A A).comp
    ((β.bAdjunction (S.tensorObj A A) A).comp (S.assocInvAdjunction A A A))
  have key : (H.hexSConj A A A).inv ▷ (S.tensorHom (𝟙 A) (β.bApp A A) ≫
      S.assocInvApp A A A ≫ S.tensorHom (β.bApp A A) (𝟙 A)) ≫ adj₁.counit =
      ((S.assocApp A A A ≫ β.bInvApp (S.tensorObj A A) A) ≫ S.assocApp A A A) ◁
        (H.hexS A A A).inv ≫ adj₂.counit :=
    conjugateEquiv_counit adj₂ adj₁ (H.hexS A A A).inv
  have hB : (β.bAdjunction (S.tensorObj A A) A).counit = (β.bCounitIso (S.tensorObj A A) A).hom :=
    rfl
  have hI : (S.assocInvAdjunction A A A).counit = (S.assocUnitIso A A A).inv := rfl
  simp only [adj₁, adj₂, Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit,
    ← counit_first σ, ← counit_last σ, hB, hI, Syllepsis.fullTwistIso, Iso.trans_hom,
    whiskerRightIso_hom] at key
  simp only [Syllepsis.fullTwistIso, Iso.trans_hom, whiskerRightIso_hom]
  rw [hR A A A]
  simp only [Syllepsis.compatRSide]
  calc
    _ = 𝟙 _ ⊗≫ (S.assocApp A A A ◁ (σ.app A (S.tensorObj A A)).hom) ▷
          (S.assocApp A A A ≫ S.tensorHom (𝟙 A) (β.bApp A A) ≫ S.assocInvApp A A A ≫
            S.tensorHom (β.bApp A A) (𝟙 A)) ⊗≫
        (H.hexSConj A A A).inv ▷ (S.tensorHom (𝟙 A) (β.bApp A A) ≫ S.assocInvApp A A A ≫
          S.tensorHom (β.bApp A A) (𝟙 A)) ⊗≫
        ((S.tensorHomIso (σ.app A A).symm (Iso.refl (𝟙 A))).hom ▷
            ((S.assocApp A A A ≫ S.tensorHom (𝟙 A) (β.bInvApp A A) ≫
              S.tensorHom (𝟙 A) (β.bApp A A) ≫ S.assocInvApp A A A) ≫
              S.tensorHom (β.bApp A A) (𝟙 A)) ≫
          S.tensorHom (β.bApp A A) (𝟙 A) ◁ ((𝟙 _ ⊗≫ S.assocApp A A A ◁
            ((S.tensorHomIso (Iso.refl (𝟙 A)) (σ.app A A).symm).hom ▷
              S.tensorHom (𝟙 A) (β.bApp A A) ≫
              S.leftTensorCounit A ((σ.app A A).hom ▷ β.bApp A A ≫ (β.bCounitIso A A).hom)) ▷
              S.assocInvApp A A A ⊗≫ (S.assocUnitIso A A A).inv) ▷
            S.tensorHom (β.bApp A A) (𝟙 A))) ⊗≫
        S.rightTensorCounit ((σ.app A A).hom ▷ β.bApp A A ≫ (β.bCounitIso A A).hom) A := by
      bicategory
    _ = 𝟙 _ ⊗≫ (S.assocApp A A A ◁ (σ.app A (S.tensorObj A A)).hom) ▷
          (S.assocApp A A A ≫ S.tensorHom (𝟙 A) (β.bApp A A) ≫ S.assocInvApp A A A ≫
            S.tensorHom (β.bApp A A) (𝟙 A)) ⊗≫
        ((H.hexSConj A A A).inv ▷ (S.tensorHom (𝟙 A) (β.bApp A A) ≫ S.assocInvApp A A A ≫
          S.tensorHom (β.bApp A A) (𝟙 A)) ≫
          (𝟙 _ ⊗≫ (S.tensorHom (β.bInvApp A A) (𝟙 A) ≫ S.assocApp A A A) ◁
            ((S.tensorHomIso (Iso.refl (𝟙 A)) (σ.app A A).symm).hom ▷
              S.tensorHom (𝟙 A) (β.bApp A A) ≫
              S.leftTensorCounit A ((σ.app A A).hom ▷ β.bApp A A ≫ (β.bCounitIso A A).hom)) ▷
            (S.assocInvApp A A A ≫ S.tensorHom (β.bApp A A) (𝟙 A)) ⊗≫
          𝟙 ((S.tensorHom (β.bInvApp A A) (𝟙 A) ≫ S.assocApp A A A) ≫
            S.assocInvApp A A A ≫ S.tensorHom (β.bApp A A) (𝟙 A)) ⊗≫
          S.tensorHom (β.bInvApp A A) (𝟙 A) ◁ (S.assocUnitIso A A A).inv ▷
            S.tensorHom (β.bApp A A) (𝟙 A) ⊗≫
          ((S.tensorHomIso (σ.app A A).symm (Iso.refl (𝟙 A))).hom ▷
              S.tensorHom (β.bApp A A) (𝟙 A) ≫
            S.rightTensorCounit ((σ.app A A).hom ▷ β.bApp A A ≫
              (β.bCounitIso A A).hom) A))) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ S.assocApp A A A ◁ ((σ.app A (S.tensorObj A A)).hom ▷
          (S.assocApp A A A ≫ S.tensorHom (𝟙 A) (β.bApp A A) ≫ S.assocInvApp A A A ≫
            S.tensorHom (β.bApp A A) (𝟙 A)) ≫
          β.bInvApp (S.tensorObj A A) A ◁
            (𝟙 (S.assocApp A A A ≫ S.tensorHom (𝟙 A) (β.bApp A A) ≫ S.assocInvApp A A A ≫
              S.tensorHom (β.bApp A A) (𝟙 A)) ⊗≫ S.assocApp A A A ◁ (H.hexS A A A).inv ⊗≫
            (S.assocUnitIso A A A).inv ▷ (β.bApp (S.tensorObj A A) A ≫
              S.assocInvApp A A A) ⊗≫
            𝟙 (β.bApp (S.tensorObj A A) A ≫ S.assocInvApp A A A))) ⊗≫
        S.assocApp A A A ◁ (β.bCounitIso (S.tensorObj A A) A).hom ▷ S.assocInvApp A A A ⊗≫
          (S.assocUnitIso A A A).inv := by
      refine Eq.trans ?_ (Eq.trans (congrArg
        (fun t => 𝟙 ((S.assocApp A A A ≫ β.bApp A (S.tensorObj A A) ≫ S.assocApp A A A) ≫
            S.tensorHom (𝟙 A) (β.bApp A A) ≫ S.assocInvApp A A A ≫
              S.tensorHom (β.bApp A A) (𝟙 A)) ⊗≫
          (S.assocApp A A A ◁ (σ.app A (S.tensorObj A A)).hom) ▷
            (S.assocApp A A A ≫ S.tensorHom (𝟙 A) (β.bApp A A) ≫ S.assocInvApp A A A ≫
              S.tensorHom (β.bApp A A) (𝟙 A)) ⊗≫
          t ⊗≫ 𝟙 (𝟙 (S.tensorObj (S.tensorObj A A) A))) key) ?_)
      · bicategory
      · bicategory
    _ = _ := by
      rw [← whisker_exchange]
      bicategory

variable (m : S.tensorObj A A ⟶ A) (α : leftProduct m ≅ S.assocApp A A A ≫ rightProduct m)
  (c : m ≅ β.bApp A A ≫ m)

/-- The full twist is natural in a multiplication on the second factor. -/
theorem fullTwist_natural :
    (β.bNat (𝟙 A) m).inv ▷ β.bApp A A ⊗≫
        S.tensorHom (𝟙 A) m ◁ (σ.fullTwistIso A A).hom ⊗≫ 𝟙 (S.tensorHom (𝟙 A) m) =
      𝟙 _ ⊗≫ β.bApp A (S.tensorObj A A) ◁ (β.bNat m (𝟙 A)).hom ⊗≫
        (σ.fullTwistIso A (S.tensorObj A A)).hom ▷ S.tensorHom (𝟙 A) m ⊗≫ 𝟙 _ := by
  have hσ : S.tensorHom (𝟙 A) m ◁ (σ.app A A).hom =
      (β.bNat (𝟙 A) m).hom ≫ (σ.app A (S.tensorObj A A)).hom ▷ S.tensorHom m (𝟙 A) ≫
        (β.bInvNat m (𝟙 A)).inv := by
    rw [← reassoc_of% σ.naturality (𝟙 A) m, Iso.hom_inv_id, Category.comp_id]
  have hc : S.tensorHom (𝟙 A) m ◁ (β.bCounitIso A A).hom ⊗≫ 𝟙 (S.tensorHom (𝟙 A) m) =
      𝟙 _ ⊗≫ (β.bInvNat m (𝟙 A)).hom ▷ β.bApp A A ⊗≫
        β.bInvApp (S.tensorObj A A) A ◁ (β.bNat m (𝟙 A)).hom ⊗≫
        (β.bCounitIso (S.tensorObj A A) A).hom ▷ S.tensorHom (𝟙 A) m ⊗≫ 𝟙 _ := by
    have h := β.counit.hom.as.naturality (a := (S.tensorObj A A, A)) (b := (A, A)) (m ×ₘ 𝟙 A)
    simp at h
    have h' : S.tensorHom (𝟙 A) m ◁ (β.bCounitIso A A).hom ≫
        (ρ_ (S.tensorHom (𝟙 A) m)).hom ≫ (λ_ (S.tensorHom (𝟙 A) m)).inv =
      ((α_ (S.tensorHom (𝟙 A) m) (β.bInvApp A A) (β.bApp A A)).inv ≫
          (β.bInvNat m (𝟙 A)).hom ▷ β.bApp A A ≫ (α_ _ _ _).hom ≫
            β.bInvApp (S.tensorObj A A) A ◁ (β.bNat m (𝟙 A)).hom ≫ (α_ _ _ _).inv) ≫
        (β.bCounitIso (S.tensorObj A A) A).hom ▷ S.tensorHom (𝟙 A) m := h
    calc
      _ = (S.tensorHom (𝟙 A) m ◁ (β.bCounitIso A A).hom ≫ (ρ_ _).hom ≫ (λ_ _).inv) ⊗≫
          𝟙 (S.tensorHom (𝟙 A) m) := by bicategory
      _ = _ := by rw [h']; bicategory
  simp only [Syllepsis.fullTwistIso, Iso.trans_hom, whiskerRightIso_hom]
  calc
    _ = (β.bNat (𝟙 A) m).inv ▷ β.bApp A A ⊗≫
        (S.tensorHom (𝟙 A) m ◁ (σ.app A A).hom) ▷ β.bApp A A ⊗≫
        (S.tensorHom (𝟙 A) m ◁ (β.bCounitIso A A).hom ⊗≫ 𝟙 (S.tensorHom (𝟙 A) m)) := by
      bicategory
    _ = 𝟙 _ ⊗≫ ((β.bNat (𝟙 A) m).inv ≫ (β.bNat (𝟙 A) m).hom) ▷ β.bApp A A ⊗≫
        (σ.app A (S.tensorObj A A)).hom ▷ S.tensorHom m (𝟙 A) ▷ β.bApp A A ⊗≫
        ((β.bInvNat m (𝟙 A)).inv ≫ (β.bInvNat m (𝟙 A)).hom) ▷ β.bApp A A ⊗≫
        β.bInvApp (S.tensorObj A A) A ◁ (β.bNat m (𝟙 A)).hom ⊗≫
        (β.bCounitIso (S.tensorObj A A) A).hom ▷ S.tensorHom (𝟙 A) m ⊗≫ 𝟙 _ := by
      rw [hσ, hc]
      bicategory
    _ = 𝟙 _ ⊗≫ ((σ.app A (S.tensorObj A A)).hom ▷ (S.tensorHom m (𝟙 A) ≫ β.bApp A A) ≫
          β.bInvApp (S.tensorObj A A) A ◁ (β.bNat m (𝟙 A)).hom) ⊗≫
        (β.bCounitIso (S.tensorObj A A) A).hom ▷ S.tensorHom (𝟙 A) m ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, Iso.inv_hom_id]
      bicategory
    _ = _ := by
      rw [← whisker_exchange]
      bicategory

/-- The reverse braiding on the last two inputs, undone. -/
theorem lastBraid_reverseBraid_inv :
    (lastBraid m (reverseBraid σ m c)).inv =
      S.tensorHom (𝟙 A) (β.bApp A A) ◁ (lastBraid m c).hom ≫ (α_ _ _ _).inv ≫
        S.leftTensorCounit A (σ.fullTwistIso A A).hom ▷ rightProduct m ≫ (λ_ _).hom := by
  have h : (S.tensorCompLeft A (β.bApp A A) m).inv ≫
      tensorMap₂ S.tensor (𝟙 (𝟙 A)) (reverseBraid σ m c).inv =
      S.tensorHom (𝟙 A) (β.bApp A A) ◁ (tensorMap₂ S.tensor (𝟙 (𝟙 A)) c.hom ≫
        (S.tensorCompLeft A (β.bApp A A) m).hom) ≫ (α_ _ _ _).inv ≫
        S.leftTensorCounit A (σ.fullTwistIso A A).hom ▷ S.tensorHom (𝟙 A) m ≫ (λ_ _).hom := by
    have ha : tensorMap₂ S.tensor (𝟙 (𝟙 A)) (α_ (β.bApp A A) (β.bApp A A) m).inv =
        (S.tensorCompLeft A (β.bApp A A) (β.bApp A A ≫ m)).hom ≫
          S.tensorHom (𝟙 A) (β.bApp A A) ◁ (S.tensorCompLeft A (β.bApp A A) m).hom ≫
            (α_ _ _ _).inv ≫
              (S.tensorCompLeft A (β.bApp A A) (β.bApp A A)).inv ▷ S.tensorHom (𝟙 A) m ≫
                (S.tensorCompLeft A (β.bApp A A ≫ β.bApp A A) m).inv := by
      rw [← cancel_epi
        (S.tensorHomIso (Iso.refl (𝟙 A)) (α_ (β.bApp A A) (β.bApp A A) m)).hom]
      change tensorMap₂ S.tensor (𝟙 (𝟙 A)) (α_ _ _ _).hom ≫ _ =
        tensorMap₂ S.tensor (𝟙 (𝟙 A)) (α_ _ _ _).hom ≫ _
      rw [← tensorMap₂_comp, Category.comp_id, Iso.hom_inv_id, tensorMap₂_id,
        tensorMap₂_associator_right]
      simp
    change (S.tensorCompLeft A (β.bApp A A) m).inv ≫ tensorMap₂ S.tensor (𝟙 (𝟙 A))
      (β.bApp A A ◁ c.hom ≫ (α_ _ _ _).inv ≫ (σ.fullTwistIso A A).hom ▷ m ≫ (λ_ m).hom) = _
    conv_lhs => rw [show (𝟙 (𝟙 A)) = 𝟙 (𝟙 A) ≫ 𝟙 (𝟙 A) ≫ 𝟙 (𝟙 A) ≫ 𝟙 (𝟙 A) by simp]
    simp only [tensorMap₂_comp, tensorMap₂_whiskerLeft_right, tensorMap₂_whiskerRight_right,
      tensorMap₂_leftUnitor_right, ha, TensorAssociator.leftTensorCounit, Category.assoc,
      Iso.inv_hom_id_assoc, comp_whiskerRight, whiskerLeft_comp]
  simp only [lastBraid, Iso.trans_inv, Iso.trans_hom, whiskerRightIso_inv, whiskerRightIso_hom]
  calc
    _ = (α_ _ _ _).inv ≫ ((S.tensorCompLeft A (β.bApp A A) m).inv ≫
        tensorMap₂ S.tensor (𝟙 (𝟙 A)) (reverseBraid σ m c).inv) ▷ m := rfl
    _ = _ := by
      rw [h]; simp [TensorAssociator.tensorHomIso]

/-- The reverse braiding on the first two inputs, undone. -/
theorem innerBraid_reverseBraid_inv :
    (innerBraid m (reverseBraid σ m c)).inv =
      S.tensorHom (β.bApp A A) (𝟙 A) ◁ (innerBraid m c).hom ≫ (α_ _ _ _).inv ≫
        S.rightTensorCounit (σ.fullTwistIso A A).hom A ▷ leftProduct m ≫ (λ_ _).hom := by
  have h : (S.tensorCompRight (β.bApp A A) m A).inv ≫
      tensorMap₂ S.tensor (reverseBraid σ m c).inv (𝟙 (𝟙 A)) =
      S.tensorHom (β.bApp A A) (𝟙 A) ◁ (tensorMap₂ S.tensor c.hom (𝟙 (𝟙 A)) ≫
        (S.tensorCompRight (β.bApp A A) m A).hom) ≫ (α_ _ _ _).inv ≫
        S.rightTensorCounit (σ.fullTwistIso A A).hom A ▷ S.tensorHom m (𝟙 A) ≫ (λ_ _).hom := by
    have ha : tensorMap₂ S.tensor (α_ (β.bApp A A) (β.bApp A A) m).inv (𝟙 (𝟙 A)) =
        (S.tensorCompRight (β.bApp A A) (β.bApp A A ≫ m) A).hom ≫
          S.tensorHom (β.bApp A A) (𝟙 A) ◁ (S.tensorCompRight (β.bApp A A) m A).hom ≫
            (α_ _ _ _).inv ≫
              (S.tensorCompRight (β.bApp A A) (β.bApp A A) A).inv ▷ S.tensorHom m (𝟙 A) ≫
                (S.tensorCompRight (β.bApp A A ≫ β.bApp A A) m A).inv := by
      rw [← cancel_epi
        (S.tensorHomIso (α_ (β.bApp A A) (β.bApp A A) m) (Iso.refl (𝟙 A))).hom]
      change tensorMap₂ S.tensor (α_ _ _ _).hom (𝟙 (𝟙 A)) ≫ _ =
        tensorMap₂ S.tensor (α_ _ _ _).hom (𝟙 (𝟙 A)) ≫ _
      rw [← tensorMap₂_comp, Category.comp_id, Iso.hom_inv_id, tensorMap₂_id,
        tensorMap₂_associator_left]
      simp
    change (S.tensorCompRight (β.bApp A A) m A).inv ≫ tensorMap₂ S.tensor
      (β.bApp A A ◁ c.hom ≫ (α_ _ _ _).inv ≫ (σ.fullTwistIso A A).hom ▷ m ≫ (λ_ m).hom)
      (𝟙 (𝟙 A)) = _
    conv_lhs => rw [show (𝟙 (𝟙 A)) = 𝟙 (𝟙 A) ≫ 𝟙 (𝟙 A) ≫ 𝟙 (𝟙 A) ≫ 𝟙 (𝟙 A) by simp]
    simp only [tensorMap₂_comp, tensorMap₂_whiskerLeft_left, tensorMap₂_whiskerRight_left,
      tensorMap₂_leftUnitor_left, ha, TensorAssociator.rightTensorCounit, Category.assoc,
      Iso.inv_hom_id_assoc, comp_whiskerRight, whiskerLeft_comp]
  simp only [innerBraid, Iso.trans_inv, Iso.trans_hom, whiskerRightIso_inv, whiskerRightIso_hom]
  calc
    _ = (α_ _ _ _).inv ≫ ((S.tensorCompRight (β.bApp A A) m A).inv ≫
        tensorMap₂ S.tensor (reverseBraid σ m c).inv (𝟙 (𝟙 A))) ▷ m := rfl
    _ = _ := by
      rw [h]; simp [TensorAssociator.tensorHomIso]

/-- The associator read through the inverse equivalence and back. -/
theorem assocInv_unit :
    𝟙 _ ⊗≫ S.assocApp A A A ◁ (Pseudomonoid.assocInv m α).hom ⊗≫
        (S.assocUnitIso A A A).inv ▷ leftProduct m ⊗≫ 𝟙 (leftProduct m) = α.inv := by
  have ht : rightZigzag (S.assocCounitIso A A A).inv (S.assocUnitIso A A A).inv =
      (ρ_ _).hom ≫ (λ_ _).inv := (S.assocInvAdjunction A A A).right_triangle
  simp only [Pseudomonoid.assocInv, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ S.assocApp A A A ◁ (S.assocCounitIso A A A).inv ▷ rightProduct m ⊗≫
        ((S.assocApp A A A ≫ S.assocInvApp A A A) ◁ α.inv ≫
          (S.assocUnitIso A A A).inv ▷ leftProduct m) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ rightZigzag (S.assocCounitIso A A A).inv (S.assocUnitIso A A A).inv ▷
        rightProduct m ⊗≫ α.inv := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [ht]; bicategory

variable {σ H m α c}

/-- The braiding of the first two factors with the third, read from the second hexagon. -/
theorem middle_eq_of_hexagonLaw' (h' : BalancedPseudomonoid.HexagonLaw' H m α c) :
    α.inv ⊗≫ S.tensorHom m (𝟙 A) ◁ c.hom ⊗≫ (β.bNat m (𝟙 A)).hom ▷ m ⊗≫
        β.bApp (S.tensorObj A A) A ◁ (Pseudomonoid.assocInv m α).hom ⊗≫
        𝟙 (β.bApp (S.tensorObj A A) A ≫ S.assocInvApp A A A ≫ leftProduct m) =
      𝟙 _ ⊗≫ S.assocApp A A A ◁ ((lastBraid m c).hom ≫
          S.tensorHom (𝟙 A) (β.bApp A A) ◁ ((Pseudomonoid.assocInv m α).hom ≫
            S.assocInvApp A A A ◁ (innerBraid m c).hom)) ⊗≫
        S.assocApp A A A ◁ (H.hexS A A A).inv ▷ leftProduct m ⊗≫
        (S.assocUnitIso A A A).inv ▷ (β.bApp (S.tensorObj A A) A ≫ S.assocInvApp A A A ≫
          leftProduct m) ⊗≫
        𝟙 (β.bApp (S.tensorObj A A) A ≫ S.assocInvApp A A A ≫ leftProduct m) := by
  have ht : rightZigzag (S.assocCounitIso A A A).inv (S.assocUnitIso A A A).inv =
      (ρ_ _).hom ≫ (λ_ _).inv := (S.assocInvAdjunction A A A).right_triangle
  unfold BalancedPseudomonoid.HexagonLaw' at h'
  symm
  calc
    _ = 𝟙 _ ⊗≫ S.assocApp A A A ◁
          ((S.tensorHomIso (Iso.refl (𝟙 A)) c ≪≫ S.tensorCompLeft A (β.bApp A A) m).hom ▷ m ⊗≫
            S.tensorHom (𝟙 A) (β.bApp A A) ◁ (Pseudomonoid.assocInv m α).hom ⊗≫
            (S.tensorHom (𝟙 A) (β.bApp A A) ≫ S.assocInvApp A A A) ◁
              (S.tensorHomIso c (Iso.refl (𝟙 A)) ≪≫ S.tensorCompRight (β.bApp A A) m A).hom ▷
                m ⊗≫
            (H.hexS A A A).inv ▷ leftProduct m ⊗≫
            𝟙 (S.assocInvApp A A A ≫ β.bApp (S.tensorObj A A) A ≫ S.assocInvApp A A A ≫
              leftProduct m)) ⊗≫
        (S.assocUnitIso A A A).inv ▷ (β.bApp (S.tensorObj A A) A ≫ S.assocInvApp A A A ≫
          leftProduct m) ⊗≫ 𝟙 _ := by
      simp only [lastBraid, innerBraid, Iso.trans_hom, whiskerRightIso_hom]; bicategory
    _ = 𝟙 _ ⊗≫ S.assocApp A A A ◁ (S.assocCounitIso A A A).inv ▷ rightProduct m ⊗≫
        ((S.assocApp A A A ≫ S.assocInvApp A A A) ◁ (α.inv ⊗≫ S.tensorHom m (𝟙 A) ◁ c.hom ⊗≫
            (β.bNat m (𝟙 A)).hom ▷ m ⊗≫
            β.bApp (S.tensorObj A A) A ◁ (Pseudomonoid.assocInv m α).hom ⊗≫
            𝟙 (β.bApp (S.tensorObj A A) A ≫ S.assocInvApp A A A ≫ leftProduct m)) ≫
          (S.assocUnitIso A A A).inv ▷ (β.bApp (S.tensorObj A A) A ≫ S.assocInvApp A A A ≫
            leftProduct m)) ⊗≫ 𝟙 _ := by
      rw [← h']
      simp only [Pseudomonoid.assocInv, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
        whiskerLeftIso_hom]
      bicategory
    _ = 𝟙 _ ⊗≫ rightZigzag (S.assocCounitIso A A A).inv (S.assocUnitIso A A A).inv ▷
          rightProduct m ⊗≫
        α.inv ⊗≫ S.tensorHom m (𝟙 A) ◁ c.hom ⊗≫ (β.bNat m (𝟙 A)).hom ▷ m ⊗≫
        β.bApp (S.tensorObj A A) A ◁ (Pseudomonoid.assocInv m α).hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [ht]; bicategory

/-- **The hexagon of the reverse braiding** follows from the second hexagon. -/
theorem hexagonLaw_reverseBraid (hR : σ.CompatR H)
    (h' : BalancedPseudomonoid.HexagonLaw' H m α c) :
    BalancedPseudomonoid.HexagonLaw H m α (reverseBraid σ m c) := by
  rw [hexagonLaw_iff]
  refine congrArg Iso.hom (Iso.ext_inv (α := hexagonOuter m α (reverseBraid σ m c)) ?_)
  calc
    _ = 𝟙 _ ⊗≫ (S.assocApp A A A ≫ β.bApp A (S.tensorObj A A)) ◁
          (α.inv ⊗≫ S.tensorHom m (𝟙 A) ◁ c.hom ⊗≫ (β.bNat m (𝟙 A)).hom ▷ m ⊗≫
            𝟙 (β.bApp (S.tensorObj A A) A ≫ rightProduct m)) ⊗≫
        S.assocApp A A A ◁ (σ.fullTwistIso A (S.tensorObj A A)).hom ▷ rightProduct m ⊗≫
        α.inv := by
      simp only [hexagonOuter, outerBraid, reverseBraid, Iso.trans_inv, Iso.trans_hom,
        Iso.symm_inv, Iso.symm_hom, whiskerLeftIso_inv, whiskerLeftIso_hom, whiskerRightIso_inv,
        whiskerRightIso_hom]
      calc
        _ = 𝟙 _ ⊗≫ (S.assocApp A A A ≫ β.bApp A (S.tensorObj A A)) ◁ α.inv ⊗≫
            S.assocApp A A A ◁ ((β.bNat (𝟙 A) m).inv ▷ m ≫
              (S.tensorHom (𝟙 A) m ≫ β.bApp A A) ◁ c.hom) ⊗≫
            S.assocApp A A A ◁ (S.tensorHom (𝟙 A) m ◁ (σ.fullTwistIso A A).hom) ▷ m ⊗≫
            α.inv := by bicategory
        _ = 𝟙 _ ⊗≫ (S.assocApp A A A ≫ β.bApp A (S.tensorObj A A)) ◁ α.inv ⊗≫
            (S.assocApp A A A ≫ β.bApp A (S.tensorObj A A) ≫ S.tensorHom m (𝟙 A)) ◁ c.hom ⊗≫
            S.assocApp A A A ◁ ((β.bNat (𝟙 A) m).inv ▷ β.bApp A A ⊗≫
              S.tensorHom (𝟙 A) m ◁ (σ.fullTwistIso A A).hom ⊗≫
              𝟙 (S.tensorHom (𝟙 A) m)) ▷ m ⊗≫ α.inv := by
          rw [← whisker_exchange]; bicategory
        _ = _ := by rw [fullTwist_natural]; bicategory
    _ = 𝟙 _ ⊗≫ (S.assocApp A A A ≫ β.bApp A (S.tensorObj A A)) ◁
          (α.inv ⊗≫ S.tensorHom m (𝟙 A) ◁ c.hom ⊗≫ (β.bNat m (𝟙 A)).hom ▷ m ⊗≫
            𝟙 (β.bApp (S.tensorObj A A) A ≫ rightProduct m)) ⊗≫
        S.assocApp A A A ◁ ((σ.fullTwistIso A (S.tensorObj A A)).hom ▷ rightProduct m ≫
          𝟙 (S.tensorObj A (S.tensorObj A A)) ◁ (Pseudomonoid.assocInv m α).hom) ⊗≫
        (S.assocUnitIso A A A).inv ▷ leftProduct m ⊗≫ 𝟙 (leftProduct m) := by
      calc
        _ = 𝟙 _ ⊗≫ (S.assocApp A A A ≫ β.bApp A (S.tensorObj A A)) ◁
              (α.inv ⊗≫ S.tensorHom m (𝟙 A) ◁ c.hom ⊗≫ (β.bNat m (𝟙 A)).hom ▷ m ⊗≫
                𝟙 (β.bApp (S.tensorObj A A) A ≫ rightProduct m)) ⊗≫
            S.assocApp A A A ◁ (σ.fullTwistIso A (S.tensorObj A A)).hom ▷ rightProduct m ⊗≫
            (𝟙 (S.assocApp A A A ≫ rightProduct m) ⊗≫
              S.assocApp A A A ◁ (Pseudomonoid.assocInv m α).hom ⊗≫
              (S.assocUnitIso A A A).inv ▷ leftProduct m ⊗≫ 𝟙 (leftProduct m)) := by
          rw [assocInv_unit]
        _ = _ := by bicategory
    _ = 𝟙 _ ⊗≫ (S.assocApp A A A ≫ β.bApp A (S.tensorObj A A)) ◁
          (α.inv ⊗≫ S.tensorHom m (𝟙 A) ◁ c.hom ⊗≫ (β.bNat m (𝟙 A)).hom ▷ m ⊗≫
            β.bApp (S.tensorObj A A) A ◁ (Pseudomonoid.assocInv m α).hom ⊗≫
            𝟙 (β.bApp (S.tensorObj A A) A ≫ S.assocInvApp A A A ≫ leftProduct m)) ⊗≫
        S.assocApp A A A ◁ (σ.fullTwistIso A (S.tensorObj A A)).hom ▷
          (S.assocInvApp A A A ≫ leftProduct m) ⊗≫
        (S.assocUnitIso A A A).inv ▷ leftProduct m ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (S.assocApp A A A ≫ β.bApp A (S.tensorObj A A) ≫ S.assocApp A A A) ◁
          ((lastBraid m c).hom ≫ S.tensorHom (𝟙 A) (β.bApp A A) ◁
            ((Pseudomonoid.assocInv m α).hom ≫
              S.assocInvApp A A A ◁ (innerBraid m c).hom)) ⊗≫
        ((S.assocApp A A A ≫ β.bApp A (S.tensorObj A A) ≫ S.assocApp A A A) ◁
            (H.hexS A A A).inv ⊗≫
          (S.assocApp A A A ≫ β.bApp A (S.tensorObj A A)) ◁ (S.assocUnitIso A A A).inv ▷
            (β.bApp (S.tensorObj A A) A ≫ S.assocInvApp A A A) ⊗≫
          S.assocApp A A A ◁ (σ.fullTwistIso A (S.tensorObj A A)).hom ▷
            S.assocInvApp A A A ⊗≫
          (S.assocUnitIso A A A).inv) ▷ leftProduct m ⊗≫ 𝟙 _ := by
      rw [middle_eq_of_hexagonLaw' h']; bicategory
    _ = 𝟙 _ ⊗≫ ((S.assocApp A A A ≫ β.bApp A (S.tensorObj A A) ≫ S.assocApp A A A) ◁
          ((lastBraid m c).hom ≫ S.tensorHom (𝟙 A) (β.bApp A A) ◁
            ((Pseudomonoid.assocInv m α).hom ≫
              S.assocInvApp A A A ◁ (innerBraid m c).hom)) ≫
        (H.hexR A A A).hom ▷ (S.tensorHom (𝟙 A) (β.bApp A A) ≫ S.assocInvApp A A A ≫
          S.tensorHom (β.bApp A A) (𝟙 A) ≫ leftProduct m)) ⊗≫
        (S.tensorHom (β.bApp A A) (𝟙 A) ≫ S.assocApp A A A) ◁
          S.leftTensorCounit A (σ.fullTwistIso A A).hom ▷
            (S.assocInvApp A A A ≫ S.tensorHom (β.bApp A A) (𝟙 A) ≫ leftProduct m) ⊗≫
        S.tensorHom (β.bApp A A) (𝟙 A) ◁ (S.assocUnitIso A A A).inv ▷
          (S.tensorHom (β.bApp A A) (𝟙 A) ≫ leftProduct m) ⊗≫
        S.rightTensorCounit (σ.fullTwistIso A A).hom A ▷ leftProduct m ⊗≫ 𝟙 _ := by
      rw [← roundTrip σ H hR]; bicategory
    _ = 𝟙 _ ⊗≫ (H.hexR A A A).hom ▷ rightProduct m ⊗≫
        (S.tensorHom (β.bApp A A) (𝟙 A) ≫ S.assocApp A A A ≫
          S.tensorHom (𝟙 A) (β.bApp A A)) ◁ (lastBraid m c).hom ⊗≫
        (S.tensorHom (β.bApp A A) (𝟙 A) ≫ S.assocApp A A A) ◁
          ((S.tensorHom (𝟙 A) (β.bApp A A) ≫ S.tensorHom (𝟙 A) (β.bApp A A)) ◁
            ((Pseudomonoid.assocInv m α).hom ≫
              S.assocInvApp A A A ◁ (innerBraid m c).hom) ≫
          S.leftTensorCounit A (σ.fullTwistIso A A).hom ▷
            (S.assocInvApp A A A ≫ S.tensorHom (β.bApp A A) (𝟙 A) ≫ leftProduct m)) ⊗≫
        S.tensorHom (β.bApp A A) (𝟙 A) ◁ (S.assocUnitIso A A A).inv ▷
          (S.tensorHom (β.bApp A A) (𝟙 A) ≫ leftProduct m) ⊗≫
        S.rightTensorCounit (σ.fullTwistIso A A).hom A ▷ leftProduct m ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (H.hexR A A A).hom ▷ rightProduct m ⊗≫
        (S.tensorHom (β.bApp A A) (𝟙 A) ≫ S.assocApp A A A) ◁
          ((lastBraid m (reverseBraid σ m c)).inv ≫ (Pseudomonoid.assocInv m α).hom) ⊗≫
        S.tensorHom (β.bApp A A) (𝟙 A) ◁
          ((S.assocApp A A A ≫ S.assocInvApp A A A) ◁ (innerBraid m c).hom ≫
            (S.assocUnitIso A A A).inv ▷
              (S.tensorHom (β.bApp A A) (𝟙 A) ≫ leftProduct m)) ⊗≫
        S.rightTensorCounit (σ.fullTwistIso A A).hom A ▷ leftProduct m ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, lastBraid_reverseBraid_inv]; bicategory
    _ = 𝟙 _ ⊗≫ (H.hexR A A A).hom ▷ rightProduct m ⊗≫
        (S.tensorHom (β.bApp A A) (𝟙 A) ≫ S.assocApp A A A) ◁
          (lastBraid m (reverseBraid σ m c)).inv ⊗≫
        S.tensorHom (β.bApp A A) (𝟙 A) ◁ (𝟙 (S.assocApp A A A ≫ rightProduct m) ⊗≫
          S.assocApp A A A ◁ (Pseudomonoid.assocInv m α).hom ⊗≫
          (S.assocUnitIso A A A).inv ▷ leftProduct m ⊗≫ 𝟙 (leftProduct m)) ⊗≫
        (innerBraid m (reverseBraid σ m c)).inv := by
      rw [whisker_exchange, innerBraid_reverseBraid_inv]; bicategory
    _ = _ := by
      rw [assocInv_unit]
      simp only [hexagonInner, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
        whiskerRightIso_inv]
      bicategory

section Lantern

variable {θ : 𝟙 A ≅ 𝟙 A} (hR : σ.CompatR H) (hc : BalancedPseudomonoid.HexagonLaw H m α c)
  (h' : BalancedPseudomonoid.HexagonLaw' H m α c)
  (hb : BalancedPseudomonoid.BalanceLaw σ m c θ)

include hR hc h' hb in
/-- The lantern from the two hexagon equations and the balance equation. -/
theorem lantern_of_hexagons :
    lastPair m α θ ≫ skipPair m α c θ ≫ firstPair m θ =
      loop₁ m θ.hom ≫ loop₂ m θ.hom ≫ loop₃ m θ.hom ≫ outLoop (leftProduct m) θ.hom :=
  lantern hc (hexagonLaw_reverseBraid hR h') hb

end Lantern

end BordismPresentation.Planar
