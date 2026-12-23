import Canon.CategoryTheory.Monoidal.Graphical.Pivotal
import Mathlib.CategoryTheory.Monoidal.Center


namespace CategoryTheory

open MonoidalCategory PivotalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

namespace Center

def dualBraidingMate (X : Center C) (U : C) : U ⊗ (ᘁX.1 : C) ⟶ (ᘁX.1 : C) ⊗ U :=
  (λ_ _).inv ≫ η_ (ᘁX.1 : C) X.1 ▷ _ ≫ (α_ _ _ _).hom ≫ (ᘁX.1 : C) ◁
    ((α_ _ _ _).inv ≫ (X.2.β U).hom ▷ _ ≫ (α_ _ _ _).hom ≫ U ◁ ε_ (ᘁX.1 : C) X.1 ≫ (ρ_ U).hom)

variable [PivotalCategory C]

def dualHalfBraiding (X : Center C) : HalfBraiding (ᘁX.1 : C) :=
  have key (U : C) : X.1 ◁ dualBraidingMate X U ⊗≫ ε_ (ᘁX.1 : C) X.1 ▷ U =
      𝟙 _ ⊗≫ (X.2.β U).hom ▷ (ᘁX.1 : C) ⊗≫ U ◁ ε_ (ᘁX.1 : C) X.1 ⊗≫ 𝟙 _ := by
    have h : X.1 ◁ dualBraidingMate X U ≫ (α_ _ _ _).inv ≫ ε_ (ᘁX.1 : C) X.1 ▷ U ≫
        (λ_ U).hom = (α_ _ _ _).inv ≫ (X.2.β U).hom ▷ _ ≫ (α_ _ _ _).hom ≫
          U ◁ ε_ (ᘁX.1 : C) X.1 ≫ (ρ_ U).hom :=
      (tensorLeftHomEquiv (U ⊗ (ᘁX.1 : C)) (ᘁX.1 : C) X.1 U).left_inv ((α_ _ _ _).inv ≫
        (X.2.β U).hom ▷ _ ≫ (α_ _ _ _).hom ≫ U ◁ ε_ (ᘁX.1 : C) X.1 ≫ (ρ_ U).hom)
    calc _ = (X.1 ◁ dualBraidingMate X U ≫ (α_ _ _ _).inv ≫ ε_ (ᘁX.1 : C) X.1 ▷ U ≫
          (λ_ U).hom) ≫ (λ_ U).inv := by monoidal
      _ = _ := by rw [h]; monoidal
  have inj {W U' : C} (g₁ g₂ : W ⟶ (ᘁX.1 : C) ⊗ U')
      (h : X.1 ◁ g₁ ⊗≫ ε_ (ᘁX.1 : C) X.1 ▷ U' = X.1 ◁ g₂ ⊗≫ ε_ (ᘁX.1 : C) X.1 ▷ U') :
      g₁ = g₂ := by
    apply (tensorLeftHomEquiv W (ᘁX.1 : C) X.1 U').symm.injective
    change X.1 ◁ g₁ ≫ (α_ _ _ _).inv ≫ ε_ (ᘁX.1 : C) X.1 ▷ U' ≫ (λ_ U').hom =
      X.1 ◁ g₂ ≫ (α_ _ _ _).inv ≫ ε_ (ᘁX.1 : C) X.1 ▷ U' ≫ (λ_ U').hom
    calc _ = (X.1 ◁ g₁ ⊗≫ ε_ (ᘁX.1 : C) X.1 ▷ U') ≫ (λ_ U').hom := by monoidal
      _ = (X.1 ◁ g₂ ⊗≫ ε_ (ᘁX.1 : C) X.1 ▷ U') ≫ (λ_ U').hom := by rw [h]
      _ = _ := by monoidal
  have nat {U U' : C} (f : U ⟶ U') :
      f ▷ (ᘁX.1 : C) ≫ dualBraidingMate X U' = dualBraidingMate X U ≫ (ᘁX.1 : C) ◁ f := by
    apply inj
    calc _ = 𝟙 _ ⊗≫ X.1 ◁ f ▷ (ᘁX.1 : C) ⊗≫
          (X.1 ◁ dualBraidingMate X U' ⊗≫ ε_ (ᘁX.1 : C) X.1 ▷ U') := by monoidal
      _ = 𝟙 _ ⊗≫ (X.1 ◁ f ≫ (X.2.β U').hom) ▷ (ᘁX.1 : C) ⊗≫
          U' ◁ ε_ (ᘁX.1 : C) X.1 ⊗≫ 𝟙 _ := by rw [key]; monoidal
      _ = 𝟙 _ ⊗≫ (X.2.β U).hom ▷ (ᘁX.1 : C) ⊗≫
          (f ▷ (X.1 ⊗ (ᘁX.1 : C)) ≫ U' ◁ ε_ (ᘁX.1 : C) X.1) ⊗≫ 𝟙 _ := by
        rw [X.2.naturality]; monoidal
      _ = 𝟙 _ ⊗≫ (X.1 ◁ dualBraidingMate X U ⊗≫ ε_ (ᘁX.1 : C) X.1 ▷ U) ⊗≫ f ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, key]; monoidal
      _ = 𝟙 _ ⊗≫ X.1 ◁ dualBraidingMate X U ⊗≫
          ((X.1 ⊗ (ᘁX.1 : C)) ◁ f ≫ ε_ (ᘁX.1 : C) X.1 ▷ U') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = _ := by monoidal
  have mon (U V : C) : dualBraidingMate X (U ⊗ V) = (α_ _ _ _).hom ≫
      U ◁ dualBraidingMate X V ≫ (α_ _ _ _).inv ≫ dualBraidingMate X U ▷ V ≫ (α_ _ _ _).hom := by
    apply inj
    symm
    calc _ = 𝟙 _ ⊗≫ X.1 ◁ U ◁ dualBraidingMate X V ⊗≫
          (X.1 ◁ dualBraidingMate X U ⊗≫ ε_ (ᘁX.1 : C) X.1 ▷ U) ▷ V ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ ((X.1 ⊗ U) ◁ dualBraidingMate X V ≫ (X.2.β U).hom ▷ ((ᘁX.1 : C) ⊗ V)) ⊗≫
          U ◁ ε_ (ᘁX.1 : C) X.1 ▷ V ⊗≫ 𝟙 _ := by rw [key]; monoidal
      _ = 𝟙 _ ⊗≫ (X.2.β U).hom ▷ (V ⊗ (ᘁX.1 : C)) ⊗≫
          U ◁ (X.1 ◁ dualBraidingMate X V ⊗≫ ε_ (ᘁX.1 : C) X.1 ▷ V) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (X.2.β (U ⊗ V)).hom ▷ (ᘁX.1 : C) ⊗≫ (U ⊗ V) ◁ ε_ (ᘁX.1 : C) X.1 ⊗≫ 𝟙 _ := by
        rw [key, X.2.monoidal]; monoidal
      _ = _ := by rw [key]; monoidal
  have hβ : (X.2.β (𝟙_ C)).hom = (ρ_ X.1).hom ≫ (λ_ X.1).inv := by
    have h : (X.2.β (𝟙_ C)).hom = (X.2.β (𝟙_ C)).hom ≫ (λ_ X.1).hom ≫ (ρ_ X.1).inv ≫
        (X.2.β (𝟙_ C)).hom := by
      calc _ = X.1 ◁ (λ_ (𝟙_ C)).inv ≫ X.1 ◁ (λ_ (𝟙_ C)).hom ≫ (X.2.β (𝟙_ C)).hom := by
            rw [whiskerLeft_inv_hom_assoc]
        _ = X.1 ◁ (λ_ (𝟙_ C)).inv ≫ (X.2.β (𝟙_ C ⊗ 𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom ▷ X.1 := by
            rw [X.2.naturality]
        _ = _ := by rw [X.2.monoidal]; monoidal
    have h' := (cancel_epi (X.2.β (𝟙_ C)).hom).1 ((Category.comp_id _).trans h)
    calc _ = ((ρ_ X.1).hom ≫ (λ_ X.1).inv) ≫ (λ_ X.1).hom ≫ (ρ_ X.1).inv ≫
          (X.2.β (𝟙_ C)).hom := by simp
      _ = _ := by rw [← h', Category.comp_id]
  have unit : dualBraidingMate X (𝟙_ C) = (λ_ _).hom ≫ (ρ_ _).inv := by
    apply inj
    rw [key, hβ]; monoidal
  have inv (U V : C) [ExactPairing U V] (δ : (ᘁX.1 : C) ⊗ U ⟶ U ⊗ (ᘁX.1 : C))
      (hδ : δ = (λ_ _).inv ≫ η_ U V ▷ _ ≫ (α_ _ _ _).hom ≫ U ◁ ((α_ _ _ _).inv ≫
        dualBraidingMate X V ▷ U ≫ (α_ _ _ _).hom ≫ (ᘁX.1 : C) ◁ ε_ U V ≫ (ρ_ _).hom)) :
      δ ≫ dualBraidingMate X U = 𝟙 _ ∧ dualBraidingMate X U ≫ δ = 𝟙 _ := by
    subst hδ
    constructor
    · calc _ = 𝟙 _ ⊗≫ η_ U V ▷ ((ᘁX.1 : C) ⊗ U) ⊗≫ U ◁ dualBraidingMate X V ▷ U ⊗≫
            ((U ⊗ (ᘁX.1 : C)) ◁ ε_ U V ≫ dualBraidingMate X U ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
        _ = 𝟙 _ ⊗≫ η_ U V ▷ ((ᘁX.1 : C) ⊗ U) ⊗≫ (U ◁ dualBraidingMate X V ⊗≫
            dualBraidingMate X U ▷ V) ▷ U ⊗≫ (ᘁX.1 : C) ◁ U ◁ ε_ U V ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
        _ = 𝟙 _ ⊗≫ (η_ U V ▷ (ᘁX.1 : C) ≫ dualBraidingMate X (U ⊗ V)) ▷ U ⊗≫
            (ᘁX.1 : C) ◁ U ◁ ε_ U V ⊗≫ 𝟙 _ := by rw [mon]; monoidal
        _ = 𝟙 _ ⊗≫ (ᘁX.1 : C) ◁ (η_ U V ▷ U ⊗≫ U ◁ ε_ U V) ⊗≫ 𝟙 _ := by
          rw [nat, unit]; monoidal
        _ = 𝟙 _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
    · calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ dualBraidingMate X U ≫ η_ U V ▷ ((ᘁX.1 : C) ⊗ U)) ⊗≫
            U ◁ dualBraidingMate X V ▷ U ⊗≫ U ◁ (ᘁX.1 : C) ◁ ε_ U V ⊗≫ 𝟙 _ := by monoidal
        _ = 𝟙 _ ⊗≫ η_ U V ▷ (U ⊗ (ᘁX.1 : C)) ⊗≫ U ◁ (V ◁ dualBraidingMate X U ⊗≫
            dualBraidingMate X V ▷ U) ⊗≫ U ◁ (ᘁX.1 : C) ◁ ε_ U V ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
        _ = 𝟙 _ ⊗≫ η_ U V ▷ (U ⊗ (ᘁX.1 : C)) ⊗≫
            U ◁ (dualBraidingMate X (V ⊗ U) ≫ (ᘁX.1 : C) ◁ ε_ U V) ⊗≫ 𝟙 _ := by
          rw [mon]; monoidal
        _ = 𝟙 _ ⊗≫ (η_ U V ▷ U ⊗≫ U ◁ ε_ U V) ▷ (ᘁX.1 : C) ⊗≫ 𝟙 _ := by
          rw [← nat, unit]; monoidal
        _ = 𝟙 _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  let e : ∀ U : C, (ᘁX.1 : C) ⊗ U ≅ U ⊗ (ᘁX.1 : C) := fun U =>
    letI : ExactPairing U (ᘁU : C) := exactPairingCongrLeft (pivot U)
    { hom := (λ_ _).inv ≫ η_ U (ᘁU : C) ▷ _ ≫ (α_ _ _ _).hom ≫ U ◁ ((α_ _ _ _).inv ≫
        dualBraidingMate X (ᘁU : C) ▷ U ≫ (α_ _ _ _).hom ≫ (ᘁX.1 : C) ◁ ε_ U (ᘁU : C) ≫
          (ρ_ _).hom)
      inv := dualBraidingMate X U
      hom_inv_id := (inv U (ᘁU : C) _ rfl).1
      inv_hom_id := (inv U (ᘁU : C) _ rfl).2 }
  have mon' (U V : C) : (e (U ⊗ V)).inv = (α_ _ _ _).hom ≫ U ◁ (e V).inv ≫ (α_ _ _ _).inv ≫
      (e U).inv ▷ V ≫ (α_ _ _ _).hom := mon U V
  { β := e
    monoidal := fun U U' => by
      apply ((e (U ⊗ U')).symm.cancel_iso_hom_left _ _).1
      rw [Iso.symm_hom, Iso.inv_hom_id, mon']
      simp
    naturality := fun {U U'} f => by
      rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
      exact (nat f).symm }


@[simp]
theorem dualHalfBraiding_β_inv (X : Center C) (U : C) :
    ((dualHalfBraiding X).β U).inv = dualBraidingMate X U := rfl


set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
instance leftRigidCategory : LeftRigidCategory (Center C) where
  leftDual X :=
    { leftDual := show Center C from ⟨(ᘁX.1 : C), dualHalfBraiding X⟩
      exact :=
        { coevaluation' := by
            refine ⟨η_ (ᘁX.1 : C) X.1, fun U => ?_⟩
            change η_ (ᘁX.1 : C) X.1 ▷ U ≫ (α_ _ _ _).hom ≫ (ᘁX.1 : C) ◁ (X.2.β U).hom ≫
              (α_ _ _ _).inv ≫ ((dualHalfBraiding X).β U).hom ▷ X.1 ≫ (α_ _ _ _).hom =
                ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ η_ (ᘁX.1 : C) X.1
            rw [← Iso.cancel_iso_hom_right _ _ ((α_ U (ᘁX.1 : C) X.1).symm ≪≫
              whiskerRightIso ((dualHalfBraiding X).β U).symm X.1)]
            simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc,
              Iso.hom_inv_id_assoc, hom_inv_whiskerRight, Category.comp_id]
            rw [dualHalfBraiding_β_inv]
            symm
            calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (U ◁ η_ (ᘁX.1 : C) X.1) ≫ η_ (ᘁX.1 : C) X.1 ▷
                  (U ⊗ ((ᘁX.1 : C) ⊗ X.1))) ⊗≫ (ᘁX.1 : C) ◁ ((X.2.β U).hom ▷ ((ᘁX.1 : C) ⊗ X.1)) ⊗≫
                  (ᘁX.1 : C) ◁ U ◁ ε_ (ᘁX.1 : C) X.1 ▷ X.1 ⊗≫ 𝟙 _ := by
                  dsimp only [dualBraidingMate]; monoidal
              _ = 𝟙 _ ⊗≫ η_ (ᘁX.1 : C) X.1 ▷ U ⊗≫ (((ᘁX.1 : C) ⊗ (X.1 ⊗ U)) ◁ η_ (ᘁX.1 : C) X.1 ≫
                  ((ᘁX.1 : C) ◁ (X.2.β U).hom) ▷ ((ᘁX.1 : C) ⊗ X.1)) ⊗≫
                  (ᘁX.1 : C) ◁ U ◁ ε_ (ᘁX.1 : C) X.1 ▷ X.1 ⊗≫ 𝟙 _ := by
                rw [whisker_exchange]; monoidal
              _ = 𝟙 _ ⊗≫ η_ (ᘁX.1 : C) X.1 ▷ U ⊗≫ (ᘁX.1 : C) ◁ (X.2.β U).hom ⊗≫ (ᘁX.1 : C) ◁ U ◁
                  (X.1 ◁ η_ (ᘁX.1 : C) X.1 ⊗≫ ε_ (ᘁX.1 : C) X.1 ▷ X.1) ⊗≫ 𝟙 _ := by
                rw [whisker_exchange]; monoidal
              _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
          evaluation' := by
            refine ⟨ε_ (ᘁX.1 : C) X.1, fun U => ?_⟩
            change ε_ (ᘁX.1 : C) X.1 ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv = ((α_ _ _ _).hom ≫
              X.1 ◁ ((dualHalfBraiding X).β U).hom ≫ (α_ _ _ _).inv ≫ (X.2.β U).hom ▷ (ᘁX.1 : C) ≫
                (α_ _ _ _).hom) ≫ U ◁ ε_ (ᘁX.1 : C) X.1
            rw [← Iso.cancel_iso_hom_left (whiskerLeftIso X.1 ((dualHalfBraiding X).β U).symm ≪≫
              (α_ X.1 (ᘁX.1 : C) U).symm)]
            simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc,
              Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
            rw [dualHalfBraiding_β_inv]
            have h : X.1 ◁ dualBraidingMate X U ≫ (α_ _ _ _).inv ≫ ε_ (ᘁX.1 : C) X.1 ▷ U ≫
                (λ_ U).hom = (α_ _ _ _).inv ≫ (X.2.β U).hom ▷ _ ≫ (α_ _ _ _).hom ≫
                  U ◁ ε_ (ᘁX.1 : C) X.1 ≫ (ρ_ U).hom :=
              (tensorLeftHomEquiv (U ⊗ (ᘁX.1 : C)) (ᘁX.1 : C) X.1 U).left_inv ((α_ _ _ _).inv ≫
                (X.2.β U).hom ▷ _ ≫ (α_ _ _ _).hom ≫ U ◁ ε_ (ᘁX.1 : C) X.1 ≫ (ρ_ U).hom)
            rw [reassoc_of% h]
            simp
          coevaluation_evaluation' := by
            ext; simp; exact ExactPairing.coevaluation_evaluation (ᘁX.1 : C) X.1
          evaluation_coevaluation' := by
            ext; simp; exact ExactPairing.evaluation_coevaluation (ᘁX.1 : C) X.1 } }

end Center

end CategoryTheory
