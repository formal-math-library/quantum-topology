/-
A cap in front of a letter, read behind it.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.MoveComposites
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.PairLetter
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.RightUnitSlot
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapMaps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapCells

/-!
# A letter passes a cap

A cap behind a letter is the cap in front of the letter followed by the exchange of the new colour
with it, the new slot being dropped in both.

## Main results

* `Push.capPast_eq`: the cell of a cap behind a letter, read in front of it.
* `Push.agrees_capPast`: the two moves agree along the slide of the letter past the cap.
-/

universe o w v u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Push

section Abstract

open Canon (BicatSquare)

variable {B : Type u} [Bicategory.{w, v} B] (Φ : B ⥤ᵖ B)

/-- A new colour inserted before or after a letter has passed, in any bicategory. -/
theorem capLetter_exchange {Y X : B} {O : Y ⟶ X} {O₁ : Y ⟶ Φ.obj X} {p : Φ.obj X ⟶ X}
    {C : X ⟶ Φ.obj X} {P : Φ.obj (Φ.obj X) ⟶ Φ.obj X}
    {σY : Φ.obj (Φ.obj Y) ⟶ Φ.obj (Φ.obj Y)} {σX : Φ.obj (Φ.obj X) ⟶ Φ.obj (Φ.obj X)}
    {σ₁ : Φ.obj (Φ.obj (Φ.obj X)) ⟶ Φ.obj (Φ.obj (Φ.obj X))}
    (νO : Φ.map (Φ.map O) ≫ σX ≅ σY ≫ Φ.map (Φ.map O))
    (νO₁ : Φ.map (Φ.map O₁) ≫ σ₁ ≅ σY ≫ Φ.map (Φ.map O₁))
    (νC : Φ.map (Φ.map C) ≫ σ₁ ≅ σX ≫ Φ.map (Φ.map C))
    (X₀ : O ≫ C ≅ O₁) (cc : Φ.map C ≫ σX ≫ Φ.map p ≅ p ≫ C)
    (pc : Φ.map P ≫ σX ≫ Φ.map p ≅ (σ₁ ≫ Φ.map (σX ≫ Φ.map p)) ≫ P)
    (ru : Φ.map C ≫ P ≅ 𝟙 (Φ.obj X))
    (hν : BicatSquare.IsNatural
      (BicatSquare.changeSides ((Φ.mapComp _ _).symm ≪≫ Φ.map₂Iso (Φ.mapComp O C).symm)
        ((Φ.mapComp _ _).symm ≪≫ Φ.map₂Iso (Φ.mapComp O C).symm) (BicatSquare.comp νO νC))
      νO₁ (Φ.map₂ (Φ.map₂ X₀.hom)) (Φ.map₂ (Φ.map₂ X₀.hom)))
    (hru : BicatSquare.IsNatural
      (BicatSquare.changeSides (Φ.mapComp _ _).symm (Iso.refl _)
        (BicatSquare.comp
          (BicatSquare.paste νC (BicatSquare.mapPseudofunctor Φ cc) :
            BicatSquare (σX ≫ Φ.map p) (σ₁ ≫ Φ.map (σX ≫ Φ.map p)) (Φ.map (Φ.map C)) (Φ.map C))
          pc))
      (BicatSquare.changeSides (Φ.mapId _).symm (Iso.refl _)
        (BicatSquare.idSides (σX ≫ Φ.map p)))
      (Φ.map₂ ru.hom) ru.hom) :
    let κ : Φ.map O ≅ Φ.map O₁ ≫ P :=
      (ρ_ _).symm ≪≫ whiskerLeftIso _ ru.symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso ((Φ.mapComp O C).symm ≪≫ Φ.map₂Iso X₀) _
    let step : (Φ.map O ≫ p) ≫ C ≅ Φ.map O₁ ≫ σX ≫ Φ.map p :=
      α_ _ _ _ ≪≫ whiskerLeftIso _ cc.symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso ((Φ.mapComp O C).symm ≪≫ Φ.map₂Iso X₀) _
    let κ' : Φ.map (Φ.map O ≫ p) ≅ Φ.map (Φ.map O₁ ≫ σX ≫ Φ.map p) ≫ P :=
      (ρ_ _).symm ≪≫ whiskerLeftIso _ ru.symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso ((Φ.mapComp (Φ.map O ≫ p) C).symm ≪≫ Φ.map₂Iso step) _
    let ex : σY ≫ Φ.map (Φ.map O₁ ≫ σX ≫ Φ.map p) ≫ P ≅ Φ.map (Φ.map O₁ ≫ P) ≫ σX ≫ Φ.map p :=
      (α_ _ _ _).symm ≪≫
        whiskerRightIso (whiskerLeftIso _ (Φ.mapComp _ _) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso νO₁.symm _ ≪≫ α_ _ _ _) _ ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso _ pc.symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (Φ.mapComp _ _).symm _
    (whiskerLeftIso σY κ' ≪≫ ex).hom =
      (whiskerLeftIso σY (Φ.mapComp (Φ.map O) p) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso νO.symm _ ≪≫ α_ _ _ _ ≪≫
          whiskerRightIso (Φ.map₂Iso κ) _).hom := by
  intro κ step κ' ex
  dsimp only [κ, step, κ', ex]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_associator, Canon.BicatSquare.map₂_associator_inv, Category.assoc]
  let H : Φ.map p ≫ Φ.map C ⟶ Φ.map (Φ.map C) ≫ Φ.map (σX ≫ Φ.map p) :=
    (Φ.mapComp _ _).inv ≫ Φ.map₂ cc.inv ≫ (Φ.mapComp _ _).hom
  let X₂ : Φ.map (Φ.map O) ≫ Φ.map (Φ.map C) ⟶ Φ.map (Φ.map O₁) :=
    (Φ.mapComp _ _).inv ≫ Φ.map₂ (Φ.mapComp O C).inv ≫ Φ.map₂ (Φ.map₂ X₀.hom)
  have hν' : 𝟙 (σY ≫ Φ.map (Φ.map O) ≫ Φ.map (Φ.map C)) ⊗≫ σY ◁ X₂ ⊗≫ νO₁.inv =
      𝟙 (σY ≫ Φ.map (Φ.map O) ≫ Φ.map (Φ.map C)) ⊗≫ νO.inv ▷ Φ.map (Φ.map C) ⊗≫
        Φ.map (Φ.map O) ◁ νC.inv ⊗≫ X₂ ▷ σ₁ := by
    simp only [BicatSquare.IsNatural, BicatSquare.changeSides, BicatSquare.comp, Iso.trans_hom,
      Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv] at hν
    let M₂ := (Φ.mapComp (Φ.map O) (Φ.map C)).inv ≫ Φ.map₂ (Φ.mapComp O C).inv
    have h := congrArg (fun t => 𝟙 (σY ≫ Φ.map (Φ.map O) ≫ Φ.map (Φ.map C)) ⊗≫
      νO.inv ▷ Φ.map (Φ.map C) ⊗≫ Φ.map (Φ.map O) ◁ νC.inv ⊗≫ M₂ ▷ σ₁ ⊗≫ t ⊗≫ νO₁.inv) hν
    refine (Eq.trans ?_ (h.trans ?_)).symm
    · symm
      calc
        _ = 𝟙 _ ⊗≫ νO.inv ▷ Φ.map (Φ.map C) ⊗≫ Φ.map (Φ.map O) ◁ νC.inv ⊗≫
            X₂ ▷ σ₁ ⊗≫ (νO₁.hom ≫ νO₁.inv) := by simp only [X₂, M₂]; bicategory
        _ = _ := by rw [Iso.hom_inv_id]; clear_value X₂; bicategory
    · calc
        _ = 𝟙 _ ⊗≫ νO.inv ▷ Φ.map (Φ.map C) ⊗≫ Φ.map (Φ.map O) ◁ νC.inv ⊗≫
            ((Φ.mapComp (Φ.map O) (Φ.map C)).inv ≫ Φ.map₂ (Φ.mapComp O C).inv ≫
              Φ.map₂ (Φ.mapComp O C).hom ≫ (Φ.mapComp (Φ.map O) (Φ.map C)).hom) ▷ σ₁ ⊗≫
            Φ.map (Φ.map O) ◁ νC.hom ⊗≫ νO.hom ▷ Φ.map (Φ.map C) ⊗≫
            σY ◁ X₂ ⊗≫ νO₁.inv := by simp only [X₂, M₂]; bicategory
        _ = 𝟙 _ ⊗≫ νO.inv ▷ Φ.map (Φ.map C) ⊗≫ Φ.map (Φ.map O) ◁ (νC.inv ≫ νC.hom) ⊗≫
            νO.hom ▷ Φ.map (Φ.map C) ⊗≫ σY ◁ X₂ ⊗≫ νO₁.inv := by
          rw [PrelaxFunctor.map₂_inv_hom_assoc, Iso.inv_hom_id]; clear_value X₂; bicategory
        _ = 𝟙 _ ⊗≫ (νO.inv ≫ νO.hom) ▷ Φ.map (Φ.map C) ⊗≫ σY ◁ X₂ ⊗≫ νO₁.inv := by
          rw [Iso.inv_hom_id]; clear_value X₂; bicategory
        _ = _ := by rw [Iso.inv_hom_id]; clear_value X₂; bicategory
  have hru' : 𝟙 (σX ≫ Φ.map p) ⊗≫ (σX ≫ Φ.map p) ◁ ru.inv ⊗≫ σX ◁ H ▷ P ⊗≫
      νC.inv ▷ (Φ.map (σX ≫ Φ.map p) ≫ P) ⊗≫ Φ.map (Φ.map C) ◁ pc.inv ⊗≫
      (Φ.mapComp (Φ.map C) P).inv ▷ (σX ≫ Φ.map p) =
        𝟙 (σX ≫ Φ.map p) ⊗≫ ((Φ.mapId _).inv ≫ Φ.map₂ ru.inv) ▷ (σX ≫ Φ.map p) := by
    simp only [BicatSquare.IsNatural, BicatSquare.changeSides, BicatSquare.comp, BicatSquare.paste,
      BicatSquare.mapPseudofunctor, BicatSquare.idSides, Iso.trans_hom, Iso.symm_hom,
      Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      PrelaxFunctor.map₂Iso_hom] at hru
    have h := congrArg (fun t => 𝟙 (σX ≫ Φ.map p) ⊗≫
      ((Φ.mapId _).inv ≫ Φ.map₂ ru.inv) ▷ (σX ≫ Φ.map p) ⊗≫ t ⊗≫
      (σX ≫ Φ.map p) ◁ ru.inv ⊗≫ σX ◁ H ▷ P ⊗≫
      νC.inv ▷ (Φ.map (σX ≫ Φ.map p) ≫ P) ⊗≫ Φ.map (Φ.map C) ◁ pc.inv ⊗≫
      (Φ.mapComp (Φ.map C) P).inv ▷ (σX ≫ Φ.map p)) hru
    refine Eq.trans ?_ (h.trans ?_)
    · symm
      calc
        _ = 𝟙 _ ⊗≫ ((Φ.mapId _).inv ≫ (Φ.map₂ ru.inv ≫ Φ.map₂ ru.hom) ≫ (Φ.mapId _).hom) ▷
              (σX ≫ Φ.map p) ⊗≫ (σX ≫ Φ.map p) ◁ ru.inv ⊗≫ σX ◁ H ▷ P ⊗≫
            νC.inv ▷ (Φ.map (σX ≫ Φ.map p) ≫ P) ⊗≫ Φ.map (Φ.map C) ◁ pc.inv ⊗≫
            (Φ.mapComp (Φ.map C) P).inv ▷ (σX ≫ Φ.map p) := by clear_value H; bicategory
        _ = _ := by
          rw [PrelaxFunctor.map₂_inv_hom, Category.id_comp, Iso.inv_hom_id]
          clear_value H
          bicategory
    · calc
        _ = 𝟙 _ ⊗≫ ((Φ.mapId _).inv ≫ Φ.map₂ ru.inv) ▷ (σX ≫ Φ.map p) ⊗≫
            (Φ.mapComp (Φ.map C) P).hom ▷ (σX ≫ Φ.map p) ⊗≫
            Φ.map (Φ.map C) ◁ pc.hom ⊗≫ νC.hom ▷ (Φ.map (σX ≫ Φ.map p) ≫ P) ⊗≫
            σX ◁ ((Φ.mapComp _ _).inv ≫ Φ.map₂ cc.hom ≫ (Φ.mapComp p C).hom) ▷ P ⊗≫
            (σX ≫ Φ.map p) ◁ (ru.hom ≫ ru.inv) ⊗≫
            σX ◁ ((Φ.mapComp _ _).inv ≫ Φ.map₂ cc.inv ≫ (Φ.mapComp _ _).hom) ▷ P ⊗≫
            νC.inv ▷ (Φ.map (σX ≫ Φ.map p) ≫ P) ⊗≫ Φ.map (Φ.map C) ◁ pc.inv ⊗≫
            (Φ.mapComp (Φ.map C) P).inv ▷ (σX ≫ Φ.map p) := by simp only [H]; bicategory
        _ = 𝟙 _ ⊗≫ ((Φ.mapId _).inv ≫ Φ.map₂ ru.inv) ▷ (σX ≫ Φ.map p) ⊗≫
            (Φ.mapComp (Φ.map C) P).hom ▷ (σX ≫ Φ.map p) ⊗≫
            Φ.map (Φ.map C) ◁ pc.hom ⊗≫ νC.hom ▷ (Φ.map (σX ≫ Φ.map p) ≫ P) ⊗≫
            σX ◁ ((Φ.mapComp _ _).inv ≫ Φ.map₂ cc.hom ≫ ((Φ.mapComp p C).hom ≫
              (Φ.mapComp _ _).inv) ≫ Φ.map₂ cc.inv ≫ (Φ.mapComp _ _).hom) ▷ P ⊗≫
            νC.inv ▷ (Φ.map (σX ≫ Φ.map p) ≫ P) ⊗≫ Φ.map (Φ.map C) ◁ pc.inv ⊗≫
            (Φ.mapComp (Φ.map C) P).inv ▷ (σX ≫ Φ.map p) := by
          rw [Iso.hom_inv_id]; bicategory
        _ = 𝟙 _ ⊗≫ ((Φ.mapId _).inv ≫ Φ.map₂ ru.inv) ▷ (σX ≫ Φ.map p) ⊗≫
            (Φ.mapComp (Φ.map C) P).hom ▷ (σX ≫ Φ.map p) ⊗≫
            Φ.map (Φ.map C) ◁ pc.hom ⊗≫
            (νC.hom ≫ νC.inv) ▷ (Φ.map (σX ≫ Φ.map p) ≫ P) ⊗≫ Φ.map (Φ.map C) ◁ pc.inv ⊗≫
            (Φ.mapComp (Φ.map C) P).inv ▷ (σX ≫ Φ.map p) := by
          rw [Iso.hom_inv_id, Category.id_comp, PrelaxFunctor.map₂_hom_inv_assoc,
            Iso.inv_hom_id]
          bicategory
        _ = 𝟙 _ ⊗≫ ((Φ.mapId _).inv ≫ Φ.map₂ ru.inv) ▷ (σX ≫ Φ.map p) ⊗≫
            (Φ.mapComp (Φ.map C) P).hom ▷ (σX ≫ Φ.map p) ⊗≫
            Φ.map (Φ.map C) ◁ (pc.hom ≫ pc.inv) ⊗≫
            (Φ.mapComp (Φ.map C) P).inv ▷ (σX ≫ Φ.map p) := by
          rw [Iso.hom_inv_id]; bicategory
        _ = 𝟙 _ ⊗≫ ((Φ.mapId _).inv ≫ Φ.map₂ ru.inv) ▷ (σX ≫ Φ.map p) ⊗≫
            ((Φ.mapComp (Φ.map C) P).hom ≫ (Φ.mapComp (Φ.map C) P).inv) ▷ (σX ≫ Φ.map p) := by
          rw [Iso.hom_inv_id]; bicategory
        _ = _ := by rw [Iso.hom_inv_id]; bicategory
  have hρ : Φ.map₂ (ρ_ (Φ.map O)).inv ≫ (Φ.mapComp (Φ.map O) (𝟙 (Φ.obj X))).hom =
      (ρ_ (Φ.map (Φ.map O))).inv ≫ Φ.map (Φ.map O) ◁ (Φ.mapId (Φ.obj X)).inv := by
    rw [← cancel_mono (Φ.map (Φ.map O) ◁ (Φ.mapId (Φ.obj X)).hom),
      ← cancel_mono (ρ_ (Φ.map (Φ.map O))).hom]
    simp only [Category.assoc]
    rw [← Pseudofunctor.map₂_right_unitor Φ (Φ.map O), PrelaxFunctor.map₂_inv_hom]
    simp
  symm
  calc
    _ = 𝟙 _ ⊗≫ σY ◁ (Φ.mapComp (Φ.map O) p).hom ⊗≫ νO.inv ▷ Φ.map p ⊗≫
        ((Φ.map₂ (ρ_ (Φ.map O)).inv ≫ (Φ.mapComp (Φ.map O) (𝟙 (Φ.obj X))).hom) ≫
          Φ.map (Φ.map O) ◁ Φ.map₂ ru.inv) ▷ (σX ≫ Φ.map p) ⊗≫
        ((Φ.mapComp (Φ.map O) (Φ.map C ≫ P)).inv ≫ (Φ.mapComp (Φ.map O) (Φ.map C ≫ P)).hom) ▷
          (σX ≫ Φ.map p) ⊗≫
        Φ.map (Φ.map O) ◁ (Φ.mapComp (Φ.map C) P).hom ▷ (σX ≫ Φ.map p) ⊗≫
        (Φ.mapComp (Φ.map O) (Φ.map C)).inv ▷ (Φ.map P ≫ σX ≫ Φ.map p) ⊗≫
        ((Φ.mapComp (Φ.map O ≫ Φ.map C) P).inv ≫ (Φ.mapComp (Φ.map O ≫ Φ.map C) P).hom) ▷
          (σX ≫ Φ.map p) ⊗≫
        (Φ.map₂ (Φ.mapComp O C).inv ≫ Φ.map₂ (Φ.map₂ X₀.hom)) ▷ (Φ.map P ≫ σX ≫ Φ.map p) ⊗≫
        (Φ.mapComp (Φ.map O₁) P).inv ▷ (σX ≫ Φ.map p) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ σY ◁ (Φ.mapComp (Φ.map O) p).hom ⊗≫ νO.inv ▷ Φ.map p ⊗≫
        Φ.map (Φ.map O) ◁ (𝟙 (σX ≫ Φ.map p) ⊗≫
          ((Φ.mapId _).inv ≫ Φ.map₂ ru.inv) ▷ (σX ≫ Φ.map p)) ⊗≫
        Φ.map (Φ.map O) ◁ (Φ.mapComp (Φ.map C) P).hom ▷ (σX ≫ Φ.map p) ⊗≫
        X₂ ▷ (Φ.map P ≫ σX ≫ Φ.map p) ⊗≫
        (Φ.mapComp (Φ.map O₁) P).inv ▷ (σX ≫ Φ.map p) ⊗≫ 𝟙 _ := by
      rw [hρ, Iso.inv_hom_id, Iso.inv_hom_id]
      simp only [X₂]
      bicategory
    _ = 𝟙 _ ⊗≫ σY ◁ (Φ.mapComp (Φ.map O) p).hom ⊗≫
        (νO.inv ▷ Φ.map p ▷ 𝟙 (Φ.obj X) ≫
          ((Φ.map (Φ.map O) ≫ σX) ≫ Φ.map p) ◁ ru.inv) ⊗≫
        (Φ.map (Φ.map O) ≫ σX) ◁ H ▷ P ⊗≫
        Φ.map (Φ.map O) ◁ νC.inv ▷ (Φ.map (σX ≫ Φ.map p) ≫ P) ⊗≫
        (Φ.map (Φ.map O) ≫ Φ.map (Φ.map C)) ◁ pc.inv ⊗≫
        Φ.map (Φ.map O) ◁ ((Φ.mapComp (Φ.map C) P).inv ≫ (Φ.mapComp (Φ.map C) P).hom) ▷
          (σX ≫ Φ.map p) ⊗≫
        X₂ ▷ (Φ.map P ≫ σX ≫ Φ.map p) ⊗≫
        (Φ.mapComp (Φ.map O₁) P).inv ▷ (σX ≫ Φ.map p) ⊗≫ 𝟙 _ := by
      rw [← hru']
      clear_value H X₂
      bicategory
    _ = 𝟙 _ ⊗≫ σY ◁ (Φ.mapComp (Φ.map O) p).hom ⊗≫
        (σY ≫ Φ.map (Φ.map O) ≫ Φ.map p) ◁ ru.inv ⊗≫
        (νO.inv ▷ (Φ.map p ≫ Φ.map C) ≫ (Φ.map (Φ.map O) ≫ σX) ◁ H) ▷ P ⊗≫
        Φ.map (Φ.map O) ◁ νC.inv ▷ (Φ.map (σX ≫ Φ.map p) ≫ P) ⊗≫
        ((Φ.map (Φ.map O) ≫ Φ.map (Φ.map C)) ◁ pc.inv ≫ X₂ ▷ (Φ.map P ≫ σX ≫ Φ.map p)) ⊗≫
        (Φ.mapComp (Φ.map O₁) P).inv ▷ (σX ≫ Φ.map p) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, Iso.inv_hom_id]
      clear_value H X₂
      bicategory
    _ = 𝟙 _ ⊗≫ σY ◁ (Φ.mapComp (Φ.map O) p).hom ⊗≫
        (σY ≫ Φ.map (Φ.map O) ≫ Φ.map p) ◁ ru.inv ⊗≫
        (σY ≫ Φ.map (Φ.map O)) ◁ H ▷ P ⊗≫
        (𝟙 (σY ≫ Φ.map (Φ.map O) ≫ Φ.map (Φ.map C)) ⊗≫ νO.inv ▷ Φ.map (Φ.map C) ⊗≫
          Φ.map (Φ.map O) ◁ νC.inv ⊗≫ X₂ ▷ σ₁) ▷ (Φ.map (σX ≫ Φ.map p) ≫ P) ⊗≫
        Φ.map (Φ.map O₁) ◁ pc.inv ⊗≫
        (Φ.mapComp (Φ.map O₁) P).inv ▷ (σX ≫ Φ.map p) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, whisker_exchange X₂]
      clear_value H X₂
      bicategory
    _ = 𝟙 _ ⊗≫ σY ◁ ((Φ.mapComp (Φ.map O) p).hom ▷ 𝟙 (Φ.obj X) ≫
          (Φ.map (Φ.map O) ≫ Φ.map p) ◁ ru.inv) ⊗≫
        σY ◁ Φ.map (Φ.map O) ◁ H ▷ P ⊗≫
        σY ◁ X₂ ▷ (Φ.map (σX ≫ Φ.map p) ≫ P) ⊗≫ νO₁.inv ▷ (Φ.map (σX ≫ Φ.map p) ≫ P) ⊗≫
        Φ.map (Φ.map O₁) ◁ pc.inv ⊗≫
        (Φ.mapComp (Φ.map O₁) P).inv ▷ (σX ≫ Φ.map p) ⊗≫ 𝟙 _ := by
      rw [← hν']
      clear_value H X₂
      bicategory
    _ = 𝟙 _ ⊗≫ σY ◁ Φ.map (Φ.map O ≫ p) ◁ ru.inv ⊗≫
        σY ◁ ((Φ.mapComp (Φ.map O ≫ p) C).inv ≫ (Φ.mapComp (Φ.map O ≫ p) C).hom) ▷ P ⊗≫
        σY ◁ (Φ.mapComp (Φ.map O) p).hom ▷ (Φ.map C ≫ P) ⊗≫
        σY ◁ Φ.map (Φ.map O) ◁ (Φ.mapComp p C).inv ▷ P ⊗≫
        σY ◁ ((Φ.mapComp (Φ.map O) (p ≫ C)).inv ≫ (Φ.mapComp (Φ.map O) (p ≫ C)).hom) ▷ P ⊗≫
        σY ◁ Φ.map (Φ.map O) ◁ Φ.map₂ cc.inv ▷ P ⊗≫
        σY ◁ ((Φ.mapComp (Φ.map O) (Φ.map C ≫ σX ≫ Φ.map p)).inv ≫
          (Φ.mapComp (Φ.map O) (Φ.map C ≫ σX ≫ Φ.map p)).hom) ▷ P ⊗≫
        σY ◁ Φ.map (Φ.map O) ◁ (Φ.mapComp (Φ.map C) (σX ≫ Φ.map p)).hom ▷ P ⊗≫
        σY ◁ (Φ.mapComp (Φ.map O) (Φ.map C)).inv ▷ (Φ.map (σX ≫ Φ.map p) ≫ P) ⊗≫
        σY ◁ ((Φ.mapComp (Φ.map O ≫ Φ.map C) (σX ≫ Φ.map p)).inv ≫
          (Φ.mapComp (Φ.map O ≫ Φ.map C) (σX ≫ Φ.map p)).hom) ▷ P ⊗≫
        σY ◁ (Φ.map₂ (Φ.mapComp O C).inv ≫ Φ.map₂ (Φ.map₂ X₀.hom)) ▷
          (Φ.map (σX ≫ Φ.map p) ≫ P) ⊗≫
        σY ◁ ((Φ.mapComp (Φ.map O₁) (σX ≫ Φ.map p)).inv ≫
          (Φ.mapComp (Φ.map O₁) (σX ≫ Φ.map p)).hom) ▷ P ⊗≫
        νO₁.inv ▷ (Φ.map (σX ≫ Φ.map p) ≫ P) ⊗≫
        Φ.map (Φ.map O₁) ◁ pc.inv ⊗≫
        (Φ.mapComp (Φ.map O₁) P).inv ▷ (σX ≫ Φ.map p) ⊗≫ 𝟙 _ := by
      simp only [Iso.inv_hom_id]
      rw [← whisker_exchange]
      simp only [H, X₂]
      bicategory
    _ = _ := by bicategory

/-- A cap behind a letter and in front of it, in any bicategory. -/
theorem capLetter_eq {Y X : B} {O : Y ⟶ X} {p : Φ.obj X ⟶ X} {capY : Φ.obj Y ⟶ Y}
    {capY' : Φ.obj (Φ.obj Y) ⟶ Φ.obj Y} {capX : Φ.obj X ⟶ X}
    {capX' : Φ.obj (Φ.obj X) ⟶ Φ.obj X} {σY : Φ.obj (Φ.obj Y) ⟶ Φ.obj (Φ.obj Y)}
    {σX : Φ.obj (Φ.obj X) ⟶ Φ.obj (Φ.obj X)} {R : Φ.obj Y ⟶ Φ.obj X}
    {R' : Φ.obj (Φ.obj Y) ⟶ Φ.obj X}
    (νO : Φ.map (Φ.map O) ≫ σX ≅ σY ≫ Φ.map (Φ.map O))
    (nO : BicatSquare capY capX (Φ.map O) O)
    (nO' : BicatSquare capY' capX' (Φ.map (Φ.map O)) (Φ.map O))
    (np : BicatSquare capX' capX (Φ.map p) p)
    (nOp : BicatSquare capY' capX (Φ.map (Φ.map O ≫ p)) (Φ.map O ≫ p))
    (slY : BicatSquare (Φ.map capY) capY' σY (𝟙 (Φ.obj Y)))
    (slX : BicatSquare (Φ.map capX) capX' σX (𝟙 (Φ.obj X)))
    (κ : Φ.map O ≅ R) (κ' : Φ.map (Φ.map O ≫ p) ≅ R')
    (ex : σY ≫ R' ≅ Φ.map R ≫ σX ≫ Φ.map p)
    (hOp : nOp = BicatSquare.changeSides (Φ.mapComp _ _).symm (Iso.refl _)
      (BicatSquare.comp nO' np))
    (hsl : BicatSquare.IsCompatible (BicatSquare.paste νO nO')
      (BicatSquare.paste (BicatSquare.mapPseudofunctor Φ nO) (BicatSquare.id (Φ.map O))) slY slX)
    (hA : (whiskerLeftIso σY κ' ≪≫ ex).hom =
      (whiskerLeftIso σY (Φ.mapComp (Φ.map O) p) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso νO.symm _ ≪≫ α_ _ _ _ ≪≫
          whiskerRightIso (Φ.map₂Iso κ) _).hom) :
    let capC : Φ.map capX ≫ p ≅ (σX ≫ Φ.map p) ≫ capX :=
      BicatSquare.changeEnds (Iso.refl _) (λ_ p)
        (BicatSquare.paste (Iso.symm slX : BicatSquare σX (𝟙 _) (Φ.map capX) capX')
          (Iso.symm np : BicatSquare (Φ.map p) p capX' capX))
    let cellC : capY ≫ O ≅ R ≫ capX := Iso.symm nO ≪≫ whiskerRightIso κ _
    let left : Φ.map capY ≫ Φ.map O ≫ p ≅ (Φ.map R ≫ σX ≫ Φ.map p) ≫ capX :=
      (α_ _ _ _).symm ≪≫
        whiskerRightIso ((Φ.mapComp _ _).symm ≪≫ Φ.map₂Iso cellC ≪≫ Φ.mapComp _ _) p ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso _ capC ≪≫ (α_ _ _ _).symm
    let cell' : capY' ≫ Φ.map O ≫ p ≅ R' ≫ capX := Iso.symm nOp ≪≫ whiskerRightIso κ' _
    left.hom =
      (whiskerRightIso ((ρ_ _).symm ≪≫ Iso.symm slY) _ ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso _ cell' ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso ex _).hom := by
  intro capC cellC left cell'
  dsimp only [capC, cellC, left, cell']
  subst hOp
  simp only [BicatSquare.changeEnds, BicatSquare.changeSides, BicatSquare.comp, BicatSquare.paste,
    Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
    Pseudofunctor.map₂_whisker_right, Category.assoc, id_whiskerRight, Category.id_comp,
    Bicategory.whiskerLeft_id, Category.comp_id] at hA ⊢
  simp only [BicatSquare.IsCompatible, BicatSquare.paste, BicatSquare.mapPseudofunctor,
    BicatSquare.id, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    PrelaxFunctor.map₂Iso_hom] at hsl
  have hsl' : 𝟙 (Φ.map capY ≫ Φ.map O) ⊗≫ slY.inv ▷ Φ.map O ⊗≫ σY ◁ nO'.inv ⊗≫
      νO.inv ▷ capX' ⊗≫ 𝟙 (Φ.map (Φ.map O) ≫ σX ≫ capX') =
        𝟙 (Φ.map capY ≫ Φ.map O) ⊗≫ ((Φ.mapComp _ _).inv ≫ Φ.map₂ nO.inv ≫
          (Φ.mapComp _ _).hom) ⊗≫ Φ.map (Φ.map O) ◁ slX.inv ⊗≫
        𝟙 (Φ.map (Φ.map O) ≫ σX ≫ capX') := by
    have h := congrArg (fun t => 𝟙 (Φ.map capY ≫ Φ.map O) ⊗≫
      ((Φ.mapComp capY O).inv ≫ Φ.map₂ nO.inv ≫ (Φ.mapComp _ _).hom) ⊗≫
      Φ.map (Φ.map O) ◁ slX.inv ⊗≫ t ⊗≫ slY.inv ▷ Φ.map O ⊗≫ σY ◁ nO'.inv ⊗≫
      νO.inv ▷ capX' ⊗≫ 𝟙 (Φ.map (Φ.map O) ≫ σX ≫ capX')) hsl
    refine Eq.trans ?_ (h.trans ?_)
    · symm
      calc
        _ = 𝟙 (Φ.map capY ≫ Φ.map O) ⊗≫ ((Φ.mapComp _ _).inv ≫ Φ.map₂ nO.inv ≫
            (Φ.mapComp _ _).hom) ⊗≫ Φ.map (Φ.map O) ◁ (slX.inv ≫ slX.hom) ⊗≫
            ((Φ.mapComp _ _).inv ≫ Φ.map₂ nO.hom ≫ (Φ.mapComp _ _).hom) ⊗≫
            slY.inv ▷ Φ.map O ⊗≫ σY ◁ nO'.inv ⊗≫ νO.inv ▷ capX' ⊗≫ 𝟙 _ := by bicategory
        _ = 𝟙 (Φ.map capY ≫ Φ.map O) ⊗≫ ((Φ.mapComp _ _).inv ≫ Φ.map₂ nO.inv ≫
            ((Φ.mapComp _ _).hom ≫ (Φ.mapComp _ _).inv) ≫ Φ.map₂ nO.hom ≫
              (Φ.mapComp _ _).hom) ⊗≫
            slY.inv ▷ Φ.map O ⊗≫ σY ◁ nO'.inv ⊗≫ νO.inv ▷ capX' ⊗≫ 𝟙 _ := by
          rw [Iso.inv_hom_id]; bicategory
        _ = _ := by
          rw [Iso.hom_inv_id, Category.id_comp, PrelaxFunctor.map₂_inv_hom_assoc,
            Iso.inv_hom_id]
          bicategory
    · calc
        _ = 𝟙 (Φ.map capY ≫ Φ.map O) ⊗≫ ((Φ.mapComp _ _).inv ≫ Φ.map₂ nO.inv ≫
            (Φ.mapComp _ _).hom) ⊗≫ Φ.map (Φ.map O) ◁ slX.inv ⊗≫ νO.hom ▷ capX' ⊗≫
            σY ◁ nO'.hom ⊗≫ (slY.hom ≫ slY.inv) ▷ Φ.map O ⊗≫ σY ◁ nO'.inv ⊗≫
            νO.inv ▷ capX' ⊗≫ 𝟙 _ := by bicategory
        _ = 𝟙 (Φ.map capY ≫ Φ.map O) ⊗≫ ((Φ.mapComp _ _).inv ≫ Φ.map₂ nO.inv ≫
            (Φ.mapComp _ _).hom) ⊗≫ Φ.map (Φ.map O) ◁ slX.inv ⊗≫ νO.hom ▷ capX' ⊗≫
            σY ◁ (nO'.hom ≫ nO'.inv) ⊗≫ νO.inv ▷ capX' ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id]; bicategory
        _ = 𝟙 (Φ.map capY ≫ Φ.map O) ⊗≫ ((Φ.mapComp _ _).inv ≫ Φ.map₂ nO.inv ≫
            (Φ.mapComp _ _).hom) ⊗≫ Φ.map (Φ.map O) ◁ slX.inv ⊗≫
            (νO.hom ≫ νO.inv) ▷ capX' ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id]; bicategory
        _ = _ := by rw [Iso.hom_inv_id]; bicategory
  calc
    _ = 𝟙 _ ⊗≫ ((Φ.mapComp _ _).inv ≫ Φ.map₂ nO.inv ≫ (Φ.mapComp _ _).hom) ▷ p ⊗≫
        (Φ.map₂ κ.hom ▷ (Φ.map capX ≫ p) ≫ Φ.map R ◁ (Φ.map capX ◁ (λ_ p).inv ≫
          (α_ _ _ _).inv ≫ slX.inv ▷ p ≫ (α_ _ _ _).hom ≫ σX ◁ np.inv ≫ (α_ _ _ _).inv)) ⊗≫
        𝟙 _ := by
      rw [Iso.inv_hom_id, Category.comp_id]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 (Φ.map capY ≫ Φ.map O) ⊗≫ ((Φ.mapComp _ _).inv ≫ Φ.map₂ nO.inv ≫
          (Φ.mapComp _ _).hom) ⊗≫ Φ.map (Φ.map O) ◁ slX.inv ⊗≫
          𝟙 (Φ.map (Φ.map O) ≫ σX ≫ capX')) ▷ p ⊗≫
        (Φ.map (Φ.map O) ≫ σX) ◁ np.inv ⊗≫ Φ.map₂ κ.hom ▷ ((σX ≫ Φ.map p) ≫ capX) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ slY.inv ▷ (Φ.map O ≫ p) ⊗≫ σY ◁ nO'.inv ▷ p ⊗≫
        (νO.inv ▷ (capX' ≫ p) ≫ (Φ.map (Φ.map O) ≫ σX) ◁ np.inv) ⊗≫
        Φ.map₂ κ.hom ▷ ((σX ≫ Φ.map p) ≫ capX) ⊗≫ 𝟙 _ := by
      rw [← hsl']; bicategory
    _ = 𝟙 _ ⊗≫ slY.inv ▷ (Φ.map O ≫ p) ⊗≫ σY ◁ nO'.inv ▷ p ⊗≫
        (σY ≫ Φ.map (Φ.map O)) ◁ np.inv ⊗≫
        σY ◁ ((Φ.mapComp (Φ.map O) p).inv ≫ (Φ.mapComp (Φ.map O) p).hom) ▷ capX ⊗≫
        (νO.inv ▷ Φ.map p ⊗≫ Φ.map₂ κ.hom ▷ (σX ≫ Φ.map p)) ▷ capX ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ slY.inv ▷ (Φ.map O ≫ p) ⊗≫ σY ◁ nO'.inv ▷ p ⊗≫
        (σY ≫ Φ.map (Φ.map O)) ◁ np.inv ⊗≫
        σY ◁ (Φ.mapComp (Φ.map O) p).inv ▷ capX ⊗≫
        (σY ◁ κ'.hom ≫ ex.hom) ▷ capX ⊗≫ 𝟙 _ := by
      rw [hA]; bicategory
    _ = _ := by bicategory

end Abstract

section Letters

open Canon Canon.SymmetricMonoidalBicategoryData
open SymmetricMonoidalHomomorphism (leftTensoring)

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : Canon.SymmetricMonoidalBicategoryData.unit ⟶ a} {q : ℕ}
  (e : a ⟶ Canon.SymmetricMonoidalBicategoryData.unit)
  (r : tensorHom (𝟙 a) i ≫ m ≅ (Canon.SymmetricMonoidalBicategoryData.rightUnitor a).inv)
  {L : List PUnit.{o + 1}}

/-- The cell of a cap behind a letter is the slide past the cap, the cap in front of the letter
and the exchange of the new colour with it. -/
theorem capPast_eq (x : Fin q) (cs : NestColouring q L) :
    Forest.liftCellMap (L := PUnit.unit :: L) (L' := L) (cs := cs)
        (cs' := ((0 : Fin (q + 1)), cs.map Fin.succ)) x (x' := x.succ)
        (Forest.capCarries e (Forest.act m q x)) (Forest.capCell e r cs) =
      whiskerRightIso ((ρ_ _).symm ≪≫
          Iso.symm (Forest.capSlide e (nest (Forest.letterObj a) L))) _ ≪≫
        α_ _ _ _ ≪≫
          whiskerLeftIso _
            (Forest.capCell (m := m) (i := i) (L := PUnit.unit :: L) e r (x, cs)) ≪≫
          (α_ _ _ _).symm ≪≫
          whiskerRightIso (Forest.exchangeCell (m := m) (i := i) (c := x.succ) (d := 0)
            (Forest.pantsCarries m (Forest.act m q x)) (cs.map Fin.succ))
            (Forest.capHead e (Forest.slots a q)) := by
  refine Iso.ext ?_
  simp only [Forest.exchangeCell, Forest.liftCellMap, Forest.capCell,
    Forest.mapCell, Forest.capCarries, SymmetricMonoidalHomomorphism.compTensorLeft_eq]
  have hν := swapHeadNat_natural (𝟙 (𝟙 a)) (𝟙 (𝟙 a))
    (Forest.mapCell (Forest.ColourMap.add m i q) (Iso.refl _) cs).hom
  have hru := Forest.respects_pantsRightUnit r (Forest.act m q x)
  refine capLetter_eq (leftTensoring a) (swapHeadNat (𝟙 a) (𝟙 a) (Forest.openForest m i q cs))
    (Forest.capHeadNat e (Forest.openForest m i q cs))
    (Forest.capHeadNat e (tensorHom (𝟙 a) (Forest.openForest m i q cs)))
    (Forest.capHeadNat e (Forest.act m q x)) _
    (Forest.capSlide e (nest (Forest.letterObj a) L)) (Forest.capSlide e (Forest.slots a q))
    _ _ _ ?hOp ?hsl ?hA
  case hOp =>
    rw [Forest.capHeadNat_comp]
    simp only [SymmetricMonoidalHomomorphism.compTensorLeft_eq]
    rfl
  case hsl =>
    have h := Forest.capSlide_natural e (Forest.openForest m i q cs)
    rw [Forest.tensor_id_eq_leftTensoring] at h
    exact h
  case hA =>
    refine capLetter_exchange (leftTensoring a)
      (swapHeadNat (𝟙 a) (𝟙 a) (Forest.openForest m i q cs))
      (swapHeadNat (𝟙 a) (𝟙 a) (Forest.openForest m i (q + 1) (cs.map Fin.succ)))
      (swapHeadNat (𝟙 a) (𝟙 a) (Forest.cupHead i (Forest.slots a q)))
      (Forest.mapCell (Forest.ColourMap.add m i q) (Iso.refl _) cs)
      (Forest.cupCarries i (Forest.act m q x)) (Forest.pantsCarries m (Forest.act m q x))
      (Forest.pantsRightUnit r (Forest.slots a q)) ?_ ?_
    · rw [swapHeadNat_compTensorLeft] at hν
      simp only [compTensorLeftTwice, SymmetricMonoidalHomomorphism.compTensorLeft_eq] at hν
      exact hν
    · simp only [Forest.Respects, Forest.Carries.shift, Forest.Carries.comp, Forest.Carries.id,
        Forest.tensor_id_eq_leftTensoring, SymmetricMonoidalHomomorphism.compTensorLeft_eq,
        Forest.tensorId_eq_leftTensoring] at hru
      exact hru

/-- **A letter passes a cap.** -/
theorem agrees_capPast (x : Fin q) (cs : NestColouring q L) :
    Move.Agrees
      ⟨tensorHom (𝟙 a) (Forest.capHead e (nest (Forest.letterObj a) L)),
        Forest.liftCellMap (L := PUnit.unit :: L) (L' := L) (cs := cs)
          (cs' := ((0 : Fin (q + 1)), cs.map Fin.succ)) x (x' := x.succ)
          (Forest.capCarries e (Forest.act m q x)) (Forest.capCell e r cs)⟩
      ((Move.mk (Forest.capHead e (nest (Forest.letterObj a) (PUnit.unit :: L)))
          (Forest.capCell (m := m) (i := i) (L := PUnit.unit :: L) e r (x, cs))).comp
        ((Move.exchange (Forest.openForest m i (q + 1) (cs.map Fin.succ))
          (Forest.pantsCarries m (Forest.act m q x))).after
            (Forest.capHead e (Forest.slots a q)))) :=
  ⟨_, capPast_eq e r x cs⟩

end Letters

end BordismPresentation.Push
