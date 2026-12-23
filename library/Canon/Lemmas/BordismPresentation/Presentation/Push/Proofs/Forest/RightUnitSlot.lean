/-
The right unit of pants carries shifted actions.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.RightUnitPass
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Flip
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Related

/-!
# The right unit of pants carries shifted actions

A cup and pants behind it carry a shifted action to itself by their two slides.  The right unit,
which removes them, commutes with these squares.

## Main results

* `Push.Forest.tensorId_eq_leftTensoring`, `Push.Forest.respects_pantsRightUnit`.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Push.Forest

section Abstract

variable {B : Type u} [Bicategory.{w, v} B] (Φ : B ⥤ᵖ B)

/-- A right unit of heads carries a shifted action, in any bicategory with an endofunctor putting
a factor in front. -/
theorem rightUnit_carries {X : B} {p : Φ.obj X ⟶ X} {C : X ⟶ Φ.obj X}
    {C' : Φ.obj X ⟶ Φ.obj (Φ.obj X)} {σ : Φ.obj (Φ.obj X) ⟶ Φ.obj (Φ.obj X)}
    {σ₂ : Φ.obj (Φ.obj (Φ.obj X)) ⟶ Φ.obj (Φ.obj (Φ.obj X))}
    {P : Φ.obj (Φ.obj X) ⟶ Φ.obj X} {P' : Φ.obj (Φ.obj (Φ.obj X)) ⟶ Φ.obj (Φ.obj X)}
    (νC : Φ.map (Φ.map C) ≫ σ₂ ≅ σ ≫ Φ.map (Φ.map C))
    (cs : Canon.BicatSquare (Φ.map C) C' (𝟙 (Φ.obj X)) σ)
    (ps : (σ₂ ≫ Φ.map σ) ≫ P' ≅ Φ.map P ≫ σ) (nP : Φ.map (Φ.map p) ≫ P ≅ P' ≫ Φ.map p)
    (nC : p ≫ C ≅ C' ≫ Φ.map p) (ru : Φ.map C ≫ P ≅ 𝟙 (Φ.obj X))
    (ru' : Φ.map C' ≫ P' ≅ 𝟙 (Φ.obj (Φ.obj X)))
    (hs : (whiskerRightIso (Φ.mapComp _ _) σ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ ps.symm ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso νC _ ≪≫
          α_ _ _ _ ≪≫ whiskerLeftIso _ ((Φ.mapComp _ _).symm ≪≫
            Φ.map₂Iso (Iso.symm cs ≪≫ λ_ _))) _ ≪≫ α_ _ _ _).hom =
      (whiskerRightIso (Φ.map₂Iso ru ≪≫ Φ.mapId _) σ ≪≫ λ_ σ ≪≫ (ρ_ σ).symm ≪≫
        whiskerLeftIso σ ru'.symm).hom)
    (hn : Canon.BicatSquare.IsCompatible
      (Canon.BicatSquare.paste (Canon.BicatSquare.mapPseudofunctor Φ nC) nP)
      (Canon.BicatSquare.id (Φ.map p)) ru' ru) :
    let cup : Φ.map C ≫ σ ≫ Φ.map p ≅ p ≫ C :=
      Canon.BicatSquare.changeEnds (λ_ p) (Iso.refl _)
        (Canon.BicatSquare.paste (Iso.symm cs : Canon.BicatSquare (𝟙 _) σ (Φ.map C) C')
          (Iso.symm nC : Canon.BicatSquare p (Φ.map p) C' C))
    let pants : Φ.map P ≫ σ ≫ Φ.map p ≅ (σ₂ ≫ Φ.map (σ ≫ Φ.map p)) ≫ P :=
      Canon.BicatSquare.changeEnds (α_ _ _ _ ≪≫ whiskerLeftIso _ (Φ.mapComp _ _).symm)
        (Iso.refl _)
        (Canon.BicatSquare.paste (Iso.symm ps : Canon.BicatSquare (σ₂ ≫ Φ.map σ) σ (Φ.map P) P')
          (Iso.symm nP : Canon.BicatSquare (Φ.map (Φ.map p)) (Φ.map p) P' P))
    let shifted : Φ.map (Φ.map C) ≫ σ₂ ≫ Φ.map (σ ≫ Φ.map p) ≅ (σ ≫ Φ.map p) ≫ Φ.map C :=
      Canon.BicatSquare.paste νC (Canon.BicatSquare.mapPseudofunctor Φ cup)
    Canon.BicatSquare.IsNatural
      (Canon.BicatSquare.changeSides (Φ.mapComp _ _).symm (Iso.refl _)
        (Canon.BicatSquare.comp shifted pants))
      (Canon.BicatSquare.changeSides (Φ.mapId _).symm (Iso.refl _)
        (Canon.BicatSquare.idSides (σ ≫ Φ.map p)))
      (Φ.map₂ ru.hom) ru.hom := by
  intro cup pants shifted
  dsimp only [cup, pants, shifted]
  let Ξ : Φ.map (Φ.map C) ≫ Φ.map σ ≅ Φ.map C' :=
    (Φ.mapComp _ _).symm ≪≫ Φ.map₂Iso (Iso.symm cs ≪≫ λ_ _)
  let Ξn : Φ.map C' ≫ Φ.map (Φ.map p) ≅ Φ.map p ≫ Φ.map C :=
    (Φ.mapComp _ _).symm ≪≫ Φ.map₂Iso nC.symm ≪≫ Φ.mapComp _ _
  have eΞ : Ξ.hom = (Φ.mapComp _ _).inv ≫ Φ.map₂ (cs.inv ≫ (λ_ C').hom) := rfl
  have eΞn : Ξn.hom = (Φ.mapComp _ _).inv ≫ Φ.map₂ nC.inv ≫ (Φ.mapComp _ _).hom := rfl
  have eΞn' : Ξn.inv = ((Φ.mapComp _ _).inv ≫ Φ.map₂ nC.hom) ≫ (Φ.mapComp _ _).hom := rfl
  clear_value Ξ Ξn
  have hn' : 𝟙 ((Φ.map C' ≫ P') ≫ Φ.map p) ⊗≫ Φ.map C' ◁ nP.inv ⊗≫ Ξn.hom ▷ P ⊗≫ Φ.map p ◁ ru.hom ⊗≫
      𝟙 (Φ.map p) = 𝟙 ((Φ.map C' ≫ P') ≫ Φ.map p) ⊗≫ ru'.hom ▷ Φ.map p ⊗≫ 𝟙 (Φ.map p) := by
    simp only [Canon.BicatSquare.IsCompatible, Canon.BicatSquare.paste,
      Canon.BicatSquare.mapPseudofunctor, Canon.BicatSquare.id, Iso.trans_hom, Iso.symm_hom,
      whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom] at hn
    have h := congrArg (fun t => 𝟙 ((Φ.map C' ≫ P') ≫ Φ.map p) ⊗≫ Φ.map C' ◁ nP.inv ⊗≫
      Ξn.hom ▷ P ⊗≫ t ⊗≫ 𝟙 (Φ.map p)) hn
    refine Eq.trans ?_ (h.trans ?_)
    · bicategory
    · calc
        _ = 𝟙 _ ⊗≫ Φ.map C' ◁ nP.inv ⊗≫ (Ξn.hom ≫ Ξn.inv) ▷ P ⊗≫ Φ.map C' ◁ nP.hom ⊗≫
            ru'.hom ▷ Φ.map p ⊗≫ 𝟙 _ := by
          rw [eΞn']
          bicategory
        _ = 𝟙 _ ⊗≫ Φ.map C' ◁ (nP.inv ≫ nP.hom) ⊗≫ ru'.hom ▷ Φ.map p ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id]; bicategory
        _ = _ := by rw [Iso.inv_hom_id]; bicategory
  have hs' : 𝟙 (Φ.map (Φ.map C ≫ P) ≫ σ) ⊗≫ (Φ.mapComp (Φ.map C) P).hom ▷ σ ⊗≫
      Φ.map (Φ.map C) ◁ ps.inv ⊗≫
      νC.hom ▷ (Φ.map σ ≫ P') ⊗≫ σ ◁ Ξ.hom ▷ P' ⊗≫ σ ◁ ru'.hom ⊗≫ 𝟙 σ =
        (Φ.map₂ ru.hom ≫ (Φ.mapId _).hom) ▷ σ ⊗≫ 𝟙 σ := by
    have h := congrArg (fun t => t ≫ σ ◁ ru'.hom ≫ (ρ_ σ).hom) hs
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, Category.assoc, whiskerLeft_inv_hom_assoc,
      Iso.inv_hom_id, Category.comp_id] at h
    rw [eΞ, PrelaxFunctor.map₂_comp]
    refine Eq.trans ?_ (Eq.trans h ?_) <;> bicategory
  simp only [Canon.BicatSquare.IsNatural, Canon.BicatSquare.changeSides,
    Canon.BicatSquare.changeEnds, Canon.BicatSquare.paste, Canon.BicatSquare.comp,
    Canon.BicatSquare.mapPseudofunctor, Canon.BicatSquare.idSides, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_associator, Canon.BicatSquare.map₂_associator_inv, Category.assoc,
    Iso.inv_hom_id_assoc, comp_whiskerRight, whiskerLeft_comp, Bicategory.whiskerLeft_id,
    Category.comp_id, id_whiskerRight, Iso.refl_inv, PrelaxFunctor.map₂_id, Iso.symm_inv,
    Pseudofunctor.map₂_left_unitor]
  calc
    _ = 𝟙 (Φ.map (Φ.map C ≫ P) ≫ σ ≫ Φ.map p) ⊗≫
        ((Φ.map₂ ru.hom ≫ (Φ.mapId _).hom) ▷ σ ⊗≫ 𝟙 σ) ▷ Φ.map p ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (Φ.mapComp (Φ.map C) P).hom ▷ (σ ≫ Φ.map p) ⊗≫
        Φ.map (Φ.map C) ◁ ps.inv ▷ Φ.map p ⊗≫ νC.hom ▷ (Φ.map σ ≫ P' ≫ Φ.map p) ⊗≫
        σ ◁ Ξ.hom ▷ (P' ≫ Φ.map p) ⊗≫ σ ◁ (ru'.hom ▷ Φ.map p) ⊗≫ 𝟙 _ := by
      rw [← hs']; bicategory
    _ = 𝟙 _ ⊗≫ (Φ.mapComp (Φ.map C) P).hom ▷ (σ ≫ Φ.map p) ⊗≫
        Φ.map (Φ.map C) ◁ ps.inv ▷ Φ.map p ⊗≫ νC.hom ▷ (Φ.map σ ≫ P' ≫ Φ.map p) ⊗≫
        σ ◁ Ξ.hom ▷ (P' ≫ Φ.map p) ⊗≫
        σ ◁ (𝟙 ((Φ.map C' ≫ P') ≫ Φ.map p) ⊗≫ ru'.hom ▷ Φ.map p ⊗≫ 𝟙 (Φ.map p)) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (Φ.mapComp (Φ.map C) P).hom ▷ (σ ≫ Φ.map p) ⊗≫
        Φ.map (Φ.map C) ◁ ps.inv ▷ Φ.map p ⊗≫
        ((νC.hom ≫ 𝟙 _) ▷ (Φ.map σ ≫ P' ≫ Φ.map p) ⊗≫
          σ ◁ (Ξ.hom ▷ (P' ≫ Φ.map p) ⊗≫ Φ.map C' ◁ nP.inv)) ⊗≫
        σ ◁ Ξn.hom ▷ P ⊗≫ (σ ≫ Φ.map p) ◁ ru.hom ⊗≫ 𝟙 _ := by
      rw [← hn']; bicategory
    _ = 𝟙 _ ⊗≫ (Φ.mapComp (Φ.map C) P).hom ▷ (σ ≫ Φ.map p) ⊗≫
        Φ.map (Φ.map C) ◁ ps.inv ▷ Φ.map p ⊗≫
        (νC.hom ▷ (Φ.map σ ≫ P' ≫ Φ.map p) ≫ (σ ≫ Φ.map (Φ.map C)) ◁ Φ.map σ ◁ nP.inv) ⊗≫
        σ ◁ Ξ.hom ▷ (Φ.map (Φ.map p) ≫ P) ⊗≫
        σ ◁ Ξn.hom ▷ P ⊗≫ (σ ≫ Φ.map p) ◁ ru.hom ⊗≫ 𝟙 _ := by
      have e := whisker_exchange Ξ.hom nP.inv
      calc
        _ = 𝟙 _ ⊗≫ (Φ.mapComp (Φ.map C) P).hom ▷ (σ ≫ Φ.map p) ⊗≫
            Φ.map (Φ.map C) ◁ ps.inv ▷ Φ.map p ⊗≫ νC.hom ▷ (Φ.map σ ≫ P' ≫ Φ.map p) ⊗≫
            σ ◁ (Ξ.hom ▷ (P' ≫ Φ.map p) ≫ Φ.map C' ◁ nP.inv) ⊗≫
            σ ◁ Ξn.hom ▷ P ⊗≫ (σ ≫ Φ.map p) ◁ ru.hom ⊗≫ 𝟙 _ := by bicategory
        _ = _ := by rw [← e]; bicategory
    _ = 𝟙 _ ⊗≫ (Φ.mapComp (Φ.map C) P).hom ▷ (σ ≫ Φ.map p) ⊗≫
        Φ.map (Φ.map C) ◁ ps.inv ▷ Φ.map p ⊗≫ Φ.map (Φ.map C) ◁ σ₂ ◁ Φ.map σ ◁ nP.inv ⊗≫
        (Φ.map (Φ.map C) ≫ σ₂) ◁ ((Φ.mapComp σ (Φ.map p)).inv ≫
          (Φ.mapComp σ (Φ.map p)).hom) ▷ P ⊗≫
        νC.hom ▷ (Φ.map σ ≫ Φ.map (Φ.map p) ≫ P) ⊗≫
        σ ◁ Ξ.hom ▷ (Φ.map (Φ.map p) ≫ P) ⊗≫
        σ ◁ Ξn.hom ▷ P ⊗≫ (σ ≫ Φ.map p) ◁ ru.hom ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, Iso.inv_hom_id]; bicategory
    _ = _ := by
      have e := whisker_exchange νC.hom (Φ.mapComp σ (Φ.map p)).hom
      calc
        _ = 𝟙 _ ⊗≫ (Φ.mapComp (Φ.map C) P).hom ▷ (σ ≫ Φ.map p) ⊗≫
            Φ.map (Φ.map C) ◁ ps.inv ▷ Φ.map p ⊗≫ Φ.map (Φ.map C) ◁ σ₂ ◁ Φ.map σ ◁ nP.inv ⊗≫
            (Φ.map (Φ.map C) ≫ σ₂) ◁ (Φ.mapComp σ (Φ.map p)).inv ▷ P ⊗≫
            ((Φ.map (Φ.map C) ≫ σ₂) ◁ (Φ.mapComp σ (Φ.map p)).hom ≫
              νC.hom ▷ (Φ.map σ ≫ Φ.map (Φ.map p))) ▷ P ⊗≫
            σ ◁ Ξ.hom ▷ (Φ.map (Φ.map p) ≫ P) ⊗≫
            σ ◁ Ξn.hom ▷ P ⊗≫ (σ ≫ Φ.map p) ◁ ru.hom ⊗≫ 𝟙 _ := by bicategory
        _ = 𝟙 _ ⊗≫ (Φ.mapComp (Φ.map C) P).hom ▷ (σ ≫ Φ.map p) ⊗≫
            Φ.map (Φ.map C) ◁ ps.inv ▷ Φ.map p ⊗≫ Φ.map (Φ.map C) ◁ σ₂ ◁ Φ.map σ ◁ nP.inv ⊗≫
            (Φ.map (Φ.map C) ≫ σ₂) ◁ (Φ.mapComp σ (Φ.map p)).inv ▷ P ⊗≫
            (νC.hom ▷ Φ.map (σ ≫ Φ.map p) ≫
              (σ ≫ Φ.map (Φ.map C)) ◁ (Φ.mapComp σ (Φ.map p)).hom) ▷ P ⊗≫
            σ ◁ ((Φ.mapComp (Φ.map C) σ).inv ≫ Φ.map₂ cs.inv ≫
              (Φ.mapComp (𝟙 (Φ.obj X)) C').hom) ▷ (Φ.map (Φ.map p) ≫ P) ⊗≫
            σ ◁ ((Φ.mapId (Φ.obj X)).hom ▷ (Φ.map C' ≫ Φ.map (Φ.map p)) ≫
              𝟙 _ ◁ Ξn.hom) ▷ P ⊗≫
            (σ ≫ Φ.map p) ◁ ru.hom ⊗≫ 𝟙 _ := by
          rw [e]
          simp only [eΞ, PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_left_unitor]
          bicategory
        _ = 𝟙 _ ⊗≫ (Φ.mapComp (Φ.map C) P).hom ▷ (σ ≫ Φ.map p) ⊗≫
            Φ.map (Φ.map C) ◁ ps.inv ▷ Φ.map p ⊗≫ Φ.map (Φ.map C) ◁ σ₂ ◁ Φ.map σ ◁ nP.inv ⊗≫
            (Φ.map (Φ.map C) ≫ σ₂) ◁ (Φ.mapComp σ (Φ.map p)).inv ▷ P ⊗≫
            νC.hom ▷ Φ.map (σ ≫ Φ.map p) ▷ P ⊗≫
            σ ◁ ((Φ.mapComp (Φ.map C) (σ ≫ Φ.map p)).inv ≫
              (Φ.mapComp (Φ.map C) (σ ≫ Φ.map p)).hom) ▷ P ⊗≫
            (σ ≫ Φ.map (Φ.map C)) ◁ (Φ.mapComp σ (Φ.map p)).hom ▷ P ⊗≫
            σ ◁ ((Φ.mapComp (Φ.map C) σ).inv ≫ Φ.map₂ cs.inv ≫
              (Φ.mapComp (𝟙 (Φ.obj X)) C').hom) ▷ (Φ.map (Φ.map p) ≫ P) ⊗≫
            (σ ≫ Φ.map (𝟙 _)) ◁ Ξn.hom ▷ P ⊗≫
            σ ◁ ((Φ.mapComp (𝟙 (Φ.obj X)) p).inv ≫ (Φ.mapComp (𝟙 (Φ.obj X)) p).hom) ▷
              (Φ.map C ≫ P) ⊗≫
            σ ◁ (Φ.mapId (Φ.obj X)).hom ▷ (Φ.map p ≫ Φ.map C ≫ P) ⊗≫
            σ ◁ ((Φ.mapComp p C).inv ≫ (Φ.mapComp p C).hom) ▷ P ⊗≫
            (σ ≫ Φ.map p) ◁ ru.hom ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange (Φ.mapId (Φ.obj X)).hom Ξn.hom, Iso.inv_hom_id, Iso.inv_hom_id,
            Iso.inv_hom_id]
          bicategory
        _ = _ := by
          simp only [eΞn]
          bicategory

end Abstract

open Canon Canon.SymmetricMonoidalBicategoryData
open SymmetricMonoidalHomomorphism (leftTensoring)

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X : M}
  {m : tensorObj a a ⟶ a} {i : Canon.SymmetricMonoidalBicategoryData.unit ⟶ a}

variable (a) in
/-- An identity behind a factor is compared by the pseudofunctor putting the factor in front. -/
theorem tensorId_eq_leftTensoring (Y : M) : tensorId a Y = (leftTensoring a).mapId Y := by
  ext
  change _ = tensor.map₂ (𝟙 (Prod.mkHom (𝟙 a) (𝟙 Y))) ≫ (tensor.mapId (a, Y)).hom
  rw [tensor.map₂_id]
  exact (Category.id_comp _).symm

/-- **The right unit of pants respects shifted actions.** -/
theorem respects_pantsRightUnit
    (r : tensorHom (𝟙 a) i ≫ m ≅ (Canon.SymmetricMonoidalBicategoryData.rightUnitor a).inv)
    (p : tensorObj a X ⟶ X) :
    Respects (pantsRightUnit r X) ((cupCarries i p).shift.comp (pantsCarries m p))
      (Carries.id (Forest.shift p)) := by
  simp only [Respects, Carries.shift, Carries.comp, Carries.id, cupCarries, pantsCarries,
    shiftTwice, tensor_id_eq_leftTensoring, SymmetricMonoidalHomomorphism.compTensorLeft_eq,
    tensorId_eq_leftTensoring]
  refine rightUnit_carries (leftTensoring a) (swapHeadNat (𝟙 a) (𝟙 a) (cupHead i X))
    (cupSlide i X) (pantsSlide m X) (pantsHeadNat m p) (cupHeadNat i p)
    (pantsRightUnit r X) (pantsRightUnit r (tensorObj a X)) ?hs ?hn
  case hs =>
    have h := congrArg Iso.hom (rightUnitPassed_eq r a X)
    simp only [rightUnitPassed, rightUnitMoved, tensorId_eq_leftTensoring,
      SymmetricMonoidalHomomorphism.compTensorLeft_eq] at h
    exact h
  case hn =>
    have h := pantsRightUnit_natural r p
    rw [tensor_id_eq_leftTensoring] at h
    exact h

end BordismPresentation.Push.Forest
