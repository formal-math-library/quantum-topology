/-
A pair followed by pants passes a factor as a cup.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.BraidSlide
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CupPass
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PairCarries
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.LoopConj
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.CircleScalar
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.ExchangeCoev

/-!
# A pair followed by pants carries as a cup

A factor slides past a pair and pants at the head as past the cup of their composite, since the two
exchanges with the product of the pair cancel.  So what the pair and the pants carry is what the cup
carries.

## Main results

* `Push.Forest.respects_coevPants`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X : M}

/-- The exchanges with a product and with its two factors cancel, as a pasted square. -/
theorem isCompatible_swapPair_cancel (x a b z : M) :
    IsCompatible
      (BicatSquare.paste
        ((swapPairForward x a b z).symm :
          BicatSquare (tensorHom (𝟙 x) (associator a b z).hom)
            (associator a b (tensorObj x z)).hom (swapHead x (tensorObj a b) z) (swapPair x a b z))
        (swapPairSquare x a b z))
      (BicatSquare.id (swapHead x (tensorObj a b) z))
      (WeakInverse.tensorLeft x (.ofEquivalence (associator a b z))).unit.symm
      (associator a b (tensorObj x z)).unit.symm := by
  have h := pairInsertSquare_swapPairSquare x a b z
  rw [pairInsertSquare_eq] at h
  simp only [IsCompatible]
  revert h
  generalize hη : (WeakInverse.tensorLeft x (.ofEquivalence (associator a b z))).unit = η,
    (associator a b (tensorObj x z)).unit = η', swapPairForward x a b z = F,
    swapPairSquare x a b z = S
  intro h
  dsimp [BicatSquare.paste, BicatSquare.id, whiskerLeftIso, whiskerRightIso]
  calc
    _ = (α_ _ _ _).inv ≫ F.inv ▷ _ ≫ (α_ _ _ _).hom ≫ tensorHom (𝟙 x) (associator a b z).hom ◁
          S.hom ≫ (α_ _ _ _).inv ≫ η.inv ▷ _ ≫ (λ_ _).hom ≫ ((λ_ _).inv ≫ η.hom ▷ _ ≫
            (α_ _ _ _).hom ≫ tensorHom (𝟙 x) (associator a b z).hom ◁ S.inv ≫ (α_ _ _ _).inv ≫
              F.hom ▷ _ ≫ (α_ _ _ _).hom ≫ swapHead x (tensorObj a b) z ◁ η'.inv ≫
                (ρ_ _).hom) ≫ (λ_ _).inv := by simp
    _ = _ := by
      rw [h]
      simp only [Category.assoc, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
      rw [← hη]
      rfl

/-- The image of a middle pair cancelled is the middle pair of the images cancelled. -/
theorem map_cancelPair {B C : Type*} [Bicategory B] [Bicategory C] (F : B ⥤ᵖ C) {W P Q R S : B}
    {u : W ⟶ P} {c : P ⟶ Q} {g : Q ⟶ R} {g' : R ⟶ Q} {e : Q ⟶ S} {h : P ⟶ S}
    (η : 𝟙 Q ≅ g ≫ g') (φ : c ≫ e ≅ h) :
    (F.mapComp (u ≫ c ≫ g) (g' ≫ e)).symm ≪≫ F.map₂Iso (α_ _ _ _ ≪≫ whiskerLeftIso u
        (α_ _ _ _ ≪≫ whiskerLeftIso c ((α_ _ _ _).symm ≪≫ whiskerRightIso η.symm _ ≪≫ λ_ _) ≪≫
          φ)) =
      (whiskerRightIso (map₃Iso F u c g).symm _ ≪≫
          whiskerLeftIso _ (F.mapComp g' e)) ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso (F.map u) (α_ _ _ _ ≪≫ whiskerLeftIso (F.map c)
          ((α_ _ _ _).symm ≪≫ whiskerRightIso
            ((F.mapId Q).symm ≪≫ F.map₂Iso η ≪≫ F.mapComp g g').symm _ ≪≫ λ_ _) ≪≫
          (F.mapComp c e).symm ≪≫ F.map₂Iso φ) ≪≫ (F.mapComp u h).symm := by
  ext
  simp only [map₃Iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, PrelaxFunctor.map₂_comp,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_associator, BicatSquare.map₂_associator_inv, Pseudofunctor.map₂_left_unitor,
    comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_inv_hom_assoc]
  simp

/-- A factor passes a pair followed by pants as the cup of their composite. -/
theorem isCompatible_coevHeadPass_pantsSlide (k : unit ⟶ tensorObj a a)
    (m : tensorObj a a ⟶ a) (z : M) :
    IsCompatible (BicatSquare.paste (coevHeadPass k a z) (pantsSlide m z))
      (cupSlide (k ≫ m) z) (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) (coevPants m k z))
      (coevPants m k (tensorObj a z)) := by
  have h₁ := isCompatible_layers_coevHeadPass k a z
  have h₂ : IsCompatible (BicatSquare.paste (swapPairSquare a a a z) (swapElbowSquare m a z))
      (pantsSlide m z) (compTensorLeft a _ _) (Iso.refl _) :=
    isCompatible_changeEnds _ _ _
  have h₃ := swapElbowSquare_comp (x := a) (z := z) k m
  have hm := ((isCompatible_paste_assoc _ _ _).symm.trans
    (((isCompatible_swapPair_cancel a a a z).pasteRight (swapElbowSquare m a z)).trans
      (isCompatible_id_paste _)))
  convert ((h₁.symm.pasteRight _).trans (h₂.symm.pasteLeft _)).trans
    ((isCompatible_paste_assoc _ _ _).trans
      ((((isCompatible_paste_assoc _ _ _).trans ((hm.pasteLeft _).trans h₃)).pasteLeft _).trans
        (isCompatible_cupSlide (k ≫ m) z))) using 1
  · have hmc : ∀ {p q r : M} (f : p ⟶ q) (g : q ⟶ r),
        (SymmetricMonoidalHomomorphism.leftTensoring a).mapComp f g =
          (compTensorLeft a f g).symm := fun f g =>
      (Iso.ext (congrArg Iso.inv (SymmetricMonoidalHomomorphism.compTensorLeft_eq a f g))).symm
    have h := map_cancelPair (SymmetricMonoidalHomomorphism.leftTensoring (M := M) a)
      (u := (leftUnitor z).inv) (e := tensorHom m (𝟙 z)) (associator a a z).unit
      (compTensorRight k m z)
    rw [← comp₃TensorLeft_eq_map₃Iso] at h
    simp only [hmc, leftTensoring_mapId] at h
    exact h
  · ext
    simp [coevPants]

variable (k : unit ⟶ tensorObj a a) (m : tensorObj a a ⟶ a) (p : tensorObj a X ⟶ X)

/-- An action past a pair is the passage of the pair and its interchange. -/
theorem isCompatible_coevHeadPass_pairShiftCarries :
    IsCompatible
      (BicatSquare.paste
        ((coevHeadPass k a X).symm :
          BicatSquare (𝟙 (tensorObj a X)) (swapPair a a a X) (tensorHom (𝟙 a) (coevHead k X))
            (coevHead k (tensorObj a X)))
        ((coevHeadNat k p).symm :
          BicatSquare p (tensorHom (𝟙 a) (tensorHom (𝟙 a) p)) (coevHead k (tensorObj a X))
            (coevHead k X)))
      (pairShiftCarries k p) (λ_ p) (shiftTwice p) := by
  simp only [IsCompatible, pairShiftCarries, coevHeadPass]
  generalize coevHeadNat k p = N, coevHeadSlide k a X = S, shiftTwice p = T
  dsimp [BicatSquare.paste, whiskerLeftIso, whiskerRightIso]
  simp only [whiskerLeft_hom_inv_assoc]
  bicategory

/-- **A pair followed by pants carries an action as the cup of their composite.** -/
theorem respects_coevPants :
    Respects (coevPants m k X) ((pairShiftCarries k p).comp (pantsCarries m p))
      (cupCarries (k ≫ m) p) := by
  have hP : IsCompatible
      (BicatSquare.paste
        ((pantsSlide m X).symm :
          BicatSquare (swapPair a a a X) (swapHead a a X) (tensorHom (𝟙 a) (pantsHead m X))
            (pantsHead m (tensorObj a X)))
        ((pantsHeadNat m p).symm :
          BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 a) p)) (tensorHom (𝟙 a) p)
            (pantsHead m (tensorObj a X)) (pantsHead m X)))
      (pantsCarries m p) (shiftTwice p) (Iso.refl _) :=
    isCompatible_changeEnds _ _ _
  have hC := (isCompatible_coevHeadPass_pantsSlide k m X).isNatural_symm.paste
    (coevPants_natural m k p).isNatural_symm
  rw [BicatSquare.paste_symm, BicatSquare.paste_symm, BicatSquare.comp_paste] at hC
  have hU : IsCompatible
      (BicatSquare.paste
        ((cupSlide (k ≫ m) X).symm :
          BicatSquare (𝟙 (tensorObj a X)) (swapHead a a X) (tensorHom (𝟙 a) (cupHead (k ≫ m) X))
            (cupHead (k ≫ m) (tensorObj a X)))
        ((cupHeadNat (k ≫ m) p).symm :
          BicatSquare p (tensorHom (𝟙 a) p) (cupHead (k ≫ m) (tensorObj a X))
            (cupHead (k ≫ m) X)))
      (cupCarries (k ≫ m) p) (λ_ p) (Iso.refl _) :=
    isCompatible_changeEnds _ _ _
  have key := BicatSquare.IsNatural.congr
    ((isCompatible_coevHeadPass_pairShiftCarries k p).comp hP) hU hC
  have h₀ := (BicatSquare.isNatural_changeSides
    (BicatSquare.comp (pairShiftCarries k p) (pantsCarries m p))
    (compTensorLeft a (coevHead k X) (pantsHead m X)) (Iso.refl _)).inv_cells
  simp only [Respects]
  convert h₀.trans key using 1
  · exact (Iso.inv_hom_id_assoc _ _).symm
  · exact (Category.id_comp _).symm

end BordismPresentation.Push.Forest
