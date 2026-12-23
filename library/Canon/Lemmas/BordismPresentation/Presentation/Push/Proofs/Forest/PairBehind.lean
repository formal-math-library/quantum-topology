/-
A pair behind a letter, read at the head.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PairLoops

/-!
# A pair behind a letter

A pair put in at the head and carried past a further letter is the pair put in before that letter,
slid past it, and the exchanges of the letter with the two colours of the pair.

## Main definitions

* `Push.Forest.exchangePair`: the exchanges of a letter with the two colours of a pair.

## Main results

* `Push.Forest.liftCellMap_pairCell`: the pair past the letter, read at the head.
-/

universe o w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a W W' X Y Z : M}
  {p : tensorObj a X ⟶ X} {p' : tensorObj a Y ⟶ Y} {F : X ⟶ Y} {O : W ⟶ X} {O' : W ⟶ Y}

/-- Tensoring with an identity in front respects composites of cells. -/
theorem tensorId_comp₂ {x y : M} {k k₁ k₂ : x ⟶ y} (η : k ⟶ k₁) (θ : k₁ ⟶ k₂) :
    tensorHom₂ (𝟙 (𝟙 a)) (η ≫ θ) = tensorHom₂ (𝟙 (𝟙 a)) η ≫ tensorHom₂ (𝟙 (𝟙 a)) θ := by
  rw [← HomFunctor.tensorHom₂_comp, Category.id_comp]

/-- A carried cell past a letter, whiskered in front. -/
theorem mapStep_whiskerLeft (g : W' ⟶ W) (e : Carries p p' F) (z : O ≫ F ≅ O') :
    mapStep e (α_ g O F ≪≫ whiskerLeftIso g z) =
      whiskerRightIso ((whiskerRightIso (compTensorLeft a g O) p).symm ≪≫ α_ _ _ _) F ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso (tensorHom (𝟙 a) g) (mapStep e z) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (compTensorLeft a g O') p' := by
  have hA := compTensorLeft_assoc a g O F
  have hn := HomFunctor.compTensorLeft_natural_right a g z.hom
  simp only [mapStep]
  generalize compTensorLeft a g O = G, compTensorLeft a (g ≫ O) F = C₁,
    compTensorLeft a O F = C₂, compTensorLeft a g (O ≫ F) = C₃,
    compTensorLeft a g O' = C₄ at hA hn ⊢
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
  change _ ≫ _ ≫ _ ≫ (_ ≫ tensorHom₂ (𝟙 (𝟙 a)) ((α_ g O F).hom ≫ g ◁ z.hom)) ▷ p' =
    _ ≫ _ ≫ _ ◁ (_ ≫ _ ≫ _ ≫ (_ ≫ tensorHom₂ (𝟙 (𝟙 a)) z.hom) ▷ p') ≫ _
  rw [tensorId_comp₂]
  generalize tensorHom₂ (𝟙 (𝟙 a)) (α_ g O F).hom = A₁ at hA ⊢
  generalize tensorHom₂ (𝟙 (𝟙 a)) (g ◁ z.hom) = ζ₁ at hn ⊢
  generalize tensorHom₂ (𝟙 (𝟙 a)) z.hom = ζ at hn ⊢
  symm
  calc
    _ = 𝟙 _ ⊗≫ (G.inv ▷ (p ≫ F) ≫ (tensorHom (𝟙 a) g ≫ tensorHom (𝟙 a) O) ◁ e.inv) ⊗≫
          tensorHom (𝟙 a) g ◁ C₂.hom ▷ p' ⊗≫
            (tensorHom (𝟙 a) g ◁ ζ ≫ C₄.hom) ▷ p' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ tensorHom (𝟙 a) (g ≫ O) ◁ e.inv ⊗≫ G.inv ▷ (tensorHom (𝟙 a) F ≫ p') ⊗≫
          ((α_ _ _ _).hom ≫ tensorHom (𝟙 a) g ◁ C₂.hom ≫ C₃.hom) ▷ p' ⊗≫
            ζ₁ ▷ p' ⊗≫ 𝟙 _ := by rw [← whisker_exchange, hn]; bicategory
    _ = 𝟙 _ ⊗≫ tensorHom (𝟙 a) (g ≫ O) ◁ e.inv ⊗≫
          (G.inv ≫ G.hom) ▷ (tensorHom (𝟙 a) F ≫ p') ⊗≫ C₁.hom ▷ p' ⊗≫
            A₁ ▷ p' ⊗≫ ζ₁ ▷ p' ⊗≫ 𝟙 _ := by rw [← hA]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The exchange at a composite is that at its factors, one after the other. -/
theorem isNatural_swapHeadNat_comp (z : O ≫ F ≅ O') :
    BicatSquare.IsNatural
      (BicatSquare.comp (swapHeadNat (𝟙 a) (𝟙 a) O) (swapHeadNat (𝟙 a) (𝟙 a) F))
      (swapHeadNat (𝟙 a) (𝟙 a) O')
      ((compTensorLeft a (tensorHom (𝟙 a) O) (tensorHom (𝟙 a) F)).hom ≫
        tensorHom₂ (𝟙 (𝟙 a)) ((compTensorLeft a O F).hom ≫ tensorHom₂ (𝟙 (𝟙 a)) z.hom))
      ((compTensorLeft a (tensorHom (𝟙 a) O) (tensorHom (𝟙 a) F)).hom ≫
        tensorHom₂ (𝟙 (𝟙 a)) ((compTensorLeft a O F).hom ≫ tensorHom₂ (𝟙 (𝟙 a)) z.hom)) := by
  have hN := swapHeadNat_natural (λ_ (𝟙 a)).hom (λ_ (𝟙 a)).hom z.hom
  rw [swapHeadNat_comp] at hN
  have key := (BicatSquare.isNatural_changeSides _ _ _).trans hN
  convert key using 1 <;>
  · simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
      Category.assoc]
    erw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp,
      ← HomFunctor.tensorHom₂_comp]
    simp

/-- A shifted carried cell past a letter is the cell behind an exchange. -/
theorem mapStep_shift (e : Carries p p' F) (z : O ≫ F ≅ O') :
    mapStep e.shift
        (compTensorLeft a O F ≪≫ tensorIso (Iso.refl (𝟙 a)) z) =
      whiskerRightIso (shiftCell O p).symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (swapHead a a W)
          (compTensorLeft a _ F ≪≫ tensorIso (Iso.refl (𝟙 a)) (mapStep e z)) ≪≫
        shiftCell O' p' := by
  have hN := isNatural_swapHeadNat_comp (a := a) z
  have hz := congrArg Iso.inv (Iso.ext (tensor_id_hom (a := a) e) :
    BicatSquare.tensor (BicatSquare.id (𝟙 a)) e = compTensorLeft a (tensorHom (𝟙 a) F) p' ≪≫
      tensorIso (Iso.refl _) e ≪≫ (compTensorLeft a p F).symm)
  have h₁ := compTensorLeft_assoc a (tensorHom (𝟙 a) O) p F
  have h₂ := compTensorLeft_assoc a (tensorHom (𝟙 a) O) (tensorHom (𝟙 a) F) p'
  have h₃ := HomFunctor.compTensorLeft_natural_right a (tensorHom (𝟙 a) O) e.inv
  have h₄ := HomFunctor.compTensorLeft_natural_left a
    ((compTensorLeft a O F).hom ≫ tensorHom₂ (𝟙 (𝟙 a)) z.hom) p'
  simp only [mapStep, shiftCell, Carries.shift, BicatSquare.paste, Forest.shift]
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 a)) e = T at hz ⊢
  generalize swapHeadNat (𝟙 a) (𝟙 a) O = NO, swapHeadNat (𝟙 a) (𝟙 a) F = NF,
    swapHeadNat (𝟙 a) (𝟙 a) O' = NO' at hN ⊢
  generalize compTensorLeft a (tensorHom (𝟙 a) O) p = A,
    compTensorLeft a (tensorHom (𝟙 a) O ≫ p) F = A₁,
    compTensorLeft a (tensorHom (𝟙 a) O) (p ≫ F) = A₂,
    compTensorLeft a (tensorHom (𝟙 a) O) (tensorHom (𝟙 a) F) = A₃,
    compTensorLeft a (tensorHom (𝟙 a) O ≫ tensorHom (𝟙 a) F) p' = A₄,
    compTensorLeft a (tensorHom (𝟙 a) O) (tensorHom (𝟙 a) F ≫ p') = A₅,
    compTensorLeft a p F = A₆, compTensorLeft a (tensorHom (𝟙 a) F) p' = A₇,
    compTensorLeft a (tensorHom (𝟙 a) O') p' = A₈ at h₁ h₂ h₃ h₄ hz hN ⊢
  generalize compTensorLeft a O F = C at hN h₄ ⊢
  simp only [Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv,
    Category.assoc] at hz
  change _ = _ ≫ tensorHom₂ (𝟙 (𝟙 a)) e.inv ≫ _ at hz
  simp only [BicatSquare.IsNatural, BicatSquare.comp, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] at hN
  have h₂' : A₅.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (α_ _ _ _).inv =
      tensorHom (𝟙 a) (tensorHom (𝟙 a) O) ◁ A₇.inv ≫ (α_ _ _ _).inv ≫
        A₃.hom ▷ tensorHom (𝟙 a) p' ≫ A₄.hom := by
    refine (Iso.cancel_iso_hom_right _ _ (tensorIso (Iso.refl (𝟙 a)) (α_ _ _ _))).1 ?_
    change (A₅.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (α_ _ _ _).inv) ≫
        tensorHom₂ (𝟙 (𝟙 a)) (α_ _ _ _).hom =
      (_ ◁ A₇.inv ≫ _ ≫ _ ≫ A₄.hom) ≫ tensorHom₂ (𝟙 (𝟙 a)) (α_ _ _ _).hom
    simp only [Category.assoc]
    rw [h₂, ← tensorId_comp₂, Iso.inv_hom_id, HomFunctor.tensorHom₂_id, Category.comp_id,
      Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
  have hY : A.hom ▷ tensorHom (𝟙 a) F ≫ A₁.hom ≫ tensorHom₂ (𝟙 (𝟙 a))
      ((α_ _ _ _).hom ≫ tensorHom (𝟙 a) O ◁ e.inv ≫ (α_ _ _ _).inv ≫
        (C.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) z.hom) ▷ p') =
      (α_ _ _ _).hom ≫ tensorHom (𝟙 a) (tensorHom (𝟙 a) O) ◁ T.inv ≫ (α_ _ _ _).inv ≫
        (A₃.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (C.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) z.hom)) ▷
          tensorHom (𝟙 a) p' ≫ A₈.hom := by
    rw [tensorId_comp₂, tensorId_comp₂, tensorId_comp₂, reassoc_of% h₁, ← reassoc_of% h₃,
      reassoc_of% h₂', ← h₄, hz]
    bicategory
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom,
    whiskerLeftIso_hom, whiskerRightIso_inv, whiskerLeftIso_inv, PrelaxFunctor.map₂Iso_hom,
    Iso.prod_hom, Iso.refl_hom]
  change _ ≫ _ ≫ _ ≫ (_ ≫ tensorHom₂ (𝟙 (𝟙 a)) (C.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) z.hom)) ▷ _ =
    _ ≫ _ ≫ _ ◁ (_ ≫ tensorHom₂ (𝟙 (𝟙 a)) ((α_ _ _ _).hom ≫ _ ◁ e.inv ≫ (α_ _ _ _).inv ≫
      (C.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) z.hom) ▷ p')) ≫ _
  generalize A₃.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (C.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) z.hom) = Zc at hY hN ⊢
  generalize tensorHom₂ (𝟙 (𝟙 a)) ((α_ _ _ _).hom ≫ tensorHom (𝟙 a) O ◁ e.inv ≫
    (α_ _ _ _).inv ≫ (C.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) z.hom) ▷ p') = Q at hY ⊢
  have hN' : 𝟙 _ ⊗≫ NO.inv ▷ tensorHom (𝟙 a) (tensorHom (𝟙 a) F) ⊗≫
        tensorHom (𝟙 a) (tensorHom (𝟙 a) O) ◁ NF.inv ⊗≫ Zc ▷ swapHead a a Y =
      swapHead a a W ◁ Zc ≫ NO'.inv := by
    rw [Iso.eq_comp_inv]
    calc
      _ = 𝟙 _ ⊗≫ NO.inv ▷ tensorHom (𝟙 a) (tensorHom (𝟙 a) F) ⊗≫
            tensorHom (𝟙 a) (tensorHom (𝟙 a) O) ◁ NF.inv ⊗≫
              (Zc ▷ swapHead a a Y ≫ NO'.hom) := by bicategory
      _ = 𝟙 _ ⊗≫ NO.inv ▷ tensorHom (𝟙 a) (tensorHom (𝟙 a) F) ⊗≫
            tensorHom (𝟙 a) (tensorHom (𝟙 a) O) ◁ (NF.inv ≫ NF.hom) ⊗≫
              NO.hom ▷ tensorHom (𝟙 a) (tensorHom (𝟙 a) F) ⊗≫ swapHead a a W ◁ Zc := by
        rw [hN]; bicategory
      _ = 𝟙 _ ⊗≫ (NO.inv ≫ NO.hom) ▷ tensorHom (𝟙 a) (tensorHom (𝟙 a) F) ⊗≫
            swapHead a a W ◁ Zc := by rw [Iso.inv_hom_id]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  symm
  calc
    _ = 𝟙 _ ⊗≫ NO.hom ▷ tensorHom (𝟙 a) p ▷ tensorHom (𝟙 a) F ⊗≫
          swapHead a a W ◁ (A.hom ▷ tensorHom (𝟙 a) F ≫ A₁.hom ≫ Q) ⊗≫
            swapHead a a W ◁ A₈.inv ⊗≫ NO'.inv ▷ tensorHom (𝟙 a) p' ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ NO.hom ▷ tensorHom (𝟙 a) p ▷ tensorHom (𝟙 a) F ⊗≫
          (swapHead a a W ≫ tensorHom (𝟙 a) (tensorHom (𝟙 a) O)) ◁ T.inv ⊗≫
          swapHead a a W ◁ Zc ▷ tensorHom (𝟙 a) p' ⊗≫
            swapHead a a W ◁ (A₈.hom ≫ A₈.inv) ⊗≫ NO'.inv ▷ tensorHom (𝟙 a) p' ⊗≫ 𝟙 _ := by
      rw [hY]; bicategory
    _ = 𝟙 _ ⊗≫ (NO.hom ▷ (tensorHom (𝟙 a) p ≫ tensorHom (𝟙 a) F) ≫
          (swapHead a a W ≫ tensorHom (𝟙 a) (tensorHom (𝟙 a) O)) ◁ T.inv) ⊗≫
          (swapHead a a W ◁ Zc ≫ NO'.inv) ▷ tensorHom (𝟙 a) p' ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ (tensorHom (𝟙 a) (tensorHom (𝟙 a) O) ≫ swapHead a a X) ◁ T.inv ⊗≫
          (NO.hom ≫ NO.inv) ▷ (tensorHom (𝟙 a) (tensorHom (𝟙 a) F) ≫ tensorHom (𝟙 a) p') ⊗≫
          tensorHom (𝟙 a) (tensorHom (𝟙 a) O) ◁ NF.inv ▷ tensorHom (𝟙 a) p' ⊗≫
            Zc ▷ swapHead a a Y ▷ tensorHom (𝟙 a) p' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, ← hN']; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- A doubly shifted action past a letter, as two exchanges. -/
abbrev shiftTwiceCell (O : W ⟶ X) (p : tensorObj a X ⟶ X) :
    (swapHead a a (tensorObj a W) ≫ tensorHom (𝟙 a) (swapHead a a W)) ≫
        tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) O ≫ p)) ≅
      tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) O)) ≫ shift (shift p) :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (compTensorLeft a _ _ ≪≫
    tensorIso (Iso.refl (𝟙 a)) (shiftCell O p)) ≪≫ shiftCell (tensorHom (𝟙 a) O) (shift p)

/-- A doubly shifted action past a letter splits into the two exchanges and the shifted action. -/
theorem shiftTwiceCell_eq (O : W ⟶ X) (p : tensorObj a X ⟶ X) :
    (shiftTwiceCell O p).hom =
      (α_ _ _ _).hom ≫ swapHead a a (tensorObj a W) ◁
        (tensorHom (𝟙 a) (swapHead a a W) ◁
            (tensorHom₂ (𝟙 (𝟙 a)) (compTensorLeft a (tensorHom (𝟙 a) O) p).inv ≫
              (compTensorLeft a (tensorHom (𝟙 a) (tensorHom (𝟙 a) O))
                (tensorHom (𝟙 a) p)).inv) ≫
          (α_ _ _ _).inv ≫
            (BicatSquare.tensor (BicatSquare.id (𝟙 a))
              (swapHeadNat (𝟙 a) (𝟙 a) O)).inv ▷ _ ≫ (α_ _ _ _).hom) ≫
      (α_ _ _ _).inv ≫
        (swapHeadNat (𝟙 a) (𝟙 a) (tensorHom (𝟙 a) O)).inv ▷ _ ≫ (α_ _ _ _).hom ≫
          tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) O)) ◁
            ((α_ _ _ _).inv ≫ (shiftTwice p).hom) := by
  have h₁ := HomFunctor.compTensorLeft_natural_right a (swapHead a a W)
    (compTensorLeft a (tensorHom (𝟙 a) O) p).inv
  have h₂ := compTensorLeft_assoc a (swapHead a a W) (tensorHom (𝟙 a) (tensorHom (𝟙 a) O))
    (tensorHom (𝟙 a) p)
  have h₃ := HomFunctor.compTensorLeft_natural_left a (swapHeadNat (𝟙 a) (𝟙 a) O).inv
    (tensorHom (𝟙 a) p)
  have h₄ := compTensorLeft_assoc a (tensorHom (𝟙 a) (tensorHom (𝟙 a) O)) (swapHead a a X)
    (tensorHom (𝟙 a) p)
  have hT := congrArg Iso.inv (Iso.ext (tensor_id_hom (a := a) (swapHeadNat (𝟙 a) (𝟙 a) O)) :
    BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapHeadNat (𝟙 a) (𝟙 a) O) =
      compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) (swapHeadNat (𝟙 a) (𝟙 a) O) ≪≫
        (compTensorLeft a _ _).symm)
  simp only [shiftTwiceCell, shiftCell, shiftTwice, Forest.shift]
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapHeadNat (𝟙 a) (𝟙 a) O) = T at hT ⊢
  generalize compTensorLeft a (tensorHom (𝟙 a) O) p = A at h₁ ⊢
  generalize swapHeadNat (𝟙 a) (𝟙 a) O = NO at h₃ hT ⊢
  generalize swapHeadNat (𝟙 a) (𝟙 a) (tensorHom (𝟙 a) O) = NO₁
  generalize compTensorLeft a (swapHead a a W) (tensorHom (𝟙 a) (tensorHom (𝟙 a) O)) = C₁,
    compTensorLeft a (swapHead a a W ≫ tensorHom (𝟙 a) (tensorHom (𝟙 a) O))
      (tensorHom (𝟙 a) p) = C₂,
    compTensorLeft a (tensorHom (𝟙 a) (tensorHom (𝟙 a) O)) (tensorHom (𝟙 a) p) = C₃,
    compTensorLeft a (swapHead a a W)
      (tensorHom (𝟙 a) (tensorHom (𝟙 a) O) ≫ tensorHom (𝟙 a) p) = C₄,
    compTensorLeft a (swapHead a a W) (tensorHom (𝟙 a) (tensorHom (𝟙 a) O ≫ p)) = C₅,
    compTensorLeft a (tensorHom (𝟙 a) (tensorHom (𝟙 a) O)) (swapHead a a X) = C₆,
    compTensorLeft a (tensorHom (𝟙 a) (tensorHom (𝟙 a) O) ≫ swapHead a a X)
      (tensorHom (𝟙 a) p) = C₇,
    compTensorLeft a (swapHead a a X) (tensorHom (𝟙 a) p) = C₈,
    compTensorLeft a (tensorHom (𝟙 a) (tensorHom (𝟙 a) O))
      (swapHead a a X ≫ tensorHom (𝟙 a) p) = C₉ at h₁ h₂ h₃ h₄ hT ⊢
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
    Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc] at hT ⊢
  change _ = _ ≫ tensorHom₂ (𝟙 (𝟙 a)) NO.inv ≫ _ at hT
  have h₂' : C₄.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (α_ _ _ _).inv =
      tensorHom (𝟙 a) (swapHead a a W) ◁ C₃.inv ≫ (α_ _ _ _).inv ≫
        C₁.hom ▷ tensorHom (𝟙 a) (tensorHom (𝟙 a) p) ≫ C₂.hom := by
    refine (Iso.cancel_iso_hom_right _ _ (tensorIso (Iso.refl (𝟙 a)) (α_ _ _ _))).1 ?_
    change (C₄.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (α_ _ _ _).inv) ≫
        tensorHom₂ (𝟙 (𝟙 a)) (α_ _ _ _).hom =
      (_ ◁ C₃.inv ≫ _ ≫ _ ≫ C₂.hom) ≫ tensorHom₂ (𝟙 (𝟙 a)) (α_ _ _ _).hom
    simp only [Category.assoc]
    rw [h₂, ← tensorId_comp₂, Iso.inv_hom_id, HomFunctor.tensorHom₂_id, Category.comp_id,
      Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
  have h₄' : C₇.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (α_ _ _ _).hom =
      C₆.inv ▷ tensorHom (𝟙 a) (tensorHom (𝟙 a) p) ≫ (α_ _ _ _).hom ≫
        tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) O)) ◁ C₈.hom ≫ C₉.hom := by
    rw [← h₄, inv_hom_whiskerRight_assoc]
  have hX : C₅.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (swapHead a a W ◁ A.inv ≫ (α_ _ _ _).inv ≫
        NO.inv ▷ tensorHom (𝟙 a) p ≫ (α_ _ _ _).hom) =
      tensorHom (𝟙 a) (swapHead a a W) ◁ (tensorHom₂ (𝟙 (𝟙 a)) A.inv ≫ C₃.inv) ≫
        (α_ _ _ _).inv ≫ T.inv ▷ tensorHom (𝟙 a) (tensorHom (𝟙 a) p) ≫ (α_ _ _ _).hom ≫
          tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) O)) ◁ C₈.hom ≫ C₉.hom := by
    rw [tensorId_comp₂, tensorId_comp₂, tensorId_comp₂, ← reassoc_of% h₁, reassoc_of% h₂',
      ← reassoc_of% h₃, h₄', hT]
    bicategory
  change _ ≫ _ ◁ (_ ≫ tensorHom₂ (𝟙 (𝟙 a)) (swapHead a a W ◁ A.inv ≫ (α_ _ _ _).inv ≫
    NO.inv ▷ tensorHom (𝟙 a) p ≫ (α_ _ _ _).hom)) ≫ _ = _
  rw [hX]
  calc
    _ = 𝟙 _ ⊗≫ swapHead a a (tensorObj a W) ◁ tensorHom (𝟙 a) (swapHead a a W) ◁
            (tensorHom₂ (𝟙 (𝟙 a)) A.inv ≫ C₃.inv) ⊗≫
          swapHead a a (tensorObj a W) ◁ T.inv ▷ tensorHom (𝟙 a) (tensorHom (𝟙 a) p) ⊗≫
          swapHead a a (tensorObj a W) ◁
            tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) O)) ◁ (C₈.hom) ⊗≫
          swapHead a a (tensorObj a W) ◁ (C₉.hom ≫ C₉.inv) ⊗≫
            NO₁.inv ▷ tensorHom (𝟙 a) (swapHead a a X ≫ tensorHom (𝟙 a) p) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ swapHead a a (tensorObj a W) ◁ tensorHom (𝟙 a) (swapHead a a W) ◁
            (tensorHom₂ (𝟙 (𝟙 a)) A.inv ≫ C₃.inv) ⊗≫
          swapHead a a (tensorObj a W) ◁ T.inv ▷ tensorHom (𝟙 a) (tensorHom (𝟙 a) p) ⊗≫
          ((swapHead a a (tensorObj a W) ≫
            tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) O))) ◁ C₈.hom ≫
            NO₁.inv ▷ tensorHom (𝟙 a) (swapHead a a X ≫ tensorHom (𝟙 a) p)) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- The interchange of a pair past a letter slides to the front. -/
theorem mapStep_pairShiftCarries (k : unit ⟶ tensorObj a a) (O : W ⟶ X)
    (p : tensorObj a X ⟶ X) :
    mapStep (pairShiftCarries k p) (coevHeadNat k O) =
      coevHeadNat k (tensorHom (𝟙 a) O ≫ p) ≪≫
        whiskerRightIso (coevHeadSlide k a W).symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (shiftTwiceCell O p) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (compTensorLeft a _ _) _ := by
  have hs := coevHeadSlide_natural k (𝟙 a) O
  have hG := shiftTwiceCell_eq O p
  have hQ : tensorComp (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) O)) (𝟙 a) (tensorHom (𝟙 a) p) ≪≫
        tensorIso (λ_ (𝟙 a)) (compTensorLeft a (tensorHom (𝟙 a) O) p) =
      compTensorLeft a (tensorHom (𝟙 a) (tensorHom (𝟙 a) O)) (tensorHom (𝟙 a) p) ≪≫
        tensorIso (Iso.refl (𝟙 a)) (compTensorLeft a (tensorHom (𝟙 a) O) p) := by
    simp only [compTensorLeft, Iso.trans_assoc, tensorIso_trans_tensorIso, Iso.trans_refl,
      Iso.refl_trans]
  have hN := tensor_id_hom (a := a) (coevHeadNat k O)
  rw [coevHeadNat_comp, hQ]
  simp only [mapStep, pairShiftCarries, BicatSquare.IsCompatible] at hs ⊢
  generalize shiftTwiceCell O p = G at hG ⊢
  generalize shiftTwice p = S at hG ⊢
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 a)) (coevHeadNat k O) = TN at hs hN ⊢
  generalize BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapHeadNat (𝟙 a) (𝟙 a) O) = T at hs hG ⊢
  generalize swapHeadNat (𝟙 a) (𝟙 a) (tensorHom (𝟙 a) O) = N₁ at hs hG ⊢
  generalize coevHeadSlide k a W = sW, coevHeadSlide k a X = sX at hs ⊢
  generalize coevHeadNat k (tensorHom (𝟙 a) O) = Nc at hs ⊢
  generalize coevHeadNat k p = Np
  generalize coevHeadNat k O = NO at hN ⊢
  generalize compTensorLeft a O (coevHead k X) = C₁,
    compTensorLeft a (coevHead k W) (tensorHom (𝟙 a) (tensorHom (𝟙 a) O)) = C₂,
    compTensorLeft a (tensorHom (𝟙 a) O) p = A,
    compTensorLeft a (tensorHom (𝟙 a) (tensorHom (𝟙 a) O)) (tensorHom (𝟙 a) p) = C₃ at hN hG ⊢
  ext
  simp only [BicatSquare.changeSides, BicatSquare.comp, BicatSquare.paste, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Iso.refl_inv, id_whiskerRight, Category.id_comp, Category.assoc] at hs ⊢
  rw [hG]
  change _ ≫ _ ≫ _ ≫ (_ ≫ tensorHom₂ (𝟙 (𝟙 a)) NO.hom) ▷ _ = _
  have hN' : C₁.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) NO.hom = TN.hom ≫ C₂.hom := by
    rw [hN]; simp
  rw [hN']
  let spW := swapHead a a (tensorObj a W) ≫ tensorHom (𝟙 a) (swapHead a a W)
  let cW := tensorHom (𝟙 a) (coevHead k W)
  let spX := swapHead a a (tensorObj a X) ≫ tensorHom (𝟙 a) (swapHead a a X)
  let sX₁ := tensorHom (𝟙 a) (swapHead a a X)
  let O₃ := tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) O))
  let p₂ := tensorHom (𝟙 a) (tensorHom (𝟙 a) p)
  have hs' : Nc.hom ≫ sW.inv ▷ O₃ =
      tensorHom (𝟙 a) O ◁ sX.inv ⊗≫ TN.hom ▷ spX ⊗≫ cW ◁ N₁.hom ▷ sX₁ ⊗≫
        cW ◁ swapHead a a (tensorObj a W) ◁ T.hom ⊗≫ 𝟙 _ := by
    rw [← cancel_epi (tensorHom (𝟙 a) O ◁ sX.hom), reassoc_of% hs, hom_inv_whiskerRight]
    calc
      _ = 𝟙 _ ⊗≫ TN.hom ▷ spX ⊗≫ cW ◁ N₁.hom ▷ sX₁ ⊗≫
          cW ◁ swapHead a a (tensorObj a W) ◁ T.hom ⊗≫ 𝟙 _ := by
        dsimp [cW, O₃, spX, sX₁]; bicategory
      _ = 𝟙 _ ⊗≫ tensorHom (𝟙 a) O ◁ (sX.hom ≫ sX.inv) ⊗≫ TN.hom ▷ spX ⊗≫ cW ◁ N₁.hom ▷ sX₁ ⊗≫
          cW ◁ swapHead a a (tensorObj a W) ◁ T.hom ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
      _ = _ := by bicategory
  symm
  calc
    _ = 𝟙 _ ⊗≫ tensorHom (𝟙 a) O ◁ Np.hom ⊗≫ Nc.hom ▷ p₂ ⊗≫
          (coevHead k (tensorObj a W) ◁ (C₃.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) A.hom) ≫
            sW.inv ▷ tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) O ≫ p))) ⊗≫
          cW ◁ spW ◁ (tensorHom₂ (𝟙 (𝟙 a)) A.inv ≫ C₃.inv) ⊗≫
          cW ◁ swapHead a a (tensorObj a W) ◁ T.inv ▷ p₂ ⊗≫ cW ◁ N₁.inv ▷ (sX₁ ≫ p₂) ⊗≫
          (cW ≫ O₃) ◁ ((α_ _ _ _).inv ≫ S.hom) ⊗≫ C₂.hom ▷ shift (shift p) := by
      dsimp [cW, O₃, p₂, spW, spX, sX₁]
      bicategory
    _ = 𝟙 _ ⊗≫ tensorHom (𝟙 a) O ◁ Np.hom ⊗≫ (Nc.hom ≫ sW.inv ▷ O₃) ▷ p₂ ⊗≫
          cW ◁ spW ◁ (C₃.hom ≫ (tensorIso (Iso.refl (𝟙 a)) A).hom ≫
            (tensorIso (Iso.refl (𝟙 a)) A).inv ≫ C₃.inv) ⊗≫
          cW ◁ swapHead a a (tensorObj a W) ◁ T.inv ▷ p₂ ⊗≫ cW ◁ N₁.inv ▷ (sX₁ ≫ p₂) ⊗≫
          (cW ≫ O₃) ◁ ((α_ _ _ _).inv ≫ S.hom) ⊗≫ C₂.hom ▷ shift (shift p) := by
      rw [whisker_exchange]; dsimp [cW, O₃, p₂, spW, spX, sX₁]; bicategory
    _ = 𝟙 _ ⊗≫ tensorHom (𝟙 a) O ◁ Np.hom ⊗≫ tensorHom (𝟙 a) O ◁ sX.inv ▷ p₂ ⊗≫
          TN.hom ▷ (spX ≫ p₂) ⊗≫ cW ◁ N₁.hom ▷ (sX₁ ≫ p₂) ⊗≫
          cW ◁ swapHead a a (tensorObj a W) ◁ (T.hom ≫ T.inv) ▷ p₂ ⊗≫ cW ◁ N₁.inv ▷ (sX₁ ≫ p₂) ⊗≫
          (cW ≫ O₃) ◁ ((α_ _ _ _).inv ≫ S.hom) ⊗≫ C₂.hom ▷ shift (shift p) := by
      rw [hs', Iso.hom_inv_id_assoc, Iso.hom_inv_id]; dsimp [cW, O₃, p₂, spW, spX, sX₁]; bicategory
    _ = 𝟙 _ ⊗≫ tensorHom (𝟙 a) O ◁ Np.hom ⊗≫ tensorHom (𝟙 a) O ◁ sX.inv ▷ p₂ ⊗≫
          TN.hom ▷ (spX ≫ p₂) ⊗≫ cW ◁ (N₁.hom ≫ N₁.inv) ▷ (sX₁ ≫ p₂) ⊗≫
          (cW ≫ O₃) ◁ ((α_ _ _ _).inv ≫ S.hom) ⊗≫ C₂.hom ▷ shift (shift p) := by
      rw [Iso.hom_inv_id T]; dsimp [cW, O₃, p₂, spW, spX, sX₁]; bicategory
    _ = 𝟙 _ ⊗≫ tensorHom (𝟙 a) O ◁ Np.hom ⊗≫ tensorHom (𝟙 a) O ◁ sX.inv ▷ p₂ ⊗≫
          (TN.hom ▷ ((swapHead a a (tensorObj a X) ≫ tensorHom (𝟙 a) (swapHead a a X)) ≫ p₂) ≫
            (cW ≫ O₃) ◁ S.hom) ⊗≫ C₂.hom ▷ shift (shift p) := by
      rw [Iso.hom_inv_id]; dsimp [cW, O₃, p₂, spW, spX, sX₁]; bicategory
    _ = _ := by rw [← whisker_exchange]; dsimp [cW, O₃, p₂, spW, spX, sX₁]; bicategory

/-- A carried cell in front of a further letter is the carried cell of the letter. -/
theorem liftCellMap_eq_mapStep {m : tensorObj a a ⟶ a} {i : unit ⟶ a} {q q' : ℕ}
    {L L' : List PUnit.{o + 1}} {x : Fin q} {x' : Fin q'} {cs : NestColouring q L'}
    {cs' : NestColouring q' L} {f : nest (letterObj a) L ⟶ nest (letterObj a) L'}
    {G : slots a q' ⟶ slots a q} (e : Carries (act m q' x') (act m q x) G)
    (s : f ≫ openForest m i q cs ≅ openForest m i q' cs' ≫ G) :
    liftCellMap x e s = (α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorLeft a _ _) _ ≪≫
      (mapStep e s.symm).symm := by
  ext
  simp [liftCellMap, mapStep, tensorIso]

/-- The exchanges of a letter with the two colours of a pair. -/
abbrev exchangePair {m : tensorObj a a ⟶ a} {i : unit ⟶ a} {q : ℕ} {L : List PUnit.{o + 1}}
    {x c d : Fin q} (pc : Carries (shift (act m q x)) (act m q x) (act m q c))
    (pd : Carries (shift (act m q x)) (act m q x) (act m q d)) (cs : NestColouring q L) :
    swapPair a a a (nest (letterObj a) L) ≫
        openForest m i q (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: L) (c, d, x, cs) ≅
      openForest m i q (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: L) (x, c, d, cs) :=
  α_ _ _ _ ≪≫
    whiskerLeftIso (swapHead a a (tensorObj a (nest (letterObj a) L)))
      (liftCell c (exchangeCell (i := i) pd cs) (L := PUnit.unit :: PUnit.unit :: L)
        (L' := PUnit.unit :: PUnit.unit :: L) (cs := (d, x, cs)) (cs' := (x, d, cs))) ≪≫
    exchangeCell (i := i) pc (L := PUnit.unit :: L) (d, cs)

/-- **A pair at the head past a further letter** is the pair put in before the letter, slid past
it, and the exchanges of the letter with the two colours of the pair. -/
theorem liftCellMap_pairCell {m : tensorObj a a ⟶ a} {i : unit ⟶ a} {q : ℕ}
    {L : List PUnit.{o + 1}} (k : unit ⟶ tensorObj a a) {x c d : Fin q}
    (pc : Carries (shift (act m q x)) (act m q x) (act m q c))
    (pd : Carries (shift (act m q x)) (act m q x) (act m q d)) (cs : NestColouring q L) :
    liftCellMap (L := L) (L' := PUnit.unit :: PUnit.unit :: L) (cs := (c, d, cs)) (cs' := cs) x
        (pairCarriesOf k pc pd) (pairCell (i := i) k c d cs) =
      whiskerLeftIso _ (exchangePair pc pd cs).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (coevHeadSlide k a (nest (letterObj a) L)) _ ≪≫
        pairCell k c d (L := PUnit.unit :: L) (x, cs) := by
  let O := openForest m i q cs
  let g := coevHead k (nest (letterObj a) L)
  let zD₁ : (g ≫ tensorHom (𝟙 a) (tensorHom (𝟙 a) O)) ≫ tensorHom (𝟙 a) (act m q d) ≅
      g ≫ tensorHom (𝟙 a) (tensorHom (𝟙 a) O ≫ act m q d) :=
    α_ _ _ _ ≪≫ whiskerLeftIso g (compTensorLeft a (tensorHom (𝟙 a) O) (act m q d) ≪≫
      tensorIso (Iso.refl (𝟙 a)) (Iso.refl _))
  let zD₂ : (g ≫ tensorHom (𝟙 a) (tensorHom (𝟙 a) O ≫ act m q d)) ≫ act m q c ≅
      g ≫ tensorHom (𝟙 a) (tensorHom (𝟙 a) O ≫ act m q d) ≫ act m q c :=
    α_ _ _ _ ≪≫ whiskerLeftIso g (Iso.refl _)
  have hz : (pairCell (i := i) k c d cs).symm =
      (α_ _ _ _).symm ≪≫
        whiskerRightIso (coevHeadNat k O) (tensorHom (𝟙 a) (act m q d) ≫ act m q c) ≪≫
          ((α_ _ _ _).symm ≪≫ whiskerRightIso zD₁ (act m q c) ≪≫ zD₂) := by
    simp only [pairCell, zD₁, zD₂, g, O, tensorIso_refl, Iso.trans_refl]
    generalize compTensorLeft a (tensorHom (𝟙 a) (openForest m i q cs)) (act m q d) = C
    generalize coevHeadNat k (openForest m i q cs) = N
    ext
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom]
    bicategory
  have hA := compTensorLeft_assoc a (swapHead a a (nest (letterObj a) L))
    (tensorHom (𝟙 a) (tensorHom (𝟙 a) O ≫ act m q x)) (act m q d)
  have hB := HomFunctor.compTensorLeft_natural_left a (shiftCell O (act m q x)).hom (act m q d)
  rw [liftCellMap_eq_mapStep, hz]
  simp only [pairCarriesOf]
  rw [mapStep_comp, mapStep_comp, mapStep_pairShiftCarries]
  simp only [zD₁, zD₂]
  rw [mapStep_whiskerLeft, mapStep_whiskerLeft, mapStep_shift]
  simp only [exchangePair, liftCell, exchangeCell_eq, pairCell, shiftTwiceCell, g, O]
  generalize shiftCell (openForest m i q cs) (act m q x) = S₀ at hB ⊢
  generalize shiftCell (tensorHom (𝟙 a) (openForest m i q cs)) (shift (act m q x)) = S₁
  generalize shiftCell (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q d) (act m q x) = S₂
  generalize mapStep pd (Iso.refl (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q d)) = Md
  generalize mapStep pc (Iso.refl
    (tensorHom (𝟙 a) (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q d) ≫ act m q c)) = Mc
  simp only [O] at hA hB
  generalize compTensorLeft a (swapHead a a (nest (letterObj a) L))
      (tensorHom (𝟙 a) (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q x)) = C₀,
    compTensorLeft a (tensorHom (𝟙 a) (tensorHom (𝟙 a) (openForest m i q cs)) ≫
      shift (act m q x)) (act m q d) = Cy,
    compTensorLeft a (tensorHom (𝟙 a) (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q x))
      (act m q d) = Cd,
    compTensorLeft a (swapHead a a (nest (letterObj a) L) ≫
      tensorHom (𝟙 a) (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q x)) (act m q d) = Cz,
    compTensorLeft a (swapHead a a (nest (letterObj a) L))
      (tensorHom (𝟙 a) (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q x) ≫ act m q d) = Ce
    at hA hB ⊢
  generalize compTensorLeft a (coevHead k (nest (letterObj a) L))
      (tensorHom (𝟙 a) (tensorHom (𝟙 a) (openForest m i q cs))) = C₁,
    compTensorLeft a (coevHead k (nest (letterObj a) L))
      (tensorHom (𝟙 a) (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q d)) = C₂
  generalize compTensorLeft a (coevHead k (nest (letterObj a) L))
      (openForest m i q (L := PUnit.unit :: PUnit.unit :: L) (c, d, cs)) = C₃
  generalize coevHeadNat k (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q x) = N
  generalize coevHeadSlide k a (nest (letterObj a) L) = sl
  have hA' : Ce.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (α_ _ _ _).inv =
      tensorHom (𝟙 a) (swapHead a a (nest (letterObj a) L)) ◁ Cd.inv ≫ (α_ _ _ _).inv ≫
        C₀.hom ▷ tensorHom (𝟙 a) (act m q d) ≫ Cz.hom := by
    refine (Iso.cancel_iso_hom_right _ _ (tensorIso (Iso.refl (𝟙 a)) (α_ _ _ _))).1 ?_
    change (Ce.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (α_ _ _ _).inv) ≫
        tensorHom₂ (𝟙 (𝟙 a)) (α_ _ _ _).hom =
      (_ ◁ Cd.inv ≫ _ ≫ _ ≫ Cz.hom) ≫ tensorHom₂ (𝟙 (𝟙 a)) (α_ _ _ _).hom
    simp only [Category.assoc]
    rw [hA, ← tensorId_comp₂, Iso.inv_hom_id, HomFunctor.tensorHom₂_id, Category.comp_id,
      Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
  have hK : Ce ≪≫ tensorIso (Iso.refl (𝟙 a))
        ((α_ _ _ _).symm ≪≫ whiskerRightIso S₀ (act m q d) ≪≫ Md) =
      whiskerLeftIso _ Cd.symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (C₀ ≪≫ tensorIso (Iso.refl (𝟙 a)) S₀) _ ≪≫ Cy ≪≫
          tensorIso (Iso.refl (𝟙 a)) Md := by
    ext
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, comp_whiskerRight, Category.assoc]
    change _ ≫ tensorHom₂ (𝟙 (𝟙 a)) ((α_ _ _ _).inv ≫ S₀.hom ▷ act m q d ≫ Md.hom) =
      _ ≫ _ ≫ _ ≫ tensorHom₂ (𝟙 (𝟙 a)) S₀.hom ▷ _ ≫ _ ≫ tensorHom₂ (𝟙 (𝟙 a)) Md.hom
    rw [tensorId_comp₂, tensorId_comp₂, reassoc_of% hA', ← reassoc_of% hB]
  rw [hK]
  generalize tensorIso (Iso.refl (𝟙 a)) S₀ = T₀, tensorIso (Iso.refl (𝟙 a)) Md = TM
  ext
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  let cW := tensorHom (𝟙 a) (coevHead k (nest (letterObj a) L))
  let sW := swapHead a a (tensorObj a (nest (letterObj a) L))
  let d₁ := tensorHom (𝟙 a) (act m q d)
  let O₂ := tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) (openForest m i q cs) ≫ act m q x))
  let spW := swapPair a a a (nest (letterObj a) L)
  let head : tensorHom (𝟙 a) (coevHead k (nest (letterObj a) L)) ≫
      openForest m i q (L := PUnit.unit :: PUnit.unit :: PUnit.unit :: L) (x, c, d, cs) ⟶
        (cW ≫ sW) ≫ tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) (openForest m i q cs)) ≫
          shift (act m q x)) ≫ d₁ ≫ act m q c :=
    𝟙 _ ⊗≫ cW ◁ Mc.inv ⊗≫ cW ◁ S₂.inv ▷ act m q c ⊗≫ cW ◁ sW ◁ TM.inv ▷ act m q c ⊗≫
      cW ◁ sW ◁ Cy.inv ▷ act m q c ⊗≫ 𝟙 _
  calc
    _ = 𝟙 _ ⊗≫ (C₃.hom ≫ C₃.inv) ▷ act m q x ⊗≫ cW ◁ Mc.inv ⊗≫
          (C₂.hom ≫ C₂.inv) ▷ shift (act m q x) ▷ act m q c ⊗≫ cW ◁ S₂.inv ▷ act m q c ⊗≫
          cW ◁ sW ◁ TM.inv ▷ act m q c ⊗≫ cW ◁ sW ◁ Cy.inv ▷ act m q c ⊗≫
          cW ◁ S₁.hom ▷ (d₁ ≫ act m q c) ⊗≫
          (C₁.hom ≫ C₁.inv) ▷ shift (shift (act m q x)) ▷ (d₁ ≫ act m q c) ⊗≫
          cW ◁ S₁.inv ▷ (d₁ ≫ act m q c) ⊗≫
          cW ◁ sW ◁ (T₀.inv ≫ C₀.inv) ▷ (d₁ ≫ act m q c) ⊗≫
          sl.hom ▷ O₂ ▷ (d₁ ≫ act m q c) ⊗≫ N.inv ▷ (d₁ ≫ act m q c) ⊗≫ 𝟙 _ := by
      dsimp [cW, sW, d₁, O₂]; bicategory
    _ = head ⊗≫ cW ◁ (S₁.hom ≫ S₁.inv) ▷ (d₁ ≫ act m q c) ⊗≫
          cW ◁ sW ◁ (T₀.inv ≫ C₀.inv) ▷ (d₁ ≫ act m q c) ⊗≫
          sl.hom ▷ O₂ ▷ (d₁ ≫ act m q c) ⊗≫ N.inv ▷ (d₁ ≫ act m q c) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, Iso.hom_inv_id, Iso.hom_inv_id]
      dsimp [head, cW, sW, d₁, O₂]; bicategory
    _ = head ⊗≫ cW ◁ sW ◁ (T₀.inv ≫ C₀.inv) ▷ (d₁ ≫ act m q c) ⊗≫
          sl.hom ▷ (O₂ ≫ d₁) ▷ act m q c ⊗≫
          coevHead k (tensorObj a (nest (letterObj a) L)) ◁ (Cd.hom ≫ Cd.inv) ▷ act m q c ⊗≫
          N.inv ▷ (d₁ ≫ act m q c) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, Iso.hom_inv_id]; dsimp [head, cW, sW, d₁, O₂]; bicategory
    _ = head ⊗≫ cW ◁ sW ◁ (T₀.inv ≫ C₀.inv) ▷ (d₁ ≫ act m q c) ⊗≫
          (sl.hom ▷ (O₂ ≫ d₁) ≫ coevHead k (tensorObj a (nest (letterObj a) L)) ◁ Cd.hom) ▷
            act m q c ⊗≫
          coevHead k (tensorObj a (nest (letterObj a) L)) ◁ Cd.inv ▷ act m q c ⊗≫
          N.inv ▷ (d₁ ≫ act m q c) ⊗≫ 𝟙 _ := by
      dsimp [head, cW, sW, d₁, O₂]; bicategory
    _ = _ := by
      rw [← whisker_exchange]; dsimp [head, cW, sW, d₁, O₂]; bicategory

end BordismPresentation.Push.Forest
