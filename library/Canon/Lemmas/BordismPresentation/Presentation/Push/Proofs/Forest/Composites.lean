/-
The squares of carrying at composites.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Respects
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Heads
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Laws

/-!
# Squares at composites

A composite of carrying 1-morphisms behind a further factor, behind the pants and behind a cup
gives the composite of the squares.

## Main results

* `Push.Forest.Carries.comp_shift`, `Push.Forest.tensor_carriesComp`.
* `Push.Forest.pantsHeadNat_comp`, `Push.Forest.respects_pantsHeadNat_comp`,
  `Push.Forest.cupHeadNat_comp`.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X Y Z : M}
  {p : tensorObj a X ⟶ X} {p' : tensorObj a Y ⟶ Y} {p'' : tensorObj a Z ⟶ Z}
  {F : X ⟶ Y} {G : Y ⟶ Z}

/-- Composites of tensored cells are tensored composites. -/
theorem tensorIso_trans_tensorIso {x x' y y' : M} {f f' f'' : x ⟶ x'} {g g' g'' : y ⟶ y'}
    (s : f ≅ f') (s' : f' ≅ f'') (t : g ≅ g') (t' : g' ≅ g'') :
    tensorIso s t ≪≫ tensorIso s' t' = tensorIso (s ≪≫ s') (t ≪≫ t') := by
  ext
  exact (HomFunctor.tensorHom₂_comp _ _ _ _).symm

omit [SymmetricMonoidalBicategory M] in
/-- An identity square composed with itself. -/
theorem id_eq_changeSides_comp (x : M) :
    BicatSquare.id (𝟙 x) =
      BicatSquare.changeSides (λ_ (𝟙 x)) (λ_ (𝟙 x))
        (BicatSquare.comp (BicatSquare.id (𝟙 x)) (BicatSquare.id (𝟙 x))) := by
  rw [BicatSquare.id_comp]
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]; bicategory

/-- A composite shifted is the composite of the shifted squares. -/
theorem Carries.comp_shift (e : Carries p p' F) (e' : Carries p' p'' G) :
    (e.comp e').shift =
      BicatSquare.changeSides (compTensorLeftTwice a a F G) (compTensorLeft a F G)
        (BicatSquare.comp e.shift e'.shift) := by
  have h := (respects_compTensorLeft e e').changeSides_eq
  rw [← h, BicatSquare.changeSides_changeSides, Iso.refl_trans]

/-- A composite behind a factor is the composite of the squares behind it. -/
theorem tensor_carriesComp (e : Carries p p' F) (e' : Carries p' p'' G) :
    BicatSquare.tensor (BicatSquare.id (𝟙 a)) (e.comp e') =
      BicatSquare.changeSides (compTensorLeftTwice a a F G) (compTensorLeft a F G)
        (BicatSquare.comp (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e)
          (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e')) := by
  conv_lhs => rw [id_eq_changeSides_comp a]
  simp only [Carries.comp, compTensorLeftTwice]
  rw [BicatSquare.tensor_changeSides, BicatSquare.tensor_comp,
    BicatSquare.changeSides_changeSides]
  congr 1
  rw [Iso.trans_assoc, tensorIso_trans_tensorIso]
  simp

variable {b : M} (m : tensorObj a a ⟶ b) (i : unit ⟶ a)

/-- The square of identities on a 1-morphism composed with itself. -/
theorem idSquare_comp :
    (whiskerRightIso (tensorId a a) m ≪≫ λ_ m ≪≫ (ρ_ m).symm :
        BicatSquare m m (tensorHom (𝟙 a) (𝟙 a)) (𝟙 b)) =
      BicatSquare.changeSides
        (tensorComp (𝟙 a) (𝟙 a) (𝟙 a) (𝟙 a) ≪≫ tensorIso (λ_ (𝟙 a)) (λ_ (𝟙 a))) (λ_ (𝟙 b))
        (BicatSquare.comp (whiskerRightIso (tensorId a a) m ≪≫ λ_ m ≪≫ (ρ_ m).symm)
          (whiskerRightIso (tensorId a a) m ≪≫ λ_ m ≪≫ (ρ_ m).symm)) := by
  refine BicatSquare.eq_changeSides ?_
  have hl : tensor.map₂ ((ρ_ (𝟙 a)).hom ×ₘ (ρ_ (𝟙 a)).hom) =
      (tensor.mapComp (𝟙 a ×ₘ 𝟙 a) (𝟙 a ×ₘ 𝟙 a)).hom ≫
        (tensor.mapId (a, a)).hom ▷ (tensorHom (𝟙 a) (𝟙 a)) ≫ (λ_ _).hom := by
    rw [← unitors_equal]
    exact tensor.map₂_left_unitor (𝟙 a ×ₘ 𝟙 a)
  simp [tensorIso, tensorComp, tensorId, whiskerLeftIso, whiskerRightIso, BicatSquare.comp, hl]
  rw [← whiskerLeft_comp_assoc, whisker_exchange_assoc]
  simp

variable (m : tensorObj a a ⟶ a)

/-- The square of the pants at a composite. -/
theorem pantsHeadNat_comp :
    pantsHeadNat m (F ≫ G) =
      BicatSquare.changeSides (compTensorLeftTwice a a F G) (compTensorLeft a F G)
        (BicatSquare.comp (pantsHeadNat m F) (pantsHeadNat m G)) := by
  have e₁ : associatorInvNat (𝟙 a) (𝟙 a) (F ≫ G) =
      BicatSquare.changeSides (compTensorLeftTwice a a F G)
        (tensorComp (tensorHom (𝟙 a) (𝟙 a)) F (tensorHom (𝟙 a) (𝟙 a)) G ≪≫
          tensorIso (tensorComp (𝟙 a) (𝟙 a) (𝟙 a) (𝟙 a) ≪≫ tensorIso (λ_ (𝟙 a)) (λ_ (𝟙 a)))
            (Iso.refl _))
        ((associatorInvNat (𝟙 a) (𝟙 a) F).comp (associatorInvNat (𝟙 a) (𝟙 a) G)) := by
    rw [BicatSquare.eq_changeSides (p := tensorIso (λ_ (𝟙 a)) (tensorIso (λ_ (𝟙 a)) (Iso.refl _)))
        (q := tensorIso (tensorIso (λ_ (𝟙 a)) (λ_ (𝟙 a))) (Iso.refl _))
        (associatorInvNat_natural (λ_ (𝟙 a)).hom (λ_ (𝟙 a)).hom (𝟙 (F ≫ G))),
      SwapWord.associatorInvNat_comp, BicatSquare.changeSides_changeSides]
    congr 1
    · simp only [compTensorLeftTwice, compTensorLeft, Iso.trans_assoc, tensorIso_trans_tensorIso,
        Iso.refl_trans, Iso.trans_refl]
    · simp only [Iso.trans_assoc, tensorIso_trans_tensorIso, Iso.trans_refl]
  have e₂ : BicatSquare.tensor
      (whiskerRightIso (tensorId a a) m ≪≫ λ_ m ≪≫ (ρ_ m).symm : BicatSquare m m _ (𝟙 a))
      (BicatSquare.id (F ≫ G)) =
      BicatSquare.changeSides
        (tensorComp (tensorHom (𝟙 a) (𝟙 a)) F (tensorHom (𝟙 a) (𝟙 a)) G ≪≫
          tensorIso (tensorComp (𝟙 a) (𝟙 a) (𝟙 a) (𝟙 a) ≪≫ tensorIso (λ_ (𝟙 a)) (λ_ (𝟙 a)))
            (Iso.refl _))
        (compTensorLeft a F G)
        ((BicatSquare.tensor
            (whiskerRightIso (tensorId a a) m ≪≫ λ_ m ≪≫ (ρ_ m).symm : BicatSquare m m _ (𝟙 a))
            (BicatSquare.id F)).comp
          (BicatSquare.tensor
            (whiskerRightIso (tensorId a a) m ≪≫ λ_ m ≪≫ (ρ_ m).symm : BicatSquare m m _ (𝟙 a))
            (BicatSquare.id G))) := by
    conv_lhs => rw [idSquare_comp m]
    rw [← BicatSquare.id_comp F G,
      ← BicatSquare.changeSides_refl (BicatSquare.comp (BicatSquare.id F) (BicatSquare.id G)),
      BicatSquare.tensor_changeSides, BicatSquare.tensor_comp,
      BicatSquare.changeSides_changeSides]
  simp only [pantsHeadNat]
  rw [e₁, e₂, BicatSquare.paste_changeSides, BicatSquare.comp_paste]

/-- The square of the pants at a composite respects the squares at its two parts. -/
theorem respects_pantsHeadNat_comp (F : X ⟶ Y) (G : Y ⟶ Z) :
    Respects (compTensorLeft a F G) (Carries.comp (pantsHeadNat m F) (pantsHeadNat m G))
      (pantsHeadNat m (F ≫ G)) := by
  rw [pantsHeadNat_comp m]
  refine BicatSquare.IsNatural.changeSides
    (BicatSquare.isNatural_refl ((pantsHeadNat m F).comp (pantsHeadNat m G))) ?_ ?_
  · simp [compTensorLeftTwice]
  · simp

/-- The square of the cup at a composite. -/
theorem cupHeadNat_comp :
    cupHeadNat i (F ≫ G) =
      BicatSquare.changeSides (Iso.refl _) (compTensorLeft a F G)
        (BicatSquare.comp (cupHeadNat i F) (cupHeadNat i G)) := by
  have hi : BicatSquare.idSides i =
      BicatSquare.changeSides (λ_ (𝟙 unit)) (λ_ (𝟙 a))
        (BicatSquare.comp (BicatSquare.idSides i) (BicatSquare.idSides i)) := by
    ext; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory
  have e₂ : elbowExchangeSquare i (F ≫ G) =
      BicatSquare.changeSides (compTensorLeft unit F G) (compTensorLeft a F G)
        (BicatSquare.comp (elbowExchangeSquare i F) (elbowExchangeSquare i G)) := by
    simp only [elbowExchangeSquare]
    conv_lhs => rw [hi]
    rw [← BicatSquare.id_comp F G,
      ← BicatSquare.changeSides_refl (BicatSquare.comp (BicatSquare.id F) (BicatSquare.id G)),
      BicatSquare.tensor_changeSides, BicatSquare.tensor_comp,
      BicatSquare.changeSides_changeSides]
  simp only [cupHeadNat]
  rw [e₂, SymmetricMonoidalBicategory.isTransformation.leftUnitorNat_comp',
    BicatSquare.mate_changeSides,
    BicatSquare.mate_comp, BicatSquare.paste_changeSides, BicatSquare.comp_paste]

end BordismPresentation.Push.Forest
