/-
A cup slid past a rebracketing of the factors in front of it.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CupPantsPass
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.PairSquare

/-!
# A cup and a rebracketing in either order

A cup behind a product of two factors is, by the square of the associator, a cup behind the two
factors, and also, moved to the head, a cup carried along the associator and moved back past both.
These agree: they are structural once the cup is, and both are natural in it.

## Main results

* `Push.Forest.cupAssocSlide_eq`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicategoricalCoherence BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a b b' c : M}

/-- A cup moved behind two factors. -/
def cupMovedPair (i : unit ⟶ a) (b b' c : M) :
    cupHead i (tensorObj b (tensorObj b' c)) ≫ swapPair a b b' c ≅
      tensorHom (𝟙 b) (tensorHom (𝟙 b') (cupHead i c)) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (cupMoved i b (tensorObj b' c)) _ ≪≫
    compTensorLeft b _ _ ≪≫ tensorIso (Iso.refl _) (cupMoved i b' c)

/-- A cup behind a product, moved to the head, carried along the associator and moved back. -/
def cupAssocSlide (i : unit ⟶ a) (b b' c : M) :
    tensorHom (𝟙 (tensorObj b b')) (cupHead i c) ≫ (associator b b' (tensorObj a c)).hom ≅
      (associator b b' c).hom ≫ tensorHom (𝟙 b) (tensorHom (𝟙 b') (cupHead i c)) :=
  whiskerRightIso (cupMoved i (tensorObj b b') c).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (swapPairForward a b b' c).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (cupHeadNat i (associator b b' c).hom).symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (cupMovedPair i b b' c)

/-- The square of the associator at a cup. -/
def cupAssocSquare (i : unit ⟶ a) (b b' c : M) :
    tensorHom (𝟙 (tensorObj b b')) (cupHead i c) ≫ (associator b b' (tensorObj a c)).hom ≅
      (associator b b' c).hom ≫ tensorHom (𝟙 b) (tensorHom (𝟙 b') (cupHead i c)) :=
  whiskerRightIso (tensorIso (tensorId b b').symm (Iso.refl _)) _ ≪≫
    associatorNat (𝟙 b) (𝟙 b') (cupHead i c)

section Natural

variable {a₁ b₁ b₁' X Y : M} {i : unit ⟶ a} {i₁ : unit ⟶ a₁} {g : a ⟶ a₁} (f : b ⟶ b₁)
  (f' : b' ⟶ b₁') (sI : BicatSquare i i₁ (𝟙 (unit : M)) g)

/-- A cup moved behind two factors is natural. -/
theorem cupMovedPair_natural (F : X ⟶ Y) :
    IsCompatible
      (BicatSquare.paste (cupNat sI (tensorHom f (tensorHom f' F)))
        (BicatSquare.paste (swapHeadNat g f (tensorHom f' F))
          (BicatSquare.tensor (BicatSquare.id f) (swapHeadNat g f' F))))
      (BicatSquare.tensor (BicatSquare.id f) (BicatSquare.tensor (BicatSquare.id f') (cupNat sI F)))
      (cupMovedPair i b b' X) (cupMovedPair i₁ b₁ b₁' Y) :=
  (isCompatible_paste_assoc _ _ _).symm.trans
    (((cupMoved_natural sI f (tensorHom f' F)).pasteRight _).trans
      ((isCompatible_compTensorLeft f _ _).trans
        ((isCompatible_refl (BicatSquare.id f)).tensor (cupMoved_natural sI f' F))))

/-- The exchange with a product, along its bracketings, is natural. -/
theorem swapPairForward_natural (g : a ⟶ a₁) (F : X ⟶ Y) :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id g) (associatorNat f f' F))
        (BicatSquare.paste (swapHeadNat g f (tensorHom f' F))
          (BicatSquare.tensor (BicatSquare.id f) (swapHeadNat g f' F))))
      (BicatSquare.paste (swapHeadNat g (tensorHom f f') F)
        (associatorNat f f' (tensorHom g F)))
      (swapPairForward a b b' X) (swapPairForward a₁ b₁ b₁' Y) := by
  dsimp only [swapPairForward]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact blockExchange_natural _ _ _ _
      | exact (isCompatible_paste_mate_tensorLeft g (associatorNat f f' F)).symm
      | exact isCompatible_id_paste _
      | apply IsCompatible.trans
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm

/-- The slide of a cup past a rebracketing is natural. -/
theorem cupAssocSlide_natural (F : X ⟶ Y) :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (tensorHom f f')) (cupNat sI F))
        (associatorNat f f' (tensorHom g F)))
      (BicatSquare.paste (associatorNat f f' F)
        (BicatSquare.tensor (BicatSquare.id f)
          (BicatSquare.tensor (BicatSquare.id f') (cupNat sI F))))
      (cupAssocSlide i b b' X) (cupAssocSlide i₁ b₁ b₁' Y) := by
  dsimp only [cupAssocSlide]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact cupMovedPair_natural f f' sI F
      | exact (cupMoved_natural sI _ _).symm
      | exact (swapPairForward_natural f f' g F).symm
      | exact (isCompatible_cupNat sI (associatorNat f f' F)).symm
      | apply IsCompatible.trans
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm

/-- The square of the associator at a cup is natural. -/
theorem cupAssocSquare_natural (F : X ⟶ Y) :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (tensorHom f f')) (cupNat sI F))
        (associatorNat f f' (tensorHom g F)))
      (BicatSquare.paste (associatorNat f f' F)
        (BicatSquare.tensor (BicatSquare.id f)
          (BicatSquare.tensor (BicatSquare.id f') (cupNat sI F))))
      (cupAssocSquare i b b' X) (cupAssocSquare i₁ b₁ b₁' Y) :=
  (((isCompatible_tensor_id f f').symm.tensor (isCompatible_refl _)).pasteRight _).trans
    (isCompatible_associatorNat_squares (BicatSquare.id f) (BicatSquare.id f') (cupNat sI F))

end Natural

/-- With the cup of the unit the two agree, as structural cells do. -/
theorem cupAssocSlide_unit (b b' c : M) :
    cupAssocSlide (𝟙 (unit : M)) b b' c = cupAssocSquare (𝟙 (unit : M)) b b' c := by
  let l := CobordismLow.Named.letter fun o : Option Bool => o.elim c fun t => cond t b b'
  exact Iso.ext (Eq.mp (by rfl) (CobordismLow.Named.val_hom_eq
    (cupAssocSlide (𝟙 unit) (l (some true)) (l (some false)) (l none))
    (cupAssocSquare (𝟙 unit) (l (some true)) (l (some false)) (l none))))

/-- **A cup slid past a rebracketing is carried by the square of the associator.** -/
theorem cupAssocSlide_eq (i : unit ⟶ a) (b b' c : M) :
    cupAssocSlide i b b' c = cupAssocSquare i b b' c := by
  let sI : BicatSquare (𝟙 (unit : M)) i (𝟙 (unit : M)) i := Iso.refl _
  have h := cupAssocSlide_natural (𝟙 b) (𝟙 b') sI (𝟙 c)
  rw [cupAssocSlide_unit] at h
  exact isCompatible_eq_snd (tensorIso (tensorId b b') (Iso.refl _) ≪≫ tensorId _ c) h
    (cupAssocSquare_natural (𝟙 b) (𝟙 b') sI (𝟙 c))

end BordismPresentation.Push.Forest
