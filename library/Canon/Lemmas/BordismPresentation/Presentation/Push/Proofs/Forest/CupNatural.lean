/-
The slide past the cup is natural.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PantsNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeCubes

/-!
# The cup respects shifted actions

The slide past the cup at the head is natural in what follows it.

## Main results

* `Push.Forest.cupSlide_natural`, `Push.Forest.respects_cupHeadNat`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicategoricalCoherence BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X Y : M}
  (i : unit ⟶ a) (F : X ⟶ Y)

/-- The slide past the cup as a pasting of an inserted unit and the square of the exchange. -/
theorem cupSlide_eq :
    cupSlide i X =
      Iso.refl _ ≪⊗≫
        whiskerRightIso (leftUnitorInvSwapHead a X).symm (tensorHom i (𝟙 (tensorObj a X))) ≪⊗≫
        whiskerLeftIso (tensorHom (𝟙 a) (leftUnitor X).inv)
          (whiskerLeftIso _ (tensorIso (Iso.refl i) (tensorId a X).symm) ≪≫
            (swapHeadNat (𝟙 a) i (𝟙 X)).symm) ≪⊗≫
        whiskerRightIso (compTensorLeft a (leftUnitor X).inv (tensorHom i (𝟙 X)))
          (swapHead a a X) := by
  ext
  simp only [cupSlide, swapElbowSquare]
  generalize swapHeadNat (𝟙 a) i (𝟙 X) = N
  generalize tensorIso (Iso.refl i) (tensorId a X).symm = T
  generalize compTensorLeft a (leftUnitor X).inv (tensorHom i (𝟙 X)) = C
  generalize leftUnitorInvSwapHead a X = U
  dsimp [bicategoricalIsoComp, BicategoricalCoherence.iso, whiskerLeftIso, whiskerRightIso]
  bicategory

/-- The slide past the cup is natural in what follows it. -/
theorem cupSlide_natural :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.id (tensorHom (𝟙 a) F)) (cupHeadNat i (tensorHom (𝟙 a) F)))
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (cupHeadNat i F))
        (swapHeadNat (𝟙 a) (𝟙 a) F))
      (cupSlide i X) (cupSlide i Y) := by
  rw [cupSlide_eq, cupSlide_eq]
  dsimp only [cupHeadNat, elbowExchangeSquare, bicategoricalIsoComp, bicategoricalIso]
  simp only [assoc_iso, assoc'_iso, refl_iso, BicategoricalCoherence.whiskerRight_iso, left_iso]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact isCompatible_compTensorLeft _ _ _
      | exact (leftUnitorInvSwapHead_natural _ _).symm
      | apply IsCompatible.trans
      | exact isCompatible_refl _
      | exact isCompatible_id_paste _
      | exact (isCompatible_id_paste _).symm
      | exact (isCompatible_tensor_id _ _).symm
      | apply IsCompatible.tensor
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm
    | exact (isCompatible_swapHeadNat_squares _ _ _).symm

/-- The square of the cup at the head commutes with squares behind it. -/
theorem isCompatible_cupHeadNat_squares {c c' d d' : M} {u : c ⟶ d} {v : c' ⟶ d'} {f : c ⟶ c'}
    {g : d ⟶ d'} (s : BicatSquare u v f g) :
    IsCompatible (BicatSquare.paste s (cupHeadNat i g))
      (BicatSquare.paste (cupHeadNat i f) (BicatSquare.tensor (BicatSquare.id (𝟙 a)) s))
      (cupHeadNat i u) (cupHeadNat i v) := by
  have hi : IsCompatible
      (BicatSquare.paste (BicatSquare.id (𝟙 (unit : M))) (BicatSquare.idSides i))
      (BicatSquare.paste (BicatSquare.idSides i) (BicatSquare.id (𝟙 a)))
      (BicatSquare.idSides i) (BicatSquare.idSides i) := by
    simp only [IsCompatible]; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory
  have hu : IsCompatible (BicatSquare.paste s (BicatSquare.id g))
      (BicatSquare.paste (BicatSquare.id f) s) (BicatSquare.id u) (BicatSquare.id v) := by
    simp only [IsCompatible]; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory
  have hT := (isCompatible_tensor_paste _ _ _ _).symm.trans
    ((hi.tensor hu).trans (isCompatible_tensor_paste _ _ _ _))
  have hL := isCompatible_leftUnitorNat_mate_squares s
  exact (isCompatible_paste_assoc _ _ _).symm.trans ((hL.pasteRight _).trans
    ((isCompatible_paste_assoc _ _ _).trans ((hT.pasteLeft _).trans
      (isCompatible_paste_assoc _ _ _).symm)))

variable {p : tensorObj a X ⟶ X} {p' : tensorObj a Y ⟶ Y} {F}

/-- The square of the cup respects the shifted action. -/
theorem respects_cupHeadNat (e : Carries p p' F) :
    Respects
      (show F ≫ cupHead i Y ≅ cupHead i X ≫ tensorHom (𝟙 a) F from cupHeadNat i F)
      (e.comp (cupCarries i p')) ((cupCarries i p).comp e.shift) := by
  have h₁ : BicatSquare.IsNatural
      (BicatSquare.comp (BicatSquare.id (tensorHom (𝟙 a) F))
        (Iso.symm (cupSlide i Y) :
          BicatSquare (𝟙 (tensorObj a Y)) (swapHead a a Y) (tensorHom (𝟙 a) (cupHead i Y))
            (cupHead i (tensorObj a Y))))
      (BicatSquare.comp
        (Iso.symm (cupSlide i X) :
          BicatSquare (𝟙 (tensorObj a X)) (swapHead a a X) (tensorHom (𝟙 a) (cupHead i X))
            (cupHead i (tensorObj a X)))
        (swapHeadNat (𝟙 a) (𝟙 a) F))
      (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (cupHeadNat i F)).hom
      (cupHeadNat i (tensorHom (𝟙 a) F)).hom := by
    have k := (cupSlide_natural i F).symm.flip.isNatural_symm
    convert k using 1 <;> (ext; simp)
  have h₂ : BicatSquare.IsNatural
      (BicatSquare.comp e
        (Iso.symm (cupHeadNat i p') :
          BicatSquare p' (tensorHom (𝟙 a) p') (cupHead i (tensorObj a Y)) (cupHead i Y)))
      (BicatSquare.comp
        (Iso.symm (cupHeadNat i p) :
          BicatSquare p (tensorHom (𝟙 a) p) (cupHead i (tensorObj a X)) (cupHead i X))
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e))
      (cupHeadNat i (tensorHom (𝟙 a) F)).hom (cupHeadNat i F).hom := by
    have k := (isCompatible_cupHeadNat_squares i e).symm.flip.isNatural_symm
    convert k using 1 <;> (ext; simp)
  have h := h₁.paste h₂
  rw [BicatSquare.comp_paste, BicatSquare.comp_paste] at h
  have k := h.congr
    ((isCompatible_id_paste e).comp (BicatSquare.isCompatible_changeEnds _ _ _))
    ((BicatSquare.isCompatible_changeEnds _ _ _).comp (isCompatible_refl _))
  refine k.changeSides ?_ (by simp)
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Iso.symm_hom, Category.assoc]
  erw [← HomFunctor.tensorHom₂_comp]
  simp [unitors_equal]
  erw [← HomFunctor.tensorHom₂_comp]
  simp

end BordismPresentation.Push.Forest
