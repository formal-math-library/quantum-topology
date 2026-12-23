/-
The cap at the head is natural.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CellNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.EvSlideNatural

/-!
# The cap at the head is natural

The square of the cap at the head and the slide past it are natural in what follows, so the cap
carries a shifted action to the action naturally.

## Main results

* `Push.Forest.isCompatible_capHeadNat_squares`, `Push.Forest.capSlide_natural`.
* `Push.Forest.isCompatible_capCarries`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicategoricalCoherence BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  (e : a ⟶ unit)

/-- The square of the cap at the head commutes with squares behind it. -/
theorem isCompatible_capHeadNat_squares {c c' d d' : M} {u : c ⟶ d} {v : c' ⟶ d'} {f : c ⟶ c'}
    {g : d ⟶ d'} (s : BicatSquare u v f g) :
    IsCompatible (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) s) (capHeadNat e g))
      (BicatSquare.paste (capHeadNat e f) s) (capHeadNat e u) (capHeadNat e v) := by
  have hi : IsCompatible
      (BicatSquare.paste (BicatSquare.id (𝟙 a)) (BicatSquare.idSides e))
      (BicatSquare.paste (BicatSquare.idSides e) (BicatSquare.id (𝟙 (unit : M))))
      (BicatSquare.idSides e) (BicatSquare.idSides e) := by
    simp only [IsCompatible]; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory
  have hu : IsCompatible (BicatSquare.paste s (BicatSquare.id g))
      (BicatSquare.paste (BicatSquare.id f) s) (BicatSquare.id u) (BicatSquare.id v) := by
    simp only [IsCompatible]; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory
  have hT := (isCompatible_tensor_paste _ _ _ _).symm.trans
    ((hi.tensor hu).trans (isCompatible_tensor_paste _ _ _ _))
  have hL := isCompatible_leftUnitorNat_squares s
  exact (isCompatible_paste_assoc _ _ _).symm.trans ((hT.pasteRight _).trans
    ((isCompatible_paste_assoc _ _ _).trans ((hL.pasteLeft _).trans
      (isCompatible_paste_assoc _ _ _).symm)))

variable {X Y : M} (F : X ⟶ Y)

/-- The slide past the cap is natural in what follows it. -/
theorem capSlide_natural :
    BicatSquare.IsCompatible
      (BicatSquare.paste (swapHeadNat (𝟙 a) (𝟙 a) F) (capHeadNat e (tensorHom (𝟙 a) F)))
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (capHeadNat e F))
        (BicatSquare.id (tensorHom (𝟙 a) F)))
      (capSlide e X) (capSlide e Y) := by
  have hE : BicatSquare.IsCompatible
      (BicatSquare.paste (swapHeadNat (𝟙 a) (𝟙 a) F)
        (BicatSquare.tensor (BicatSquare.idSides e) (BicatSquare.id (tensorHom (𝟙 a) F))))
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 a))
          (BicatSquare.tensor (BicatSquare.idSides e) (BicatSquare.id F)))
        (swapHeadNat (𝟙 a) (𝟙 unit) F))
      (swapElbowSquare e a X) (swapElbowSquare e a Y) := by
    dsimp only [swapElbowSquare]
    refine IsCompatible.trans
      (((isCompatible_refl (BicatSquare.idSides e)).tensor
        (isCompatible_tensor_id (𝟙 a) F).symm).pasteLeft _) ?_
    exact (isCompatible_swapHeadNat_squares (BicatSquare.id (𝟙 a)) (BicatSquare.idSides e)
      (BicatSquare.id F)).symm
  have hU : BicatSquare.IsCompatible
      (BicatSquare.paste (swapHeadNat (𝟙 a) (𝟙 unit) F) (leftUnitorNat (tensorHom (𝟙 a) F)))
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (leftUnitorNat F))
        (BicatSquare.id (tensorHom (𝟙 a) F)))
      (swapUnitSquare a X) (swapUnitSquare a Y) :=
    (swapHeadLeftUnitor_natural (𝟙 a) F).trans (isCompatible_paste_id _).symm
  exact ((isCompatible_refl _).symm.pasteLeft _).trans ((hE.pasteFaces hU).trans
    ((isCompatible_compTensorLeft (𝟙 a) _ _).pasteRight _))

variable {p : tensorObj a X ⟶ X} {r : tensorObj a Y ⟶ Y} {F} (c : Carries p r F)

/-- The cap carrying a shifted action to the action is natural. -/
theorem isCompatible_capCarries :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (capHeadNat e F)) c)
      (BicatSquare.paste c.shift (capHeadNat e F))
      (capCarries e p) (capCarries e r) := by
  have h := (capSlide_natural e F).symm.pasteFaces (isCompatible_capHeadNat_squares e c).symm
  exact ((isCompatible_id_paste c).symm.pasteLeft _).trans
    (h.trans ((BicatSquare.isCompatible_refl c.shift).pasteRight _))

end BordismPresentation.Push.Forest
