/-
The exchange of two factors respects doubly shifted actions.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Respects
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.BraidNatural

/-!
# The exchange respects shifted actions

A 1-morphism carrying actions, shifted twice, and the exchange of the two new factors give two
1-morphisms carrying doubly shifted actions; the square of the exchange between them respects
them.  This is the naturality of the braid relation together with that of the exchange in squares.

## Main results

* `Push.Forest.respects_swapHeadNat`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X Y : M}
  {p : tensorObj a X ⟶ X} {p' : tensorObj a Y ⟶ Y} {F : X ⟶ Y}

/-- The square of exchanges with two factors, in the factor behind them. -/
abbrev swapPairNat (a : M) {X Y : M} (F : X ⟶ Y) :
    BicatSquare (swapHead a a (tensorObj a X) ≫ tensorHom (𝟙 a) (swapHead a a X))
      (swapHead a a (tensorObj a Y) ≫ tensorHom (𝟙 a) (swapHead a a Y))
      (tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) F)))
      (tensorHom (𝟙 a) (tensorHom (𝟙 a) (tensorHom (𝟙 a) F))) :=
  BicatSquare.paste (swapHeadNat (𝟙 a) (𝟙 a) (tensorHom (𝟙 a) F))
    (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapHeadNat (𝟙 a) (𝟙 a) F))

/-- A doubly shifted square is the square of the exchanges pasted with the tensored square. -/
theorem isCompatible_shiftTwice (e : Carries p p' F) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (swapPairNat a F)
        (BicatSquare.tensor (BicatSquare.id (𝟙 a))
          (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e)))
      e.shift.shift (shiftTwice p) (shiftTwice p') :=
  (BicatSquare.isCompatible_paste_assoc _ _ _).trans
    ((isCompatible_compTensorLeft (𝟙 a) _ _).pasteLeft _)

/-- The exchange commutes with the exchange of a third factor with both, naturally. -/
theorem isNatural_swapPast (a : M) {X Y : M} (F : X ⟶ Y) :
    BicatSquare.IsNatural
      (BicatSquare.comp (swapPairNat a F) (swapPast a Y))
      (BicatSquare.comp (swapPast a X) (swapPairNat a F))
      (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapHeadNat (𝟙 a) (𝟙 a) F)).hom
      (swapHeadNat (𝟙 a) (𝟙 a) (tensorHom (𝟙 a) F)).hom := by
  have h := (((BicatSquare.isCompatible_paste_assoc _ _ _).trans
    (swapHeadBraid_natural (𝟙 a) (𝟙 a) (𝟙 a) F)).symm)
  have k := h.flip.isNatural_symm
  convert k using 1 <;> (ext; simp [swapPast])

/-- The exchange commutes with a carried square, naturally. -/
theorem isNatural_swapHead (e : Carries p p' F) :
    BicatSquare.IsNatural
      (BicatSquare.comp
        (BicatSquare.tensor (BicatSquare.id (𝟙 a))
          (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e))
        (Iso.symm (swapHeadNat (𝟙 a) (𝟙 a) p') :
          BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 a) p'))
            (tensorHom (𝟙 a) (tensorHom (𝟙 a) p')) (swapHead a a (tensorObj a Y))
            (swapHead a a Y)))
      (BicatSquare.comp
        (Iso.symm (swapHeadNat (𝟙 a) (𝟙 a) p) :
          BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 a) p))
            (tensorHom (𝟙 a) (tensorHom (𝟙 a) p)) (swapHead a a (tensorObj a X))
            (swapHead a a X))
        (BicatSquare.tensor (BicatSquare.id (𝟙 a))
          (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e)))
      (swapHeadNat (𝟙 a) (𝟙 a) (tensorHom (𝟙 a) F)).hom (swapHeadNat (𝟙 a) (𝟙 a) F).hom := by
  have h := (isCompatible_swapHeadNat_squares (BicatSquare.id (𝟙 a)) (BicatSquare.id (𝟙 a)) e).symm
  have k := h.flip.isNatural_symm
  convert k using 1 <;> (ext; simp)

/-- The square of an exchange respects the doubly shifted actions. -/
theorem respects_swapHeadNat (e : Carries p p' F) :
    Respects
      (show tensorHom (𝟙 a) (tensorHom (𝟙 a) F) ≫ swapHead a a Y ≅
          swapHead a a X ≫ tensorHom (𝟙 a) (tensorHom (𝟙 a) F) from
        swapHeadNat (𝟙 a) (𝟙 a) F)
      (e.shift.shift.comp (swapCarries p')) ((swapCarries p).comp e.shift.shift) := by
  have h := (isNatural_swapPast a F).paste (isNatural_swapHead e)
  rw [BicatSquare.comp_paste, BicatSquare.comp_paste] at h
  have k := h.congr
    ((isCompatible_shiftTwice e).comp (BicatSquare.isCompatible_changeEnds _ _ _))
    ((BicatSquare.isCompatible_changeEnds _ _ _).comp (isCompatible_shiftTwice e))
  refine k.changeSides ?_ (by simp)
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    Iso.symm_hom, Category.assoc]
  erw [← HomFunctor.tensorHom₂_comp]
  simp [unitors_equal]
  erw [← HomFunctor.tensorHom₂_comp]
  simp

end BordismPresentation.Push.Forest
