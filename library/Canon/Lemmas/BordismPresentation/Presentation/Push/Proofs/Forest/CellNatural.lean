/-
Carrying cells are natural in the squares along their 1-morphisms.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PantsNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeCubes

/-!
# Carrying cells are natural

Natural cells by which 1-morphisms carry actions give natural cells when shifted, composed or
flipped, and the cells of an exchange and of pants carrying shifted actions are natural.

## Main results

* `Push.Forest.isCompatible_shift`, `Push.Forest.isCompatible_carriesComp`,
  `Push.Forest.isCompatible_flip`.
* `Push.Forest.isCompatible_swapCarries`, `Push.Forest.isCompatible_pantsCarries`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicategoricalCoherence BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X Y Z X' Y' Z' : M}
  {p : tensorObj a X ⟶ X} {r : tensorObj a Y ⟶ Y} {t : tensorObj a Z ⟶ Z}
  {p' : tensorObj a X' ⟶ X'} {r' : tensorObj a Y' ⟶ Y'} {t' : tensorObj a Z' ⟶ Z'}
  {F : X ⟶ Y} {F' : X' ⟶ Y'} {G : Y ⟶ Z} {G' : Y' ⟶ Z'} {h : X ⟶ X'} {k : Y ⟶ Y'} {n : Z ⟶ Z'}
  {f : BicatSquare F F' h k} {g : BicatSquare G G' k n}
  {u : Carries p p' h} {v : Carries r r' k} {w : Carries t t' n}

/-- Natural carrying cells with a factor in front are natural. -/
theorem isCompatible_tensorLeft {φ : Carries p r F} {φ' : Carries p' r' F'}
    (hφ : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) f) v)
      (BicatSquare.paste u f) φ φ') :
    BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (BicatSquare.tensor (BicatSquare.id (𝟙 a)) f))
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) v))
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) u)
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) f))
      (BicatSquare.tensor (BicatSquare.id (𝟙 a)) φ)
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) φ') :=
  (isCompatible_tensor_paste _ _ _ _).symm.trans
    (((isCompatible_id_faces (BicatSquare.id (𝟙 a))).tensor hφ).trans
      (isCompatible_tensor_paste _ _ _ _))

/-- Natural carrying cells shift to natural ones. -/
theorem isCompatible_shift {φ : Carries p r F} {φ' : Carries p' r' F'}
    (hφ : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) f) v)
      (BicatSquare.paste u f) φ φ') :
    BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (BicatSquare.tensor (BicatSquare.id (𝟙 a)) f))
        v.shift)
      (BicatSquare.paste u.shift (BicatSquare.tensor (BicatSquare.id (𝟙 a)) f))
      φ.shift φ'.shift :=
  (isCompatible_swapHeadNat_squares (BicatSquare.id (𝟙 a)) (BicatSquare.id (𝟙 a)) f)
    |>.pasteFaces (isCompatible_tensorLeft hφ)

/-- Natural carrying cells compose to natural ones. -/
theorem isCompatible_carriesComp {φ : Carries p r F} {φ' : Carries p' r' F'} {ψ : Carries r t G}
    {ψ' : Carries r' t' G'}
    (hφ : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) f) v)
      (BicatSquare.paste u f) φ φ')
    (hψ : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) g) w)
      (BicatSquare.paste v g) ψ ψ') :
    BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (BicatSquare.paste f g)) w)
      (BicatSquare.paste u (BicatSquare.paste f g)) (φ.comp ψ) (φ'.comp ψ') :=
  (hφ.compFaces hψ).changeFaces (isCompatible_compTensorLeft _ _ _) (isCompatible_refl _)

/-- A flipped natural exchange is natural. -/
theorem isCompatible_flip {q : tensorObj a X ⟶ X} {q' : tensorObj a X' ⟶ X'}
    {φ : Carries (Forest.shift p) p q} {φ' : Carries (Forest.shift p') p' q'} {x : Carries q q' h}
    (hφ : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) x) u)
      (BicatSquare.paste u.shift x) φ φ') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) u) x)
      (BicatSquare.paste x.shift u) φ.flip φ'.flip := by
  dsimp only [Carries.flip]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact hφ.symm
      | exact (swapHeadInvolution_natural _ _ _).symm
      | exact (isCompatible_id_paste _).symm
      | apply IsCompatible.trans
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm

section Heads

variable (e : Carries p r F)

/-- The exchange carrying a doubly shifted action to itself is natural. -/
theorem isCompatible_swapCarries :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapHeadNat (𝟙 a) (𝟙 a) F))
        e.shift.shift)
      (BicatSquare.paste e.shift.shift (swapHeadNat (𝟙 a) (𝟙 a) F))
      (swapCarries p) (swapCarries r) := by
  have h₁ := ((BicatSquare.isCompatible_paste_assoc _ _ _).trans
    (swapHeadBraid_natural (𝟙 a) (𝟙 a) (𝟙 a) F)).symm
  have h₂ := (isCompatible_swapHeadNat_squares (BicatSquare.id (𝟙 a)) (BicatSquare.id (𝟙 a))
    e).symm
  have h := h₁.pasteFaces h₂
  exact ((isCompatible_shiftTwice e).symm.pasteLeft _).trans
    (h.trans ((isCompatible_shiftTwice e).pasteRight _))

/-- The pants carrying a doubly shifted action to the shifted one are natural. -/
theorem isCompatible_pantsCarries (m : tensorObj a a ⟶ a) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pantsHeadNat m F)) e.shift)
      (BicatSquare.paste e.shift.shift (pantsHeadNat m F))
      (pantsCarries m p) (pantsCarries m r) := by
  have h := (pantsSlide_natural m F).symm.pasteFaces
    (isCompatible_pantsHeadNat_squares m e).symm
  exact ((BicatSquare.isCompatible_refl e.shift).symm.pasteLeft _).trans
    (h.trans ((isCompatible_shiftTwice e).pasteRight _))

end Heads

end BordismPresentation.Push.Forest
