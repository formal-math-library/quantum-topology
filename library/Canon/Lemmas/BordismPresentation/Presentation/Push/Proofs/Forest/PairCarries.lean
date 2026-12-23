/-
Passing a pair, along maps of colours.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadSquares
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowSlideNatural

/-!
# Passing a pair, along maps of colours

A colour is carried past a pair by the slide of the pair and two exchanges of colours.  Given the
exchanges, this is natural along a map of colours whose squares commute with them.

## Main definitions

* `Push.Forest.pairCarriesOf`: a colour past a pair, given its two exchanges.

## Main results

* `Push.Forest.pairCarries_eq`, `Push.Forest.isCompatible_pairCarriesOf`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X X' : M}

/-- An action past a pair in the two newest slots. -/
def pairShiftCarries (k : unit ⟶ tensorObj a a) (p : tensorObj a X ⟶ X) :
    Carries p (shift (shift p)) (coevHead k X) :=
  whiskerLeftIso _ (shiftTwice p).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (coevHeadSlide k a X) _ ≪≫ (coevHeadNat k p).symm

/-- An action past a pair in the two newest slots is natural. -/
theorem isCompatible_pairShiftCarries (k : unit ⟶ tensorObj a a) {p : tensorObj a X ⟶ X}
    {r : tensorObj a X' ⟶ X'} {H : X ⟶ X'} (e : Carries p r H) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (coevHeadNat k H))
        e.shift.shift)
      (BicatSquare.paste e (coevHeadNat k H))
      (pairShiftCarries k p) (pairShiftCarries k r) := by
  dsimp only [pairShiftCarries]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact (isCompatible_shiftTwice e).symm
      | exact coevHeadSlide_natural k (𝟙 a) H
      | exact (isCompatible_coevHeadNat_squares (obj := fun _ : PUnit.{1} => a)
          (a := PUnit.unit) (b := PUnit.unit) k e).symm
      | apply IsCompatible.trans
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm

variable {m : tensorObj a a ⟶ a} {q q' : ℕ}

/-- A colour past a pair, given its exchanges with the colours of the pair. -/
def pairCarriesOf (k : unit ⟶ tensorObj a a) {x c d : Fin q}
    (pc : Carries (shift (act m q x)) (act m q x) (act m q c))
    (pd : Carries (shift (act m q x)) (act m q x) (act m q d)) :
    Carries (act m q x) (act m q x) (pairAct m k c d) :=
  (pairShiftCarries k (act m q x)).comp (pd.shift.comp pc)

/-- A colour passes a pair by its exchanges. -/
theorem pairCarries_eq (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)
    (β : m ≅ braiding a a ≫ m) (k : unit ⟶ tensorObj a a) (c d x : Fin q) :
    pairCarries m α β k c d x = pairCarriesOf k (pass m α β q x c) (pass m α β q x d) :=
  rfl

/-- A colour past a pair is carried along a map when its exchanges are. -/
theorem isCompatible_pairCarriesOf (k : unit ⟶ tensorObj a a) {H : slots a q ⟶ slots a q'}
    {x c d : Fin q} {x' c' d' : Fin q'}
    {ex : Carries (act m q x) (act m q' x') H} {ec : Carries (act m q c) (act m q' c') H}
    {ed : Carries (act m q d) (act m q' d') H}
    {pc : Carries (shift (act m q x)) (act m q x) (act m q c)}
    {pd : Carries (shift (act m q x)) (act m q x) (act m q d)}
    {pc' : Carries (shift (act m q' x')) (act m q' x') (act m q' c')}
    {pd' : Carries (shift (act m q' x')) (act m q' x') (act m q' d')}
    (hc : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) ec) ex)
      (BicatSquare.paste ex.shift ec) pc pc')
    (hd : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) ed) ex)
      (BicatSquare.paste ex.shift ed) pd pd') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pairSquare k ec ed)) ex)
      (BicatSquare.paste ex (pairSquare k ec ed))
      (pairCarriesOf k pc pd) (pairCarriesOf k pc' pd') :=
  isCompatible_carriesComp (isCompatible_pairShiftCarries k ex)
    (isCompatible_carriesComp (isCompatible_shift hd) hc)

end BordismPresentation.Push.Forest
