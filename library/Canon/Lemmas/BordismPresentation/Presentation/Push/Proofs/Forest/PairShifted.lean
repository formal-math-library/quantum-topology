/-
A pair behind a further slot.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadSquares
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.PairBlock

/-!
# A pair behind a further slot

A pair absorbed by two actions, behind a further slot, is the pair absorbed by the two shifted
actions: the slot slides past the pair and is exchanged back past each member.  This is natural
along carried actions.

## Main definitions

* `Push.Forest.pairRun`, `Push.Forest.pairRunSquare`: a pair absorbed by two actions.
* `Push.Forest.pairBehindShift`: the comparison.

## Main results

* `Push.Forest.isCompatible_pairBehindShift`: it is natural.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X Y : M}
  (k : unit ⟶ tensorObj a a)

/-- A pair inserted and absorbed by two actions. -/
abbrev pairRun (p p' : tensorObj a X ⟶ X) : X ⟶ X :=
  coevHead k X ≫ tensorHom (𝟙 a) p' ≫ p

/-- The square of a pair absorbed by two actions. -/
abbrev pairRunSquare {p p' : tensorObj a X ⟶ X} {r r' : tensorObj a Y ⟶ Y} {F : X ⟶ Y}
    (e : Carries p r F) (e' : Carries p' r' F) :
    BicatSquare (pairRun k p p') (pairRun k r r') F F :=
  BicatSquare.paste (coevHeadNat k F)
    (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e') e)

/-- An inserted pair behind a factor is inserted at the head, the factor exchanged back past it. -/
def coevBehind (x X : M) :
    tensorHom (𝟙 x) (coevHead k X) ≅ coevHead k (tensorObj x X) ≫ pullPair x a a X :=
  (ρ_ _).symm ≪≫
    whiskerLeftIso _
      (SymmetricMonoidalBicategoryData.swapPairInverse x a a X).unit ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (coevHeadSlide k x X) _

/-- Two actions behind a slot are, after it is exchanged past them, the shifted actions. -/
def actsBehind (p p' : tensorObj a X ⟶ X) :
    pullPair a a a X ≫ tensorHom (𝟙 a) (tensorHom (𝟙 a) p' ≫ p) ≅
      tensorHom (𝟙 a) (Forest.shift p') ≫ Forest.shift p :=
  α_ _ _ _ ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (compTensorLeft a _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (swapHeadNat (𝟙 a) (𝟙 a) p').symm _ ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorLeft a _ _) _

/-- A pair behind a slot is the pair of the shifted actions. -/
def pairBehindShift (p p' : tensorObj a X ⟶ X) :
    tensorHom (𝟙 a) (pairRun k p p') ≅ pairRun k (Forest.shift p) (Forest.shift p') :=
  (compTensorLeft a _ _).symm ≪≫ whiskerRightIso (coevBehind k a X) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (actsBehind p p')

omit [SymmetricMonoidalBicategory M] in
/-- The square of an identity is the composite of two such squares. -/
theorem id_eq_changeSides (y : M) :
    BicatSquare.id (𝟙 y) = BicatSquare.changeSides (λ_ (𝟙 y)) (λ_ (𝟙 y))
      (BicatSquare.comp (BicatSquare.id (𝟙 y)) (BicatSquare.id (𝟙 y))) := by
  ext; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory

variable (F : X ⟶ Y)

/-- The inserted pair behind a factor is natural in the factor and in what follows. -/
theorem isCompatible_coevBehind {x x' : M} (g : x ⟶ x') :
    BicatSquare.IsCompatible
      (BicatSquare.tensor (BicatSquare.id g) (coevHeadNat k F))
      (BicatSquare.paste (coevHeadNat k (tensorHom g F)) (pullPairNat g F a a))
      (coevBehind k x X) (coevBehind k x' Y) := by
  have hU : BicatSquare.IsCompatible
      (BicatSquare.id (tensorHom g (tensorHom (𝟙 a) (tensorHom (𝟙 a) F))))
      (BicatSquare.paste (SymmetricMonoidalBicategoryData.swapPairNat g F a a)
        (pullPairNat g F a a))
      (SymmetricMonoidalBicategoryData.swapPairInverse x a a X).unit
      (SymmetricMonoidalBicategoryData.swapPairInverse x' a a Y).unit :=
    isCompatible_comp_unit (swapHeadInvolution_natural _ _ _).symm
      ((isCompatible_tensor_id (𝟙 a) _).symm.trans
        (((isCompatible_refl (BicatSquare.id (𝟙 a))).tensor
            (swapHeadInvolution_natural g (𝟙 a) F).symm).trans
          (isCompatible_compTensorLeft (𝟙 a) _ _).symm))
  refine ((isCompatible_paste_id _).symm.trans ?_)
  exact (hU.pasteLeft _).trans ((isCompatible_paste_assoc _ _ _).symm.trans
    ((coevHeadSlide_natural k g F).pasteRight _))

variable {F} {p p' : tensorObj a X ⟶ X} {r r' : tensorObj a Y ⟶ Y}

/-- Two actions behind a slot are natural along carried actions. -/
theorem isCompatible_actsBehind (e : Carries p r F) (e' : Carries p' r' F) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (pullPairNat (𝟙 a) F a a) (BicatSquare.tensor (BicatSquare.id (𝟙 a))
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e') e)))
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) e'.shift) e.shift)
      (actsBehind p p') (actsBehind r r') := by
  dsimp only [actsBehind]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact isCompatible_compTensorLeft _ _ _
      | exact (isCompatible_compTensorLeft _ _ _).symm
      | exact (isCompatible_swapHeadNat_squares _ _ e').symm
      | exact isCompatible_swapHeadNat_squares _ _ e'
      | apply IsCompatible.trans
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm

/-- **A pair behind a slot is natural along carried actions.** -/
theorem isCompatible_pairBehindShift (e : Carries p r F) (e' : Carries p' r' F) :
    BicatSquare.IsCompatible
      (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pairRunSquare k e e'))
      (pairRunSquare k e.shift e'.shift) (pairBehindShift k p p') (pairBehindShift k r r') :=
  (isCompatible_compTensorLeft (𝟙 a) _ _).symm.trans
    (((isCompatible_coevBehind k F (𝟙 a)).pasteRight _).trans
      ((isCompatible_paste_assoc _ _ _).trans ((isCompatible_actsBehind e e').pasteLeft _)))

end BordismPresentation.Push.Forest
