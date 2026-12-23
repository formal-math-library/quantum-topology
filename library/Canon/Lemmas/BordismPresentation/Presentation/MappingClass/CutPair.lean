/-
The unit and counit of the pants and copants by a pair of legs cut open.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.ReopenedSegment
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# `η` and `η†` by cutting a pair

A pair of legs is opened by `ε†` on the second input and its first leg cut by `μ†`; joining that
leg to the first input by `μ` gives `η`, after the left Frobeniusator.  The reverse composite
gives `η†`.  Both follow from pivotality and the triangle equation.

## Main definitions

* `BordismPresentation.pairOpen`, `BordismPresentation.pairClose`: a pair opened, a pair closed.

## Main results

* `BordismPresentation.eta_eq_pairOpen`, `BordismPresentation.etaDagger_eq_pairClose`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation

open Planar

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- A pair opened on the second input with its first leg cut. -/
def pairOpen :
    𝟙 (N.monoidal.tensorObj D.obj D.obj) ⟶ N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫
      N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorHom D.counit (𝟙 D.obj)) ≫
        N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorHom D.unit (𝟙 D.obj)) ≫
          N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj) :=
  N.monoidal.leftTensorUnit D.obj D.epsilonDagger ⊗≫
    N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁ cutOpen D ▷ N.monoidal.tensorHom (𝟙 D.obj) D.mul ⊗≫
      (N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫
        N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorHom D.counit (𝟙 D.obj))) ◁
          (assocInvMiddleUnit D).hom ⊗≫ 𝟙 _

/-- A pair with its first leg cut closed on the second input. -/
def pairClose :
    N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫
      N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorHom D.counit (𝟙 D.obj)) ≫
        N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorHom D.unit (𝟙 D.obj)) ≫
          N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj) ⟶
      𝟙 (N.monoidal.tensorObj D.obj D.obj) :=
  𝟙 _ ⊗≫ (N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫
      N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorHom D.counit (𝟙 D.obj))) ◁
        (assocInvMiddleUnit D).inv ⊗≫
    N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁ cutClose D ▷ N.monoidal.tensorHom (𝟙 D.obj) D.mul ⊗≫
      N.monoidal.leftTensorCounit D.obj D.epsilon

/-- **`η` opens a pair**, joins its cut leg by `μ` and applies the left Frobeniusator. -/
theorem eta_eq_pairOpen (h : D.IsRibbon) :
    D.eta = pairOpen D ⊗≫ N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁ cutClose D ▷
      (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ⊗≫
        D.frobeniusatorLeft := by
  have hT := triangleLaw_of_isRibbon h
  have hP := (pivotalityLaw_of_isRibbon h).1
  have hb := reopened_bubble D hP
  rw [frobeniusatorLeft_eq_closeSeam]
  symm
  calc _ = pairOpen D ⊗≫ (N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁
        (cutClose D ▷ _ ≫ (λ_ _).hom) ≫
        closeSeam D.eta (N.monoidal.leftTensorCounit D.obj D.epsilon)
          (Pseudomonoid.assocInv D.mul D.assoc).inv) := by bicategory
    _ = 𝟙 _ ⊗≫ N.monoidal.leftTensorUnit D.obj D.epsilonDagger ⊗≫
        N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁ cutOpen D ▷
          N.monoidal.tensorHom (𝟙 D.obj) D.mul ⊗≫
        (N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫
          N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorHom D.counit (𝟙 D.obj))) ◁
          ((assocInvMiddleUnit D).hom ≫ (assocInvMiddleUnit D).inv) ⊗≫
        N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁ cutClose D ▷
          N.monoidal.tensorHom (𝟙 D.obj) D.mul ⊗≫
        N.monoidal.leftTensorCounit D.obj D.epsilon ⊗≫ D.eta := by
        rw [closeSeam_split (whiskerLeft_assocInv D hT)]; simp only [pairOpen]; bicategory
    _ = 𝟙 _ ⊗≫ (N.monoidal.leftTensorUnit D.obj D.epsilonDagger ≫
        N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁
          inLoop (cutOpen D ≫ cutClose D) (N.monoidal.tensorHom (𝟙 D.obj) D.mul) ≫
        N.monoidal.leftTensorCounit D.obj D.epsilon) ⊗≫ D.eta := by
        rw [Iso.hom_inv_id]; simp only [inLoop]; bicategory
    _ = _ := by rw [hb]; bicategory

/-- **`η†` is the left Frobeniusator undone**, the leg cut by `μ†` and the pair closed. -/
theorem etaDagger_eq_pairClose (h : D.IsRibbon) :
    D.etaDagger = D.frobeniusatorLeftInv ⊗≫ N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁ cutOpen D ▷
      (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ⊗≫
        pairClose D := by
  have hT := triangleLaw_of_isRibbon h
  have hP := (pivotalityLaw_of_isRibbon h).1
  have hb := reopened_bubble D hP
  rw [frobeniusatorLeftInv_eq_openSeam]
  symm
  calc _ = (openSeam D.etaDagger (N.monoidal.leftTensorUnit D.obj D.epsilonDagger)
          (Pseudomonoid.assocInv D.mul D.assoc).hom ≫
        N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁ ((λ_ _).inv ≫ cutOpen D ▷ _)) ⊗≫
        pairClose D := by bicategory
    _ = D.etaDagger ⊗≫ N.monoidal.leftTensorUnit D.obj D.epsilonDagger ⊗≫
        N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁ cutOpen D ▷
          N.monoidal.tensorHom (𝟙 D.obj) D.mul ⊗≫
        (N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫
          N.monoidal.tensorHom (𝟙 D.obj) (N.monoidal.tensorHom D.counit (𝟙 D.obj))) ◁
          ((assocInvMiddleUnit D).hom ≫ (assocInvMiddleUnit D).inv) ⊗≫
        N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁ cutClose D ▷
          N.monoidal.tensorHom (𝟙 D.obj) D.mul ⊗≫
        N.monoidal.leftTensorCounit D.obj D.epsilon := by
        rw [openSeam_split (whiskerLeft_assocInv D hT)]; simp only [pairClose]; bicategory
    _ = D.etaDagger ⊗≫ (N.monoidal.leftTensorUnit D.obj D.epsilonDagger ≫
        N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁
          inLoop (cutOpen D ≫ cutClose D) (N.monoidal.tensorHom (𝟙 D.obj) D.mul) ≫
        N.monoidal.leftTensorCounit D.obj D.epsilon) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; simp only [inLoop]; bicategory
    _ = _ := by rw [hb]; bicategory

end BordismPresentation
