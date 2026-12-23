/-
The handle twists next to the opening and the closing of a handle.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardGenus
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.BubbleAssoc
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.PositionPaste
import Canon.Lemmas.BordismPresentation.Presentation.Planar.Module
import Canon.Lemmas.BordismPresentation.Presentation.Planar.SegmentSides
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# A handle inserted or removed

On the side where a handle is removed a segment
loop of the right Frobeniusator between the two holes is, by the bend of the associator, a bubble
on the second tube.

## Main results

* `BordismPresentation.cut_segment_comul`: a segment loop next to a hole before `Δ`.
* `BordismPresentation.StandardHandle.halfTwist_epsilon`: the half twist fixes the cell which
  removes a handle.
-/

universe w v u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation

open Planar MappingClass

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- **A segment loop next to a hole before `Δ`.**  With a loop also on the second input it is
closed to the bubble of the two on the second factor. -/
theorem cut_segment_comul (hR : D.RigidityLaw) (hB : D.BiadjointLaw)
    (x y : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    𝟙 D.comul ⊗≫ D.epsilonDagger ▷ D.comul ⊗≫
      D.comul ◁ (segmentLoopRight D x ≫
        inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 _) y) (D.mul ≫ D.comul)) ⊗≫
        D.epsilon ▷ D.comul ⊗≫ 𝟙 D.comul =
      outLoop D.comul (pairLoop N.monoidal.toTensorAssociator (𝟙 _) (D.bubble x y)) := by
  obtain ⟨⟨hm, hm'⟩, -, ⟨-, hd⟩, -, -⟩ := hB
  let S := N.monoidal.toTensorAssociator
  let L := pairLoop S (pairLoop S (𝟙 (𝟙 D.obj)) x) y
  let n₂ := N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul
  have hL : segmentLoopRight D x ≫
      inLoop (pairLoop S (𝟙 _) y) (D.mul ≫ D.comul) =
      D.frobeniusatorRightInv ≫ N.monoidal.tensorHom D.comul (𝟙 D.obj) ◁ inLoop L n₂ ≫
        D.frobeniusatorRight := by
    have hy : inLoop (pairLoop S (𝟙 (𝟙 D.obj)) y)
        (N.monoidal.tensorHom D.comul (𝟙 D.obj) ≫ n₂) =
        N.monoidal.tensorHom D.comul (𝟙 D.obj) ◁
          inLoop (pairLoop S (pairLoop S (𝟙 _) (𝟙 _)) y) n₂ := by
      rw [inLoop_comp₁, pairLoop_id, ← outLoop_tensor_second, outLoop_whiskerRight]
    simp only [segmentLoopRight, Category.assoc]
    rw [← inLoop_natural, hy, ← whiskerLeft_comp_assoc, ← inLoop_comp, ← pairLoop_comp,
      ← pairLoop_comp]
    simp [L, n₂, S]
  let a : n₂ ≫ D.mul ≅ N.monoidal.tensorHom D.mul (𝟙 D.obj) ≫ D.mul :=
    α_ _ _ _ ≪≫ D.assoc.symm
  let u₂ : 𝟙 (N.monoidal.tensorObj D.obj D.obj) ⟶
      (N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫ N.monoidal.assocInvApp D.obj D.obj D.obj) ≫ n₂ :=
    N.monoidal.leftTensorUnit D.obj D.epsilonDagger ⊗≫
      N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁ (N.monoidal.assocCounitIso D.obj D.obj D.obj).inv ▷
        N.monoidal.tensorHom (𝟙 D.obj) D.mul ⊗≫ 𝟙 _
  let c₂ : (N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫ N.monoidal.assocInvApp D.obj D.obj D.obj) ≫
      n₂ ⟶ 𝟙 (N.monoidal.tensorObj D.obj D.obj) :=
    𝟙 _ ⊗≫ N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁
      (N.monoidal.assocCounitIso D.obj D.obj D.obj).hom ▷ N.monoidal.tensorHom (𝟙 D.obj) D.mul ⊗≫
      N.monoidal.leftTensorCounit D.obj D.epsilon
  have hk := Position.cut_bend D.eta D.epsilon (N.monoidal.rightTensorUnit D.eta D.obj)
    (N.monoidal.rightTensorCounit D.epsilon D.obj) c₂ a D.epsilonDagger D.etaDagger hd hm hm'
    (rightTensorAdjunction _ ⟨D.eta, D.epsilon, hm, hm'⟩ _).left_triangle
    (N.monoidal.rightTensorUnit D.epsilonDagger D.obj) u₂ ?_ ?_ L
  · rw [hL]
    refine Eq.trans ?_ (hk.trans ?_)
    · simp only [Position.openPaste, Position.closePaste, a, n₂, frobeniusatorRightInv_eq_openSeam,
        frobeniusatorRight_eq_closeSeam, openSeam, closeSeam, Iso.trans_hom, Iso.trans_inv,
        Iso.symm_hom, Iso.symm_inv]
      bicategory
    · have h3 : N.monoidal.assocInvApp D.obj D.obj D.obj ◁ inLoop L n₂ =
          (α_ _ _ _).inv ≫ (inLoop (pairLoop S (𝟙 _) (pairLoop S x y))
            (N.monoidal.assocInvApp D.obj D.obj D.obj ≫
              N.monoidal.assocApp D.obj D.obj D.obj)) ▷
              N.monoidal.tensorHom (𝟙 D.obj) D.mul ≫ (α_ _ _ _).hom := by
        rw [inLoop_comp₁ (pairLoop S (𝟙 _) (pairLoop S x y)), inLoop_assocInvApp,
          outLoop_whiskerRight]
        simp only [L, n₂, inLoop]
        bicategory
      have h4 := inLoop_natural (pairLoop S (𝟙 _) (pairLoop S x y))
        (N.monoidal.assocCounitIso D.obj D.obj D.obj).hom
      rw [leftTensor_hole_pairLoop]
      calc _ = 𝟙 D.comul ⊗≫ D.comul ◁ N.monoidal.leftTensorUnit D.obj D.epsilonDagger ⊗≫
            D.comul ◁ (N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁
              ((N.monoidal.assocCounitIso D.obj D.obj D.obj).inv ≫
                inLoop (pairLoop S (𝟙 _) (pairLoop S x y)) _ ≫
                (N.monoidal.assocCounitIso D.obj D.obj D.obj).hom) ▷
                  N.monoidal.tensorHom (𝟙 D.obj) D.mul) ⊗≫
              D.comul ◁ N.monoidal.leftTensorCounit D.obj D.epsilon ⊗≫ 𝟙 D.comul := by
            rw [comp_whiskerLeft _ _ (inLoop L n₂), h3]
            simp only [u₂, c₂]
            bicategory
        _ = _ := by
            rw [h4, Iso.inv_hom_id_assoc, inLoop_one]
            simp only [outLoop, inLoop]
            bicategory
  · refine Eq.trans ?_ hR.2.1
    simp only [Position.openPaste, Position.closePaste, a, n₂, frobeniusatorRightInv_eq_openSeam,
      frobeniusatorRight_eq_closeSeam, openSeam, closeSeam, Iso.trans_hom, Iso.trans_inv,
      Iso.symm_hom, Iso.symm_inv]
    bicategory
  · let m₁ := N.monoidal.tensorHom D.mul (𝟙 D.obj)
    have e₁ : Position.openPaste D.etaDagger u₂ a.hom =
        D.frobeniusatorLeftInv ≫ (α_ _ _ _).inv := by
      simp only [Position.openPaste, a, n₂, u₂, ModularObjectData.frobeniusatorLeftInv,
        Iso.trans_hom, Iso.symm_hom]
      bicategory
    have e₂ : Position.closePaste D.eta c₂ a.inv =
        (α_ _ _ _).hom ≫ D.frobeniusatorLeft := by
      simp only [Position.closePaste, a, n₂, c₂, ModularObjectData.frobeniusatorLeft,
        Iso.trans_inv, Iso.symm_inv]
      bicategory
    rw [e₁, e₂, Category.assoc, Iso.inv_hom_id_assoc, hR.1.2]

namespace StandardHandle

/-- A handle twisted along the loop by a segment twist by `x`, then at the second tube by `y`,
and removed, when the segment loop is the same for both Frobeniusators. -/
theorem insert_segment_epsilon (hR : D.RigidityLaw) (hB : D.BiadjointLaw)
    (x y : 𝟙 D.obj ⟶ 𝟙 D.obj) (hx : segmentLoopLeft D x = segmentLoopRight D x) :
    (𝟙 _ ⊗≫ D.epsilonDagger ▷ (D.comul ≫ D.mul) ⊗≫
        D.comul ◁ (D.frobeniusatorLeftInv ≫ D.middleCircle x ≫ D.frobeniusatorLeft) ▷ D.mul ⊗≫
          (D.comul ≫ D.mul) ◁ D.epsilon ⊗≫ 𝟙 _) ≫
      D.comul ◁ inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 _) y) D.mul ≫ D.epsilon =
    D.comul ◁ inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 _) (D.bubble x y)) D.mul ≫
      D.epsilon := by
  have hZ : D.frobeniusatorLeftInv ≫ D.middleCircle x ≫ D.frobeniusatorLeft =
      segmentLoopRight D x := by
    rw [← hx, middleCircle_eq]
  have hc := cut_segment_comul D hR hB x y
  rw [← outLoop_whiskerRight, hZ, ← outLoop_whiskerRight, ← hc, inLoop_comp₁, outLoop_whiskerRight]
  generalize segmentLoopRight D x = Z
  generalize pairLoop N.monoidal.toTensorAssociator (𝟙 (𝟙 D.obj)) y = e
  calc _ = 𝟙 _ ⊗≫ D.epsilonDagger ▷ (D.comul ≫ D.mul) ⊗≫ D.comul ◁ Z ▷ D.mul ⊗≫
        ((D.comul ≫ D.mul) ◁ D.epsilon ≫ (D.comul ◁ inLoop e D.mul) ▷ 𝟙 D.obj) ⊗≫
          D.epsilon ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ D.epsilonDagger ▷ (D.comul ≫ D.mul) ⊗≫ D.comul ◁ Z ▷ D.mul ⊗≫
        (D.comul ◁ inLoop e D.mul) ▷ (D.comul ≫ D.mul) ⊗≫
          ((D.comul ≫ D.mul) ◁ D.epsilon ≫ D.epsilon ▷ 𝟙 D.obj) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = _ := by
        rw [whisker_exchange]
        bicategory

/-- A handle twisted along the loop and at the second tube, and removed, is one with that tube cut
open and joined again. -/
theorem dehnTwistA_rightTube_epsilon (h : D.IsModular) :
    D.dehnTwistA ≫ (rightTube D).hom ≫ D.epsilon = reopenTube D ≫ D.epsilon := by
  have e := insert_segment_epsilon D (rigidityLaw_of_isRibbon h.1) (biadjointLaw_of_isRibbon h.1)
      D.twist.inv D.twist.hom
    (segmentLoopLeft_eq_right h.1).2
  rw [h.2.2] at e
  exact e

/-- The same with both twists the other way. -/
theorem dehnTwistAInv_rightTube_epsilon (h : D.IsModular) :
    dehnTwistAInv D ≫ (rightTube D).inv ≫ D.epsilon = reopenTube D ≫ D.epsilon := by
  have e := insert_segment_epsilon D (rigidityLaw_of_isRibbon h.1) (biadjointLaw_of_isRibbon h.1)
      D.twist.hom D.twist.inv
    (segmentLoopLeft_eq_right h.1).1
  rw [h.2.1] at e
  have hi : (rightTube D).inv =
      D.comul ◁ inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 _) D.twist.inv) D.mul := by
    show D.comul ◁ (((λ_ D.mul).inv ≫
      (ModularObjectData.factorLoop (𝟙 _) D.twist.inv) ▷ D.mul) ≫ (λ_ D.mul).hom) = _
    simp [inLoop, pairLoop, ModularObjectData.factorLoop]
  rw [hi]
  exact e

/-- **The half twist exchanging the two feet fixes the cell which removes a handle.** -/
theorem halfTwist_epsilon (h : D.IsModular) (b : Aut (torus D))
    (hb : b.hom = D.dehnTwistA) (hb' : b.inv = dehnTwistAInv D) :
    (rightTube D * b * b * rightTube D).hom ≫ D.epsilon = D.epsilon := by
  have e := (dehnTwistA_rightTube_epsilon D h).trans
    (dehnTwistAInv_rightTube_epsilon D h).symm
  rw [← hb, ← hb'] at e
  simp only [aut_mul_hom]
  calc ((rightTube D).hom ≫ b.hom ≫ b.hom ≫ (rightTube D).hom) ≫ D.epsilon
      = (rightTube D).hom ≫ b.hom ≫ b.hom ≫ (rightTube D).hom ≫ D.epsilon := by
        simp only [Category.assoc]
    _ = (rightTube D).hom ≫ b.hom ≫ b.inv ≫ (rightTube D).inv ≫ D.epsilon :=
        congrArg (fun z => (rightTube D).hom ≫ b.hom ≫ z) e
    _ = D.epsilon := by
        erw [b.hom_inv_id_assoc, (rightTube D).hom_inv_id_assoc]

end StandardHandle

end BordismPresentation
