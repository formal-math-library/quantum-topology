/-
The left tube slides through the hole of the loop.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Braid
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.BraidOfSlide
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Hole
import Canon.Lemmas.BordismPresentation.Presentation.Planar.LinearRight
import Canon.Lemmas.BordismPresentation.Presentation.Planar.MiddleSlide
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The left tube between two segment twists

Between two inverse segment twists, with the torus opened before and closed after, the left tube
slides through the pants to the evaluation of a torus before `Δ`, next to an identity.  Read back
this is the inverse segment twist between the two left tubes, the hypothesis of the braid of a
loop with a tube.

## Main results

* `BordismPresentation.MappingClass.middle_segments`: the composite on `m ≫ Δ`.
* `BordismPresentation.MappingClass.leftTube_braid_of_rotated`: the braid relation from the
  evaluation before `Δ`.
-/

universe w v u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.MappingClass

open Planar

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- The evaluation of a torus before `Δ`: the product of the left tube, the inverse right tube and
the inverse segment twist, between the holes. -/
def IsHoleValue (D : ModularObjectData N) : Prop :=
  𝟙 D.comul ⊗≫ D.epsilonDagger ▷ D.comul ⊗≫ D.comul ◁ D.dehnTwistIIInv ⊗≫
      (leftTube D).hom ▷ D.comul ⊗≫ (rightTube D).inv ▷ D.comul ⊗≫ D.epsilon ▷ D.comul ⊗≫
      𝟙 D.comul =
    inLoop D.twist.hom D.comul ≫
      outLoop D.comul (pairLoop N.monoidal.toTensorAssociator D.twist.hom (𝟙 _)) ≫
        outLoop D.comul (pairLoop N.monoidal.toTensorAssociator (𝟙 _) D.twist.inv)

/-- The inverse of the right tube. -/
theorem rightTube_inv_eq :
    (rightTube D).inv =
      D.comul ◁ inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 _) D.twist.inv) D.mul := by
  show D.comul ◁ (((λ_ D.mul).inv ≫
    (ModularObjectData.factorLoop (𝟙 _) D.twist.inv) ▷ D.mul) ≫ (λ_ D.mul).hom) = _
  simp only [inLoop, Category.assoc]
  rfl

/-- **The left tube between two segment twists and holes.** -/
theorem middle_segments (h : D.IsRibbon) (hZ : IsHoleValue D) :
    𝟙 (D.mul ≫ D.comul) ⊗≫ D.mul ◁ D.epsilonDagger ▷ D.comul ⊗≫
        (D.mul ≫ D.comul) ◁ D.dehnTwistIIInv ⊗≫ D.mul ◁ (leftTube D).hom ▷ D.comul ⊗≫
        D.dehnTwistIIInv ▷ (D.mul ≫ D.comul) ⊗≫ D.mul ◁ D.epsilon ▷ D.comul ⊗≫
        𝟙 (D.mul ≫ D.comul) =
      inLoop (pairLoop N.monoidal.toTensorAssociator D.twist.hom (𝟙 _)) (D.mul ≫ D.comul) ≫
        outLoop (D.mul ≫ D.comul) (pairLoop N.monoidal.toTensorAssociator D.twist.hom (𝟙 _)) ≫
          D.dehnTwistIIInv := by
  have hR := rigidityLaw_of_isRibbon h
  have hB := biadjointLaw_of_isRibbon h
  have hII : D.dehnTwistIIInv = segmentLoopRight D D.twist.inv := by
    rw [← (segmentLoopLeft_eq_right h).2, segmentLoopLeft, ← middleCircle_eq]
    rfl
  set C := N.monoidal.tensorCompRight D.comul D.mul D.obj
  set φ := frobeniusatorRightIso D hR
  have hs : (slide φ D.assoc).hom = (iotaL h).hom ≫ C.hom ▷ D.mul := by
    simp [iotaL, φ, C]
  have hA : (α_ D.mul D.comul D.mul).inv ≫ D.dehnTwistIIInv ▷ D.mul ≫
      (α_ D.mul D.comul D.mul).hom ≫ (slide φ D.assoc).hom =
      (slide φ D.assoc).hom ≫ (C.inv ≫
        tensorMap₂ N.monoidal.tensor (rightTube D).inv (𝟙 (𝟙 D.obj)) ≫ C.hom) ▷ D.mul := by
    rw [hs, hII, reassoc_of% iotaL_segmentLoopRight h D.twist.inv, rightTube_inv_eq]
    simp
  have hE : D.mul ◁ (leftTube D).hom ≫ (slide φ D.assoc).hom =
      (slide φ D.assoc).hom ≫ (C.inv ≫
        tensorMap₂ N.monoidal.tensor (leftTube D).hom (𝟙 (𝟙 D.obj)) ≫ C.hom) ▷ D.mul := by
    rw [hs, reassoc_of% iotaL_leftTube h]
    simp
  rw [middle_slide φ D.assoc D.epsilonDagger D.epsilon
    (N.monoidal.rightTensorUnit D.epsilonDagger D.obj)
    (N.monoidal.rightTensorCounit D.epsilon D.obj)
    (open_slide_hom φ D.assoc D.epsilonDagger D.etaDagger hB.2.2.1.2 _
      (frobeniusatorRightInv_eq_openSeam D))
    (slide_hom_close φ D.assoc D.eta D.epsilon hB.1.1 _ (frobeniusatorRight_eq_closeSeam D))
    D.dehnTwistIIInv _ (isLinearRight_dehnTwistIIInv h) (leftTube D).hom _ _ hA hE,
    ← tensorMap₂_middle, hZ]
  have hl : inLoop (pairLoop N.monoidal.toTensorAssociator
        (pairLoop N.monoidal.toTensorAssociator D.twist.hom (𝟙 _)) (𝟙 (𝟙 D.obj)))
      (N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul) =
      outLoop (N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul)
        (pairLoop N.monoidal.toTensorAssociator D.twist.hom (𝟙 _)) := by
    rw [inLoop_comp₁, inLoop_assocApp, pairLoop_id, outLoop_whiskerRight,
      ← outLoop_tensor_first, ← outLoop_comp₂]
  rw [← Category.comp_id (𝟙 (𝟙 D.obj)), tensorMap₂_comp,
    ← Category.comp_id (𝟙 (𝟙 D.obj)), tensorMap₂_comp]
  simp only [Category.comp_id, tensorMap₂_inLoop_left, tensorMap₂_outLoop_left,
    comp_whiskerRight, outLoop_whiskerRight]
  rw [hl, hII, segmentLoopRight, ← outLoop_comp₂]
  simp only [bicategoricalComp, Category.assoc]
  rw [← inLoop_comp₁]
  erw [← inLoop_natural_assoc, ← outLoop_natural_assoc]
  simp [φ, frobeniusatorRightIso]

/-- **The left tube braids with the loop**, given the evaluation of a torus before `Δ`. -/
theorem leftTube_braid_of_rotated (h : D.IsRibbon) (hZ : IsHoleValue D) {b : Aut (torus D)}
    (hb : b.hom = D.dehnTwistA) :
    leftTube D * b * leftTube D = b * leftTube D * b := by
  set J := (joinTube D h).inv with hJdef
  have hJ : J = 𝟙 _ ⊗≫ D.comul ◁ D.dehnTwistIIInv ▷ D.mul ⊗≫ 𝟙 _ := by
    rw [hJdef, ← aut_inv_hom, joinTube, ← map_inv, joinHom, betweenHom_hom, aut_inv_hom,
      segmentTwist_inv]
    dsimp only [bicategoricalComp]
    bicategory
  have hA : D.dehnTwistA = holeLoop D.epsilonDagger D.epsilon J := dehnTwistA_eq D h
  have he : (leftTube D).hom =
      D.comul ◁ inLoop (pairLoop N.monoidal.toTensorAssociator D.twist.hom (𝟙 _)) D.mul := rfl
  have hx := braid_of_slide D.epsilonDagger D.epsilon J (leftTube D).hom (by
    calc _ = 𝟙 _ ⊗≫ D.comul ◁ (𝟙 (D.mul ≫ D.comul) ⊗≫ D.mul ◁ D.epsilonDagger ▷ D.comul ⊗≫
          (D.mul ≫ D.comul) ◁ D.dehnTwistIIInv ⊗≫ D.mul ◁ (leftTube D).hom ▷ D.comul ⊗≫
          D.dehnTwistIIInv ▷ (D.mul ≫ D.comul) ⊗≫ D.mul ◁ D.epsilon ▷ D.comul ⊗≫
          𝟙 (D.mul ≫ D.comul)) ▷ D.mul ⊗≫ 𝟙 _ := by
            rw [hJ]; generalize (leftTube D).hom = t; bicategory
      _ = 𝟙 _ ⊗≫ D.comul ◁ (outLoop (D.mul ≫ D.comul)
            (pairLoop N.monoidal.toTensorAssociator D.twist.hom (𝟙 _)) ≫ D.dehnTwistIIInv ≫
            inLoop (pairLoop N.monoidal.toTensorAssociator D.twist.hom (𝟙 _))
              (D.mul ≫ D.comul)) ▷ D.mul ⊗≫ 𝟙 _ := by
          rw [middle_segments h hZ, inLoop_natural, Category.assoc, ← inLoop_natural]
      _ = _ := by
          rw [hJ, he]
          simp only [outLoop, inLoop]
          bicategory)
  refine Iso.ext ?_
  simp only [aut_mul_hom, hb, hA]
  exact hx.symm

end BordismPresentation.MappingClass
