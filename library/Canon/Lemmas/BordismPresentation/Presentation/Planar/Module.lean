/-
The torus is a map of modules.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Elements
import Canon.Lemmas.BordismPresentation.Presentation.Planar.Lantern
import Canon.Lemmas.BordismPresentation.Presentation.Planar.Slide
import Canon.Lemmas.BordismPresentation.Presentation.Planar.TensorWhisker
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The torus as a map of modules

In a ribbon object the torus `T = Δ ≫ m` slides through the pants from the output to either input:
`iotaR : m ≫ T ≅ (1 ⊗ T) ≫ m` by the left Frobeniusator and the associator, and
`iotaL : m ≫ T ≅ (T ⊗ 1) ≫ m` by the right one.  Both carry `ε` and `ε†`.  `iotaR` carries the
segment twist of `m ≫ Δ` to the first tube of the torus at the second input and keeps the second
tube; `iotaL` carries the segment twist made with the right Frobeniusator to the second tube of
the torus at the first input and keeps the first tube.

## Main definitions

* `BordismPresentation.Planar.iotaR`, `iotaL`.
* `BordismPresentation.Planar.segmentLoopLeft`, `segmentLoopRight`: a loop on the middle circle of
  the opened `m ≫ Δ`, for the two Frobeniusators.

## Main results

* `iotaR_epsilon`, `epsilonDagger_iotaR`, `iotaR_segmentTwist`, `iotaR_rightTube`.
* `iotaL_epsilon`, `epsilonDagger_iotaL`, `iotaL_segmentLoopRight`, `iotaL_leftTube`,
  `iotaL_rightTube`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Planar

open MappingClass

variable {N : SymMonBicat.{w, v, u}} {D : ModularObjectData N}

variable (D) in
/-- The left Frobeniusator as an isomorphism. -/
def frobeniusatorLeftIso (h : D.RigidityLaw) :
    N.monoidal.tensorHom (𝟙 D.obj) D.comul ≫ N.monoidal.assocInvApp D.obj D.obj D.obj ≫
      N.monoidal.tensorHom D.mul (𝟙 D.obj) ≅ D.mul ≫ D.comul :=
  ⟨D.frobeniusatorLeft, D.frobeniusatorLeftInv, h.1.1, h.1.2⟩

variable (D) in
/-- The right Frobeniusator as an isomorphism. -/
def frobeniusatorRightIso (h : D.RigidityLaw) :
    N.monoidal.tensorHom D.comul (𝟙 D.obj) ≫ N.monoidal.assocApp D.obj D.obj D.obj ≫
      N.monoidal.tensorHom (𝟙 D.obj) D.mul ≅ D.mul ≫ D.comul :=
  ⟨D.frobeniusatorRight, D.frobeniusatorRightInv, h.2.1, h.2.2⟩

variable (D) in
/-- The loop `x` on the middle circle, read on `m ≫ Δ` by the left Frobeniusator. -/
abbrev segmentLoopLeft (x : 𝟙 D.obj ⟶ 𝟙 D.obj) : D.mul ≫ D.comul ⟶ D.mul ≫ D.comul :=
  D.frobeniusatorLeftInv ≫
    N.monoidal.tensorHom (𝟙 D.obj) D.comul ◁
      inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 _)
        (pairLoop N.monoidal.toTensorAssociator x (𝟙 (𝟙 D.obj))))
        (N.monoidal.assocInvApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom D.mul (𝟙 D.obj)) ≫
      D.frobeniusatorLeft

variable (D) in
/-- The loop `x` on the middle circle, read on `m ≫ Δ` by the right Frobeniusator. -/
abbrev segmentLoopRight (x : 𝟙 D.obj ⟶ 𝟙 D.obj) : D.mul ≫ D.comul ⟶ D.mul ≫ D.comul :=
  D.frobeniusatorRightInv ≫
    N.monoidal.tensorHom D.comul (𝟙 D.obj) ◁
      inLoop (pairLoop N.monoidal.toTensorAssociator
        (pairLoop N.monoidal.toTensorAssociator (𝟙 (𝟙 D.obj)) x) (𝟙 _))
        (N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul) ≫
      D.frobeniusatorRight

variable (D) in
/-- II is the loop `θ` on the middle circle. -/
theorem dehnTwistII_eq : D.dehnTwistII = segmentLoopLeft D D.twist.hom := by
  simp only [segmentLoopLeft, ModularObjectData.dehnTwistII, inLoop_comp₁, inLoop_assocInvApp,
    outLoop_whiskerRight]
  simp only [ModularObjectData.middleCircle, inLoop, pairLoop, ModularObjectData.factorLoop]
  bicategory

variable (h : D.IsRibbon)

/-- The torus slides through `m` to the second input. -/
def iotaR : D.mul ≫ torus D ≅ N.monoidal.tensorHom (𝟙 D.obj) (torus D) ≫ D.mul :=
  slide (frobeniusatorLeftIso D (rigidityLaw_of_isRibbon h)) (Pseudomonoid.assocInv D.mul D.assoc)
      ≪≫
    whiskerRightIso (N.monoidal.tensorCompLeft D.obj D.comul D.mul).symm D.mul

/-- The torus slides through `m` to the first input. -/
def iotaL : D.mul ≫ torus D ≅ N.monoidal.tensorHom (torus D) (𝟙 D.obj) ≫ D.mul :=
  slide (frobeniusatorRightIso D (rigidityLaw_of_isRibbon h)) D.assoc ≪≫
    whiskerRightIso (N.monoidal.tensorCompRight D.comul D.mul D.obj).symm D.mul

/-- `iotaR` carries `ε`. -/
theorem iotaR_epsilon :
    (iotaR h).hom ≫ (tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) D.epsilon ≫
        (N.monoidal.tensorIdIso D.obj D.obj).hom) ▷ D.mul ≫ (λ_ D.mul).hom =
      D.mul ◁ D.epsilon ≫ (ρ_ D.mul).hom := by
  have hB := biadjointLaw_of_isRibbon h
  rw [← slide_hom_close (frobeniusatorLeftIso D (rigidityLaw_of_isRibbon h)) _ D.eta D.epsilon
      hB.1.1
    (N.monoidal.leftTensorCounit D.obj D.epsilon) (frobeniusatorLeft_eq_closeSeam D)]
  simp [iotaR, TensorAssociator.leftTensorCounit]

/-- `iotaR` carries `ε†`. -/
theorem epsilonDagger_iotaR :
    (ρ_ D.mul).inv ≫ D.mul ◁ D.epsilonDagger ≫ (iotaR h).hom =
      (λ_ D.mul).inv ≫ ((N.monoidal.tensorIdIso D.obj D.obj).inv ≫
        tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) D.epsilonDagger) ▷ D.mul := by
  have hB := biadjointLaw_of_isRibbon h
  have e := open_slide_hom (frobeniusatorLeftIso D (rigidityLaw_of_isRibbon h)) _ D.epsilonDagger
      D.etaDagger
    hB.2.2.1.2 (N.monoidal.leftTensorUnit D.obj D.epsilonDagger)
    (frobeniusatorLeftInv_eq_openSeam D)
  simp only [iotaR, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom]
  rw [reassoc_of% e, ← comp_whiskerRight]
  simp [TensorAssociator.leftTensorUnit]

/-- `iotaR` carries a segment loop to the first tube of the torus at the second input. -/
theorem iotaR_segmentLoopLeft (x : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    (α_ D.mul D.comul D.mul).inv ≫ segmentLoopLeft D x ▷ D.mul ≫
        (α_ D.mul D.comul D.mul).hom ≫ (iotaR h).hom =
      (iotaR h).hom ≫ tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj))
        (D.comul ◁ inLoop (pairLoop N.monoidal.toTensorAssociator x (𝟙 (𝟙 D.obj))) D.mul) ▷
          D.mul := by
  have e := slide_loop (frobeniusatorLeftIso D (rigidityLaw_of_isRibbon h))
    (Pseudomonoid.assocInv D.mul D.assoc)
    (pairLoop N.monoidal.toTensorAssociator (𝟙 _)
      (pairLoop N.monoidal.toTensorAssociator x (𝟙 (𝟙 D.obj))))
  simp only [iotaR, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  rw [show segmentLoopLeft D x = (frobeniusatorLeftIso D (rigidityLaw_of_isRibbon h)).inv ≫ _ ≫
    (frobeniusatorLeftIso D (rigidityLaw_of_isRibbon h)).hom from rfl, reassoc_of% e,
    tensorMap₂_whiskerLeft_right, tensorMap₂_inLoop_right]
  simp

/-- `iotaR` carries II to the first tube of the torus at the second input. -/
theorem iotaR_segmentTwist :
    (α_ D.mul D.comul D.mul).inv ≫ D.dehnTwistII ▷ D.mul ≫
        (α_ D.mul D.comul D.mul).hom ≫ (iotaR h).hom =
      (iotaR h).hom ≫
        tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (leftTube D).hom ▷ D.mul := by
  rw [dehnTwistII_eq, iotaR_segmentLoopLeft]
  rfl

/-- `iotaR` keeps a loop on the second tube. -/
theorem iotaR_secondTube (y : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    D.mul ◁ (D.comul ◁ inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 (𝟙 D.obj)) y) D.mul) ≫
        (iotaR h).hom =
      (iotaR h).hom ≫ tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj))
        (D.comul ◁ inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 (𝟙 D.obj)) y) D.mul) ▷
          D.mul := by
  have e := slide_outLoop_of_move (frobeniusatorLeftIso D (rigidityLaw_of_isRibbon h))
    (Pseudomonoid.assocInv D.mul D.assoc)
    (pairLoop N.monoidal.toTensorAssociator (𝟙 _) y)
    (pairLoop N.monoidal.toTensorAssociator (𝟙 _)
      (pairLoop N.monoidal.toTensorAssociator (𝟙 _) y)) (by
      rw [outLoop_comp₂, outLoop_tensor_second, inLoop_comp₁, inLoop_assocInvApp, pairLoop_id,
        outLoop_whiskerRight])
  simp only [iotaR, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% e, tensorMap₂_whiskerLeft_right, tensorMap₂_inLoop_right]
  simp

/-- `iotaR` keeps the second tube. -/
theorem iotaR_rightTube :
    D.mul ◁ (rightTube D).hom ≫ (iotaR h).hom =
      (iotaR h).hom ≫
        tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 D.obj)) (rightTube D).hom ▷ D.mul :=
  iotaR_secondTube h _

/-- `iotaL` carries `ε`. -/
theorem iotaL_epsilon :
    (iotaL h).hom ≫ (tensorMap₂ N.monoidal.tensor D.epsilon (𝟙 (𝟙 D.obj)) ≫
        (N.monoidal.tensorIdIso D.obj D.obj).hom) ▷ D.mul ≫ (λ_ D.mul).hom =
      D.mul ◁ D.epsilon ≫ (ρ_ D.mul).hom := by
  have hB := biadjointLaw_of_isRibbon h
  rw [← slide_hom_close (frobeniusatorRightIso D (rigidityLaw_of_isRibbon h)) _ D.eta D.epsilon
      hB.1.1
    (N.monoidal.rightTensorCounit D.epsilon D.obj) (frobeniusatorRight_eq_closeSeam D)]
  simp [iotaL, TensorAssociator.rightTensorCounit]

/-- `iotaL` carries `ε†`. -/
theorem epsilonDagger_iotaL :
    (ρ_ D.mul).inv ≫ D.mul ◁ D.epsilonDagger ≫ (iotaL h).hom =
      (λ_ D.mul).inv ≫ ((N.monoidal.tensorIdIso D.obj D.obj).inv ≫
        tensorMap₂ N.monoidal.tensor D.epsilonDagger (𝟙 (𝟙 D.obj))) ▷ D.mul := by
  have hB := biadjointLaw_of_isRibbon h
  have e := open_slide_hom (frobeniusatorRightIso D (rigidityLaw_of_isRibbon h)) _ D.epsilonDagger
      D.etaDagger
    hB.2.2.1.2 (N.monoidal.rightTensorUnit D.epsilonDagger D.obj)
    (frobeniusatorRightInv_eq_openSeam D)
  simp only [iotaL, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom]
  rw [reassoc_of% e, ← comp_whiskerRight]
  simp [TensorAssociator.rightTensorUnit]

/-- `iotaL` carries a segment loop to the second tube of the torus at the first input. -/
theorem iotaL_segmentLoopRight (x : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    (α_ D.mul D.comul D.mul).inv ≫ segmentLoopRight D x ▷ D.mul ≫
        (α_ D.mul D.comul D.mul).hom ≫ (iotaL h).hom =
      (iotaL h).hom ≫ tensorMap₂ N.monoidal.tensor
        (D.comul ◁ inLoop (pairLoop N.monoidal.toTensorAssociator (𝟙 (𝟙 D.obj)) x) D.mul)
          (𝟙 (𝟙 D.obj)) ▷ D.mul := by
  have e := slide_loop (frobeniusatorRightIso D (rigidityLaw_of_isRibbon h)) D.assoc
    (pairLoop N.monoidal.toTensorAssociator
      (pairLoop N.monoidal.toTensorAssociator (𝟙 (𝟙 D.obj)) x) (𝟙 _))
  simp only [iotaL, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  rw [show segmentLoopRight D x = (frobeniusatorRightIso D (rigidityLaw_of_isRibbon h)).inv ≫ _ ≫
    (frobeniusatorRightIso D (rigidityLaw_of_isRibbon h)).hom from rfl, reassoc_of% e,
    tensorMap₂_whiskerLeft_left, tensorMap₂_inLoop_left]
  simp

/-- `iotaL` keeps a loop on the first tube. -/
theorem iotaL_firstTube (x : 𝟙 D.obj ⟶ 𝟙 D.obj) :
    D.mul ◁ (D.comul ◁ inLoop (pairLoop N.monoidal.toTensorAssociator x (𝟙 (𝟙 D.obj))) D.mul) ≫
        (iotaL h).hom =
      (iotaL h).hom ≫ tensorMap₂ N.monoidal.tensor
        (D.comul ◁ inLoop (pairLoop N.monoidal.toTensorAssociator x (𝟙 (𝟙 D.obj))) D.mul)
          (𝟙 (𝟙 D.obj)) ▷ D.mul := by
  have e := slide_outLoop_of_move (frobeniusatorRightIso D (rigidityLaw_of_isRibbon h)) D.assoc
    (pairLoop N.monoidal.toTensorAssociator x (𝟙 _))
    (pairLoop N.monoidal.toTensorAssociator
      (pairLoop N.monoidal.toTensorAssociator x (𝟙 _)) (𝟙 _)) (by
      rw [outLoop_comp₂, outLoop_tensor_first, inLoop_comp₁, inLoop_assocApp, pairLoop_id,
        outLoop_whiskerRight])
  simp only [iotaL, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% e, tensorMap₂_whiskerLeft_left, tensorMap₂_inLoop_left]
  simp

/-- `iotaL` keeps the first tube. -/
theorem iotaL_leftTube :
    D.mul ◁ (leftTube D).hom ≫ (iotaL h).hom =
      (iotaL h).hom ≫
        tensorMap₂ N.monoidal.tensor (leftTube D).hom (𝟙 (𝟙 D.obj)) ▷ D.mul :=
  iotaL_firstTube h _

/-- `iotaL` carries the second tube to the twist of the second tube of the torus at the first
input together with the second input. -/
theorem iotaL_rightTube :
    D.mul ◁ (rightTube D).hom ≫ (iotaL h).hom =
      (iotaL h).hom ≫
        (N.monoidal.tensorCompRight D.comul D.mul D.obj).hom ▷ D.mul ≫
        (α_ _ _ _).hom ≫
          N.monoidal.tensorHom D.comul (𝟙 D.obj) ◁ lastPair D.mul D.assoc D.twist ≫
        (α_ _ _ _).inv ≫
        (N.monoidal.tensorCompRight D.comul D.mul D.obj).inv ▷ D.mul := by
  have e := slide_outLoop (frobeniusatorRightIso D (rigidityLaw_of_isRibbon h)) D.assoc
    (pairLoop N.monoidal.toTensorAssociator (𝟙 _) D.twist.hom)
  have hl : D.assoc.hom ≫ (α_ _ _ _).inv ≫
      outLoop (N.monoidal.assocApp D.obj D.obj D.obj ≫ N.monoidal.tensorHom (𝟙 D.obj) D.mul)
        (pairLoop N.monoidal.toTensorAssociator (𝟙 _) D.twist.hom) ▷ D.mul ≫
      (α_ _ _ _).hom ≫ D.assoc.inv = lastPair D.mul D.assoc D.twist := by
    rw [lastPair, atLeft, rightInner, tensorMap₂_outLoop_right, outLoop_comp₂]
    simp
  rw [hl] at e
  simp only [iotaL, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  erw [reassoc_of% e]
  simp

end BordismPresentation.Planar
