/-
Serre twists under a map of targets.
-/
import Canon.FusionFieldTheory.Proofs.Caps.SerreTwist
import Canon.FusionFieldTheory.Proofs.Extension.EvaluationMap

/-!
# Serre twists under a map of targets

A map of symmetric monoidal complete 2-fold Segal spaces carries a frame for twists to one and the
snake in it to the snake of the images. Evaluations, adjunctions and invertible 1-morphisms go to
such, so it carries Serre twists to Serre twists.

## Main definitions and results

* `FusionFieldTheory.Extension.targetTwistFrame`, `twistTargetIso`: the image of a frame and of
  its snake.
* `FusionFieldTheory.Extension.hasTwist_targetHom`: images of twists in a frame.
* `FusionFieldTheory.Extension.isSerreTwist_targetHom`: images of Serre twists.
-/

universe u

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {hC' : IsSymmetricMonoidalComplete C'} (G : C ⟶ C') {P : LabelBicat hC threeLabel}
  {x x' x₂ o m q t : LabelBicat hC oneLabel} (F : TwistFrame P x x' x₂ o m q t)

/-- The image of a frame for twists. -/
def targetTwistFrame : TwistFrame ((targetMap hC hC' G threeLabel).obj P)
    ((targetMap hC hC' G oneLabel).obj x) ((targetMap hC hC' G oneLabel).obj x')
    ((targetMap hC hC' G oneLabel).obj x₂) ((targetMap hC hC' G oneLabel).obj o)
    ((targetMap hC hC' G oneLabel).obj m) ((targetMap hC hC' G oneLabel).obj q)
    ((targetMap hC hC' G oneLabel).obj t) where
  pairing := targetTensor G F.pairing
  copyPairing := targetTensor G F.copyPairing
  unitLeft := targetTensor G F.unitLeft
  left := targetTensor G F.left
  right := targetTensor G F.right
  unitRight := targetTensor G F.unitRight
  obj_eq := (labelMap_obj_targetMap G _ P).trans (congrArg _ F.obj_eq)
  dual_eq := (labelMap_obj_targetMap G _ P).trans (congrArg _ F.dual_eq)
  copy_eq := (labelMap_obj_targetMap G _ P).trans (congrArg _ F.copy_eq)
  unit_eq := (labelMap_obj_targetMap G _ P).trans (congrArg _ F.unit_eq)
  fold_eq := (labelMap_obj_targetMap G _ P).trans (congrArg _ F.fold_eq)
  copyFold_eq := (labelMap_obj_targetMap G _ P).trans (congrArg _ F.copyFold_eq)
  all_eq := (labelMap_obj_targetMap G _ P).trans (congrArg _ F.all_eq)
  pairing_eq := (labelMap_obj_targetMap G _ P).trans (congrArg _ F.pairing_eq)
  copyPairing_eq := (labelMap_obj_targetMap G _ P).trans (congrArg _ F.copyPairing_eq)
  unitLeft_eq := (labelMap_obj_targetMap G _ P).trans (congrArg _ F.unitLeft_eq)
  left_eq := (labelMap_obj_targetMap G _ P).trans (congrArg _ F.left_eq)
  right_eq := (labelMap_obj_targetMap G _ P).trans (congrArg _ F.right_eq)
  unitRight_eq := (labelMap_obj_targetMap G _ P).trans (congrArg _ F.unitRight_eq)

/-- The image of the pairing read on the copy is the image pairing read on the image copy. -/
def copyEvTargetIso (k : m ⟶ o) (s : x₂ ⟶ x) :
    (targetHom (hC := hC) (hC' := hC') G rfl rfl).obj (F.copyEv k s) ≅
      (targetTwistFrame (hC' := hC') G F).copyEv ((targetHom G rfl rfl).obj k)
        ((targetHom G rfl rfl).obj s) :=
  (targetHomCompNat G rfl rfl rfl).app ((TensorObj.tensor F.copyPairing F.pairing).obj (𝟙 x', s),
      k) ≪≫
    Bicategory.whiskerRightIso
      ((tensorTargetIso G F.copyPairing F.pairing (targetTensor G F.copyPairing)
          (targetTensor G F.pairing) rfl rfl rfl rfl rfl rfl rfl rfl).app (𝟙 x', s) ≪≫
        TensorObj.tensorConstCongr (targetHomId G rfl) (Iso.refl _)) _

/-- The image of the snake is the snake of the images. -/
def twistTargetIso (L : o ⟶ m) (k : m ⟶ o) (s : x₂ ⟶ x) :
    (targetHom (hC := hC) (hC' := hC') G rfl rfl).obj (F.twist L k s) ≅
      (targetTwistFrame (hC' := hC') G F).twist ((targetHom G rfl rfl).obj L)
        ((targetHom G rfl rfl).obj k) ((targetHom G rfl rfl).obj s) :=
  (targetHomCompNat G rfl rfl rfl).app ((TensorObj.tensor F.unitLeft F.left).obj (L, 𝟙 x₂),
      (TensorObj.tensor F.right F.unitRight).obj (𝟙 x, F.copyEv k s)) ≪≫
    Bicategory.whiskerRightIso
      ((tensorTargetIso G F.unitLeft F.left (targetTensor G F.unitLeft)
          (targetTensor G F.left) rfl rfl rfl rfl rfl rfl rfl rfl).app (L, 𝟙 x₂) ≪≫
        TensorObj.tensorConstCongr (Iso.refl _) (targetHomId G rfl)) _ ≪≫
    Bicategory.whiskerLeftIso _
      ((tensorTargetIso G F.right F.unitRight (targetTensor G F.right)
          (targetTensor G F.unitRight) rfl rfl rfl rfl rfl rfl rfl rfl).app
          (𝟙 x, F.copyEv k s) ≪≫
        TensorObj.tensorConstCongr (targetHomId G rfl) (copyEvTargetIso G F k s))

variable {G F}

/-- **The image of a twist in a frame is a twist in the image frame.** -/
theorem hasTwist_targetHom {L : o ⟶ m} {k : m ⟶ o} {s : x₂ ⟶ x} {a : LabelBicat hC oneLabel}
    {e : x ⟶ a} {S : a ⟶ a} (h : F.HasTwist L k s e S) :
    (targetTwistFrame (hC' := hC') G F).HasTwist ((targetHom G rfl rfl).obj L)
      ((targetHom G rfl rfl).obj k) ((targetHom G rfl rfl).obj s) ((targetHom G rfl rfl).obj e)
      ((targetHom G rfl rfl).obj S) := by
  obtain ⟨⟨adj⟩, hev, hs, he, ⟨τ⟩⟩ := h
  exact ⟨⟨(targetMap hC hC' G oneLabel).mapAdjunction adj⟩,
    isEvaluation_targetHom G _ _ rfl rfl rfl rfl rfl (Iso.refl _) hev,
    isInvertible_targetHom G rfl rfl hs, isInvertible_targetHom G rfl rfl he,
    ⟨Bicategory.whiskerRightIso (twistTargetIso G F L k s).symm _ ≪≫
      ((targetHomCompNat G rfl rfl rfl).app (F.twist L k s, e)).symm ≪≫
      (targetHom G rfl rfl).mapIso τ ≪≫
      (targetHomCompNat G rfl rfl rfl).app (s, e ≫ S) ≪≫
      Bicategory.whiskerLeftIso _ ((targetHomCompNat G rfl rfl rfl).app (e, S))⟩⟩

/-- **Images of Serre twists are Serre twists.** -/
theorem isSerreTwist_targetHom {a : LabelBicat hC oneLabel} {a' : LabelBicat hC' oneLabel}
    (ha : (targetMap hC hC' G oneLabel).obj a = a') {S : a ⟶ a} (h : IsSerreTwist a S) :
    IsSerreTwist a' ((targetHom G ha ha).obj S) := by
  subst ha
  obtain ⟨P, x, x', x₂, o, m, q, t, F, L, k, s, e, h⟩ := h
  exact ⟨_, _, _, _, _, _, _, _, targetTwistFrame G F, _, _, _, _, hasTwist_targetHom h⟩

end FusionFieldTheory.Extension
