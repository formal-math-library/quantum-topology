/-
The bracketing of the three objects of sign one read backwards.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ExchangeData

/-!
# Three objects read backwards

At sign one the strand is the last of three objects and the elbow pairs the first two, so read
backwards they are bracketed with the outer tensor products exchanged. Their images over no labels
are the unit as soon as that of the last one is.

## Main results

* `FusionFieldTheory.Extension.bracketing_reverseTriple`: **the bracketing read backwards.**
* `FusionFieldTheory.Extension.obj_zeroImage`: images over no labels.
-/

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.Extension

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}

/-- Three labels read backwards. -/
abbrev reverseLabels : threeLabel ⟶ threeLabel := SegalGamma.ofFun ![3, 2, 1]

variable (M : LabelBicat hC threeLabel)

/-- Three objects read backwards. -/
def reverseTriple : TripleObj hC ((labelMap hC lastLabel).obj M) ((labelMap hC midLabel).obj M)
    ((labelMap hC headLabel).obj M) where
  triple := (labelMap hC reverseLabels).obj M
  head_eq := (labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) M).symm
  mid_eq := (labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) M).symm
  last_eq := (labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) M).symm

/-- The last two objects, the last first. -/
abbrev reverseLeft : TensorObj hC ((labelMap hC lastLabel).obj M) ((labelMap hC midLabel).obj M)
    ((labelMap hC lastTwoLabel).obj M) :=
  imageTensor M (reverseLabels ≫ headPair) (SegalGamma.hom_ext (by decide +revert))
    (SegalGamma.hom_ext (by decide +revert)) (SegalGamma.hom_ext (by decide +revert))

/-- The first two objects, the second first. -/
abbrev reverseRight : TensorObj hC ((labelMap hC midLabel).obj M) ((labelMap hC headLabel).obj M)
    ((labelMap hC firstTwoLabel).obj M) :=
  imageTensor M (reverseLabels ≫ lastPair) (SegalGamma.hom_ext (by decide +revert))
    (SegalGamma.hom_ext (by decide +revert)) (SegalGamma.hom_ext (by decide +revert))

/-- **Read backwards, three objects are bracketed by the outer tensor products exchanged.** -/
theorem bracketing_reverseTriple :
    TripleObj.Bracketing (reverseTriple M) (reverseLeft M) (outerRightTensor M).swap
      (reverseRight M) (outerLeftTensor M).swap where
  left := (labelMap_obj_comp hC (g := reverseLabels) (g' := headPair) rfl M).symm
  outerLeft := (labelMap_obj_comp hC (g := reverseLabels) (g' := foldHead)
    (h := foldLast ≫ TensorObj.swapLabel) (SegalGamma.hom_ext (by decide +revert)) M).symm.trans
      (labelMap_obj_comp hC (g := foldLast) (g' := TensorObj.swapLabel) rfl M)
  right := (labelMap_obj_comp hC (g := reverseLabels) (g' := lastPair) rfl M).symm
  outerRight := (labelMap_obj_comp hC (g := reverseLabels) (g' := foldLast)
    (h := foldHead ≫ TensorObj.swapLabel) (SegalGamma.hom_ext (by decide +revert)) M).symm.trans
      (labelMap_obj_comp hC (g := foldHead) (g' := TensorObj.swapLabel) rfl M)

variable {U : ∀ m : SegalGamma, LabelBicat hC m}
  (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC g).obj (U m) = U m')

variable {M} in
include hU in
/-- When the unit image of the last object is the unit, so are all images over no labels. -/
theorem obj_zeroImage (hzero : (labelMap hC unitLabel).obj ((labelMap hC lastLabel).obj M) =
      U oneLabel) {k : SegalGamma} (g : threeLabel ⟶ k) (t : threeLabel ⟶ noLabel)
    (z : noLabel ⟶ k) (h : t ≫ z = g) : (labelMap hC g).obj M = U k := by
  have e : (labelMap hC t).obj M = U noLabel := by
    rw [← hU (gammaToZero 1), ← hzero, ← labelMap_obj_comp hC rfl, ← labelMap_obj_comp hC rfl]
    exact congrArg (fun q ↦ (labelMap hC q).obj M)
      (SegalGamma.hom_ext fun i ↦ Subsingleton.elim (α := Fin 1) _ _)
  rw [labelMap_obj_comp hC h, e, hU]

end FusionFieldTheory.Extension
