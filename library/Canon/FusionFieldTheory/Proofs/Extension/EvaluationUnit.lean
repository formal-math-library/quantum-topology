/-
Bending before an evaluation whose end is the image of its pair over no labels.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.DualityTransport

/-!
# Bending before an evaluation at the unit

When the end of an evaluation is the unit image of the pair it starts at, the triple of the unit
and the pair brackets the pair, so bending before the evaluation beside any pair with the second
object of the evaluation in second place is an equivalence.

## Main results

* `FusionFieldTheory.Extension.isEquivalence_bendBefore_unit_end`: **the equivalence.**
-/

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

universe u

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}

/-- **Bending before an evaluation ending at the image of its pair over no labels is an
equivalence**, beside any pair with its second object in second place. -/
theorem isEquivalence_bendBefore_unit_end {y x m e s t : LabelBicat hC oneLabel}
    {wy : TensorObj hC y x m} {ev : m ⟶ e} (h : IsEvaluation wy ev)
    (he : (labelMap hC (SegalGamma.ofFun ![0, 0] : twoLabel ⟶ oneLabel)).obj wy.pair = e)
    (w : TensorObj hC s x t) : (TensorObj.bendBefore w wy ev).IsEquivalence := by
  have sub : ∀ {l : SegalGamma} {f : twoLabel ⟶ l} {g : l ⟶ oneLabel} {h : twoLabel ⟶ oneLabel}
      {d : LabelBicat hC oneLabel}, f ≫ g = h → (labelMap hC h).obj wy.pair = d →
        (labelMap hC g).obj ((labelMap hC f).obj wy.pair) = d :=
    fun hf hd => (labelMap_obj_comp hC hf _).symm.trans hd
  let pB : TensorObj hC e y y :=
    ⟨(labelMap hC (SegalGamma.ofFun ![2, 0] : twoLabel ⟶ twoLabel)).obj wy.pair,
      sub (SegalGamma.hom_ext (by decide +revert)) he,
      sub (SegalGamma.hom_ext (by decide +revert)) wy.fst_eq,
      sub (SegalGamma.hom_ext (by decide +revert)) wy.fst_eq⟩
  let pBm : TensorObj hC e m m :=
    ⟨(labelMap hC (SegalGamma.ofFun ![2, 2] : twoLabel ⟶ twoLabel)).obj wy.pair,
      sub (SegalGamma.hom_ext (by decide +revert)) he,
      sub (SegalGamma.hom_ext (by decide +revert)) wy.fold_eq,
      sub (SegalGamma.hom_ext (by decide +revert)) wy.fold_eq⟩
  let pbo : TensorObj hC e e e :=
    ⟨(labelMap hC (SegalGamma.ofFun ![0, 0] : twoLabel ⟶ twoLabel)).obj wy.pair,
      sub (SegalGamma.hom_ext (by decide +revert)) he,
      sub (SegalGamma.hom_ext (by decide +revert)) he,
      sub (SegalGamma.hom_ext (by decide +revert)) he⟩
  let z : TripleObj hC e y x :=
    ⟨(labelMap hC (SegalGamma.ofFun ![2, 3] : twoLabel ⟶ threeLabel)).obj wy.pair,
      sub (SegalGamma.hom_ext (by decide +revert)) he,
      sub (SegalGamma.hom_ext (by decide +revert)) wy.fst_eq,
      sub (SegalGamma.hom_ext (by decide +revert)) wy.snd_eq⟩
  have hz : TripleObj.Bracketing z pB wy wy pBm :=
    ⟨(labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) _).symm,
      ((labelMap_obj_comp hC (h := 𝟙 twoLabel) (SegalGamma.hom_ext (by decide +revert))
        _).symm).trans (obj_idLabel _),
      ((labelMap_obj_comp hC (h := 𝟙 twoLabel) (SegalGamma.hom_ext (by decide +revert))
        _).symm).trans (obj_idLabel _),
      (labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) _).symm⟩
  refine h.isEquivalence_bendBefore w wy hz (pbo := pbo) (jb := 𝟙 e) (isInvertible_id e)
    ((TensorObj.unitLeftIso
      (o := (labelMap hC (SegalGamma.ofFun (m' := 0) ![0, 0] : twoLabel ⟶ noLabel)).obj wy.pair)
      pBm pbo ?_ ?_ ?_ ?_ ?_).app ev).symm
  · exact (congrArg (labelMap hC inrLabel).obj wy.fold_eq.symm).trans
      (labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) _).symm
  · exact (congrArg (labelMap hC inrLabel).obj he.symm).trans
      (labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) _).symm
  · exact (congrArg (labelMap hC (gammaToZero 1)).obj wy.fold_eq.symm).trans
      (labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) _).symm
  · exact (congrArg (labelMap hC (gammaToZero 1)).obj he.symm).trans
      (labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) _).symm
  · exact sub (SegalGamma.hom_ext (by decide +revert)) he

end FusionFieldTheory.Extension
