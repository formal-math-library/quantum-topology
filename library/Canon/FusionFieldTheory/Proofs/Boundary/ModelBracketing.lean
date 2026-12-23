/-
Bracketings of labelled objects in the models of targets.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.LabelBracketings
import Canon.FusionFieldTheory.Proofs.Boundary.ModelTriples

/-!
# Bracketings in the models of targets

In the model of a target every tensor product of `x` and `y` is completed to an object over the
three labels `x`, `y`, `x`, so it gives the bracketings of these.

## Main results

* `FusionFieldTheory.Boundary.exists_modelBracketing`: a tensor product beside its first factor.
-/

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)

noncomputable section

namespace FusionFieldTheory.Boundary

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C))}

/-- **Bracketings in the model.** Every tensor product of `x` and `y` in the model of a target
gives the bracketings of `x`, `y`, `x`. -/
theorem exists_modelBracketing (hC : IsSymmetricMonoidalComplete C)
    {e x y m : LabelBicat hM oneLabel} {ue : TensorObj hM e e e} (hue : ue.swap = ue)
    (wm : TensorObj hM x y m) :
    ∃ (t : LabelBicat hM oneLabel) (wt : TensorObj hM m x t) (wt' : TensorObj hM x m t)
      (zt : TripleObj hM x y x), TripleObj.Bracketing zt wm wt wm.swap wt' ∧
      Nonempty (TensorObj.tensor ue wm.swap ≅
        (CategoryTheory.Prod.snd _ _).prod' (CategoryTheory.Prod.fst _ _) ⋙
          TensorObj.tensor ue wm) := by
  obtain ⟨q, hl, hr⟩ := exists_triple_of_pairs hC (wm.snd_eq.trans wm.swap.fst_eq.symm)
  exact exists_swapBracketing hue wm hl hr

end FusionFieldTheory.Boundary
