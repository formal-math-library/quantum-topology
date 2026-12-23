/-
The input of the circle exists.
-/
import Canon.Lemmas.BordismPresentation.Model.CofoldExists
import Canon.Lemmas.BordismPresentation.Model.FoldExists.Exists

/-!
# Existence of the input of the circle

Every surface with a non-empty end has a fold over its reverse, so the standard models and cells
of the circle with their folds and cofolds make an input of the circle.

## Main results

* `BordismPresentation.Model.exists_isCircleInput`: the input exists.
-/

noncomputable section

namespace BordismPresentation.Model

/-- An input of the circle exists. -/
theorem exists_isCircleInput : ∃ I : BuildInput, I.IsCircleInput :=
  exists_isCircleInput_of_foldMaps fun S h =>
    haveI := h
    Fold.exists_isFoldMap S

end BordismPresentation.Model
