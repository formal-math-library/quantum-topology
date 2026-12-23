/-
The second hexagon law for every input of the circle.
-/
import Canon.Lemmas.BordismPresentation.Model.AssociatorUnique
import Canon.Lemmas.BordismPresentation.Model.SecondHexagon

/-!
# The second hexagon law for the built data

The associator of an input of the circle is the class of regrouping and its braiding is a half
twist, so the second hexagon law holds for them.

## Main results

* `BordismPresentation.Model.BuildInput.IsCircleInput.hexagon'`: the second hexagon law.
-/

open CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat

noncomputable section

namespace BordismPresentation.Model.BuildInput.IsCircleInput

variable {I : BuildInput} (hI : I.IsCircleInput)
include hI

/-- **The built data satisfy the second hexagon law.** -/
theorem hexagon' : BalancedPseudomonoid.HexagonLaw' (BordismBicat 1).symmetric.hexagonators I.mul
    I.assoc I.braid := by
  obtain ⟨ι, κ, ⟨-, -, W, ι₀, hW, hWW, hιι⟩, -, σ, δ, hσ, -, hα, -, -, hβ, -⟩ := hI.circleCells
  obtain rfl := eq_of_heq hWW
  obtain rfl := eq_of_heq hιι
  obtain ⟨ιC, ιL, ιR, hM⟩ := exists_treeModels hW
  obtain ⟨P, F, hF, hFc, hP⟩ := exists_regroupDiffeo hM
  obtain ⟨h, hh, T, hT, hb⟩ := exists_eq_halfTwist_of_isCircleBraiding hW hβ
  refine secondHexagonLaw_circle hW hM hF hP hh hT I.assoc I.braid
    (assocClass_eq_regroup hW hσ hM hFc hP hα) (hb.trans ?_)
  exact (Class.vcomp_ofDiffeo T (absorbDiffeo legSwap _).symm).symm.trans
    (congrArg (fun e => Class.vcomp (Class.ofDiffeo T) e.inv) (inUnit_eq_mapCyl legSwap _).symm)

end BordismPresentation.Model.BuildInput.IsCircleInput
