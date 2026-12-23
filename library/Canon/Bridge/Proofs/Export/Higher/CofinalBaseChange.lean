import Canon.Bridge.Proofs.Export.Higher.Cofinal
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.SliceAlong

/-!
# Base changes of right fibrations

A base change of a right fibration is a right fibration.

## Main results

* `Export.isRightFibration_of_isPullback`: base changes of right fibrations.
-/

universe u

open CategoryTheory Limits

namespace Export

variable {S T X P : SSet.{u}} {g : P ⟶ X} {r : P ⟶ S} {q : X ⟶ T} {p : S ⟶ T}

/-- A base change of a right fibration is a right fibration. -/
theorem isRightFibration_of_isPullback (h : IsPullback g r q p)
    (hq : InfinityCat.IsRightFibration q) : InfinityCat.IsRightFibration r :=
  (isRightFibration_iff_o r).2 (((isRightFibration_iff_o q).1 hq).of_isPullback h)

end Export
