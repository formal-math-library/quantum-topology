/-
The monotone maps to `[N]` are a localization of the rows of intervals.
-/
import Canon.Lemmas.Checks.PointedMorita.LineRowChains
import Canon.Lemmas.FurtherNotions.GluedExcision.Models.ChainLocalization

/-!
# The localization of the rows of intervals of the line

The rows of intervals of the line over a chain of monotone maps to `[N]` form a preorder with weakly
contractible nerve.  So the monotone maps to `[N]` are the localization of the rows at the morphisms
that only enlarge the intervals.

## Main results

* `FactorizationHomology.LineRow.isLocalizationAt_toOver`
-/

open CategoryTheory SSet InfinityCat FurtherNotions.GluedExcision

namespace FactorizationHomology.LineRow

/-- **The monotone maps to `[N]` are the localization of the rows of intervals** at the morphisms
that only enlarge the intervals. -/
theorem isLocalizationAt_toOver (N : ℕ) :
    IsLocalizationAt (nerveEdges (vertical (toOver (N := N)))) (nerveMap (toOver (N := N))) :=
  isLocalizationAt_nerveMap_of_chainLift isContractible_nerve_chainLift

end FactorizationHomology.LineRow
