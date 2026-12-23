/-
The Kirby colour of a level as a twisted colour.
-/
import Canon.WRT.Pair
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.LevelKirbyShell
import Canon.Bridge.Proofs.BHMV.PairSum

/-!
# The Kirby colour of a level

The Kirby colour of a level in the other part of the library is the twisted colour of the level without
twists.

## Main results

* `Export.levelKirbyColour_eq_twistedColor`
-/

open Polynomial

noncomputable section

namespace Export

/-- The Kirby colour of a level is the colour of its colours without twists. -/
theorem levelKirbyColour_eq_twistedColor (p : ℕ) (a : ℂˣ) :
    Canon.Skein.levelKirbyColour a p = WRT.twistedColor a (WRT.levelColours p) 0 := by
  rw [WRT.twistedColor, WRT.sum_levelColours, Canon.Skein.levelKirbyColour, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Canon.ProductToSum.circleWeight]

end Export
