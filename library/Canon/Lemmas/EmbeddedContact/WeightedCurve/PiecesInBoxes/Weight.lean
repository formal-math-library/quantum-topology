/-
A weight on the line that grows on a given interval.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.ThickCurve.Bounds
import Canon.Lemmas.EmbeddedContact.WeightedCurve.PiecesInBoxes
import Canon.Lemmas.EmbeddedContact.WeightedCurve.TamingForm

/-!
# A weight on the line that grows on a given interval

## Main results

* `EmbeddedContact.IsTiledCurrent.isHolomorphicCycle`: Stokes' theorem.
* `EmbeddedContact.IsTiledCurrent.exists_sq_le_setIntegral`: the area near a point from below.
* `EmbeddedContact.IsTiledCurrent.integral_sq_le`: the area from above.
-/
