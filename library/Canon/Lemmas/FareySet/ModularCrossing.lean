/-
Crossing geodesics between rational cusps.
-/
import Canon.Lemmas.FareySet.Circular
import Canon.Lemmas.FareySet.Modular

/-!
# Crossing geodesics of the modular curves

## Main results

* `FareySet.Modular.crosses_infty_iff`: the vertical geodesic over `x` meets the half circle over the
  interval from `r` to `s` exactly when `x` lies inside the interval.
-/

namespace FareySet.Modular

/-- The geodesic from `x` to the point at infinity crosses the geodesic from `r` to `s` exactly when
`x` lies between `r` and `s`. -/
theorem crosses_infty_iff {x r s : ℚ} (h : r < s) :
    Crosses s(ofRat x, infty) s(ofRat r, ofRat s) ↔ r < x ∧ x < s := by
  simp only [crosses_iff, sbtw_iff, ofRat_lt_ofRat, ofRat_lt_infty, not_infty_lt]
  grind

end FareySet.Modular
