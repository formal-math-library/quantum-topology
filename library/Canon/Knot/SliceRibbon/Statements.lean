/-
The slice-ribbon conjecture and its proved cases.
-/
import Canon.Knot.BridgeNumber
import Canon.Knot.Pretzel
import Canon.Knot.RibbonKnot
import Canon.Knot.Sphere

/-!
# The slice-ribbon conjecture

Fox asked whether every smoothly slice knot is ribbon.  Lisca answered this for two-bridge knots
and Greene and Jabuka for pretzel knots with three odd parameters.

## Main statements

* `Knot.isRibbonKnot_of_isSlice`: the conjecture.
* `Knot.isRibbonKnot_of_isSlice_of_bridgeNumber_le_two`: knots of bridge number at most two.
* `Knot.isSlice_iff_isRibbonKnot_of_isPretzel`: pretzel knots with three odd parameters.
-/

open scoped Manifold
open Metric

namespace Knot

/-- **Fox's slice-ribbon conjecture**: every smoothly slice knot in the three-sphere bounds a
ribbon disc in the four-ball.

Catalogue: qt-thm-w-fox-s-slice-ribbon-conjecture
First proved or stated (we believe): Fox (1962), Some problems in knot theory. -/
theorem isRibbonKnot_of_isSlice (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : IsSlice K) : IsRibbonKnot K :=
  sorry

/-- **Lisca's theorem**: a knot in the three-sphere that is smoothly isotopic to a knot of `ℝ³` of
bridge number at most two, so to a two-bridge knot or the unknot, is ribbon if it is smoothly
slice.

Catalogue: qt-thm-w-lisca-smoothly-slice-two-bridge-knots-are-ribbon
First proved or stated (we believe): Lisca (2007), Lens spaces, rational balls and the ribbon conjecture. -/
theorem isRibbonKnot_of_isSlice_of_bridgeNumber_le_two
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hiso : K.IsotopicB K₀.toSphere) (hbridge : bridgeNumber K₀ ≤ 2) (hK : IsSlice K) :
    IsRibbonKnot K :=
  sorry

/-- **The theorem of Greene and Jabuka**: a pretzel knot `P(p, q, r)` with odd `p`, `q` and `r` is
smoothly slice exactly when it is ribbon.

Catalogue: qt-thm-w-slice-implies-ribbon-for-three-strand-pretzel-kn
First proved or stated (we believe): Greene, Jabuka (2007), The slice-ribbon conjecture for 3-stranded pretzel knots [all parameters of absolute value at least 3]; Lisca (2007), Lens spaces, rational balls and the ribbon conjecture [cases with a parameter ±1, which are 2-bridge knots]. -/
theorem isSlice_iff_isRibbonKnot_of_isPretzel {p q r : ℤ} (hp : Odd p) (hq : Odd q) (hr : Odd r)
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : IsPretzel [p, q, r] K) : IsSlice K ↔ IsRibbonKnot K :=
  sorry

end Knot
