/-
The great circle of the 3-sphere is a tame knot.
-/
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.Knot.SolidTorusPattern

/-!
# The great circle is tame

The branch circle `w = 0` of the model branched coverings of the 3-sphere is the core of the
standard tube, so it is a tame knot.

## Main results

* `Sphere3.isTame_greatCircle`: `Sphere3.greatCircle` is tame.
-/

namespace Sphere3

/-- The great circle `w = 0` of the 3-sphere is tame: it is the core of the standard tube. -/
theorem isTame_greatCircle : Knot.IsTame greatCircle :=
  Knot.IsTame.of_isEmbedding Knot.Pattern.isEmbedding_sphereTube Knot.Pattern.sphereTube_image_core

end Sphere3
