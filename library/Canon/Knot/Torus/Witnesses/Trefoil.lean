/-
The torus knots `T(∓3, 2)` of the 3-sphere are knotted: they are the trefoils.
-/
import Canon.Knot.Torus
import Canon.Knot.Standard
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.SphereCurveFamily
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.TrefoilKnotted
import Canon.Lemmas.Knot.TrefoilTorusKnot

/-!
# The torus knots `T(∓3, 2)` are not trivial

The trefoils of `ℝ³`, seen in the 3-sphere, are isotopic to the torus knots `T(-3, 2)` and
`T(3, 2)` (`Knot.TrefoilTorus.leftTrefoil_toSphere_isotopic_torusKnot` and
`Knot.TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot`, in
`Canon/Lemmas/Knot/TrefoilTorusKnot.lean`).  Since the trefoils are not isotopic to the plane
circle, these two torus knots are not isotopic to the unknot of the 3-sphere, the great circle
`Knot.unknot.toSphere`.

## Main results

* `Knot.TrefoilTorus.not_isotopic_torusKnot_neg_three_two_unknot`,
  `Knot.TrefoilTorus.not_isotopic_torusKnot_three_two_unknot`.
-/

open scoped Manifold

namespace Knot

namespace TrefoilTorus

/-- The torus knot `T(-3, 2)` is not isotopic to the unknot of the 3-sphere. -/
theorem not_isotopic_torusKnot_neg_three_two_unknot (h : Int.gcd (-3) 2 = 1) :
    ¬ (torusKnot (-3) 2 h).IsotopicB unknot.toSphere := fun hiso =>
  not_isotopic_leftTrefoil_unknot
    (Link.isotopic_toSphere_iff.1 ((leftTrefoil_toSphere_isotopic_torusKnot h).trans hiso))

/-- The torus knot `T(3, 2)` is not isotopic to the unknot of the 3-sphere. -/
theorem not_isotopic_torusKnot_three_two_unknot (h : Int.gcd 3 2 = 1) :
    ¬ (torusKnot 3 2 h).IsotopicB unknot.toSphere := fun hiso =>
  not_isotopic_rightTrefoil_unknot
    (Link.isotopic_toSphere_iff.1 ((rightTrefoil_toSphere_isotopic_torusKnot h).trans hiso))

end TrefoilTorus

end Knot
