/-
The generalized Dehn surgery coefficient of the hyperbolic structures on the complement of the
figure-eight knot.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Generalized Dehn surgery coefficients of the figure-eight knot

The complement of the figure-eight knot is glued from two ideal hyperbolic tetrahedra with shape
parameters `z` and `w` in the upper half plane, subject to the gluing equation
`z w (z - 1) (w - 1) = 1`. The logarithms `u = log (w (1 - z))` and `v = 2 log (z (1 - z))` of the
holonomies of the meridian and of the longitude vanish for the complete structure. When they are
linearly independent over the real numbers, the real numbers `p` and `q` with `p u + q v = 2 π i`
form the generalized Dehn surgery coefficient of the structure.

## Main definitions

* `Hyperbolic.IsFigureEightDehnSurgeryCoefficient z w d`: the pair `d` of real numbers is the
  generalized Dehn surgery coefficient of the structure with shape parameters `z` and `w`.
-/

open Complex

namespace Hyperbolic

/-- The pair `d = (p, q)` of real numbers is the generalized Dehn surgery coefficient of the
hyperbolic structure on the complement of the figure-eight knot that is glued from two ideal
hyperbolic tetrahedra with shape parameters `z` and `w`:

* the shape parameters lie in the upper half plane, as the shapes of ideal hyperbolic tetrahedra
  do;
* they satisfy the gluing equation `z w (z - 1) (w - 1) = 1`;
* the logarithms `u = log (w (1 - z))` and `v = 2 log (z (1 - z))` of the holonomies of the
  meridian and of the longitude are linearly independent over the real numbers, that is, `u` is
  not zero and `v / u` is not real;
* `p u + q v = 2 π i`.

See more: murakami-intro-volume-conjecture p.35
See more: thurston-gt3m-notes p.115
Convention: not only for small `u`: for all shapes `z`, `w` in the upper half plane `log` is the principal branch, the source's logarithm near the complete structure `z = w = (1 + √-3) / 2`, where `w (1 - z) = z (1 - z) = 1`; `u ≠ 0` small is asked as: `u`, `v` linearly independent over the reals. -/
def IsFigureEightDehnSurgeryCoefficient (z w : ℂ) (d : ℝ × ℝ) : Prop :=
  0 < z.im ∧ 0 < w.im ∧ z * w * (z - 1) * (w - 1) = 1 ∧
    LinearIndependent ℝ ![log (w * (1 - z)), 2 * log (z * (1 - z))] ∧
    d.1 * log (w * (1 - z)) + d.2 * (2 * log (z * (1 - z))) = 2 * Real.pi * I

end Hyperbolic
