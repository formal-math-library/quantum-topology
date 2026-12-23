/-
The horoballs at the rational cusps of the upper half plane.
-/
import Canon.Lemmas.FareySet.Modular
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic

/-!
# Horoballs at the rational cusps

The rational numbers and infinity are the cusps of the upper half plane.  The height of a point over
a cusp tends to infinity along that cusp, and the horoballs are the sets of points above a height.

## Main definitions

* `FareySet.Modular.height c`: the height over the cusp `c`.
* `FareySet.Modular.horoballs c`: the neighbourhoods of the cusp `c` in the half plane.
-/

open Filter UpperHalfPlane

noncomputable section

namespace FareySet.Modular

/-- The height of a point of the half plane over the cusp `a / b` in lowest terms, which is the
imaginary part of its image under an element of the modular group that carries the cusp to
infinity. -/
def height (c : Cusp) (z : ℍ) : ℝ := z.im / ‖(vec c).2 * (z : ℂ) - (vec c).1‖ ^ 2

/-- The neighbourhoods of a cusp: the sets that contain a horoball there. -/
def horoballs (c : Cusp) : Filter ℍ := comap (height c) atTop

end FareySet.Modular

end
