/-
The area of a subset of the hyperbolic plane as an integral.
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure

/-!
# The hyperbolic area as an integral

The measure of a subset of the upper half-plane is the integral of `1 / y ^ 2` over its image in the
complex plane.

## Main result

* `ComplementaryLemmas.lintegral_inv_im_sq`
-/

open MeasureTheory UpperHalfPlane

namespace ComplementaryLemmas

/-- The hyperbolic area of a subset of the half-plane is the integral of `1 / y ^ 2`. -/
theorem lintegral_inv_im_sq (F : Set ℍ) :
    ∫⁻ z : ℂ in (↑) '' F, ENNReal.ofReal (1 / z.im ^ 2) = volume F := by
  rw [volume_eq_lintegral]
  refine lintegral_congr fun z => ?_
  rw [← Real.enorm_eq_ofReal (by positivity), enorm_eq_nnnorm, nnnorm_div, nnnorm_pow, nnnorm_one,
    div_pow, one_pow]

end ComplementaryLemmas
