/-
Over the Gaussian integers at `ω = i` scalars act faithfully on the empty surface.
-/
import Canon.Lemmas.ClarkMorrisonWalker.TwistedSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Faithfulness of the scalars at `ω = i`

The twisted colour sum with values in the complex numbers, discs of the positive colour weighing
the inverse square root of two, is one at the empty surface.  So the local relations over the
Gaussian integers at `ω = i` are consistent in the strongest sense: no scalar but zero kills the
empty surface.

## Main results

* `ClarkMorrisonWalker.DisCob.gradedTwist_of_smul`: a multiple of a closed surface that vanishes.
* `ClarkMorrisonWalker.DisCob.smul_id_empty_eq_zero_iff`: faithfulness.
-/

noncomputable section

namespace ClarkMorrisonWalker

open CategoryTheory

namespace Twist

/-- The inverse square root of two. -/
def rootHalf : ℂˣ :=
  (Units.mk0 ((Real.sqrt 2 : ℝ) : ℂ) (by simp))⁻¹

/-- Twice its square is one. -/
theorem two_mul_rootHalf_sq : 2 * ((rootHalf : ℂ) * rootHalf) = 1 := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [rootHalf, Units.val_inv_eq_inv_val, Units.val_mk0, ← mul_inv, h]
  norm_num

/-- The imaginary unit among the units of the complex numbers. -/
def imaginaryUnit : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

/-- Its square is minus one. -/
theorem imaginaryUnit_mul_self : imaginaryUnit * imaginaryUnit = -1 :=
  Units.ext (by simp [imaginaryUnit, Complex.I_mul_I])

end Twist

namespace DisCob

open Twist

/-- **A vanishing multiple of a closed surface** over the Gaussian integers at `ω = i`: the scalar
is zero or the twisted sum of the surface in degree zero is. -/
theorem gradedTwist_of_smul
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty) {c : GaussianInt}
    (h : c • (ofSurface Y : (of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _) = 0) :
    c = 0 ∨ Y.gradedTwist rootHalf imaginaryUnit = 0 := by
  let : Algebra GaussianInt ℂ := GaussianInt.toComplex.toAlgebra
  have hω : algebraMap GaussianInt ℂ (gaussianI : GaussianInt) = (imaginaryUnit : ℂ) := by
    show GaussianInt.toComplex _ = Complex.I
    simp [gaussianI, GaussianInt.toComplex_def]
  rcases mul_eq_zero.1 (map_mul_gradedTwist_eq_zero imaginaryUnit_mul_self two_mul_rootHalf_sq hω
    Y h) with h | h
  exacts [.inl (GaussianInt.toComplex_eq_zero.1 h), .inr h]

/-- **Scalars act faithfully on the empty surface** over the Gaussian integers at `ω = i`: the
relations do not impose any equation on the ground ring. -/
theorem smul_id_empty_eq_zero_iff (c : GaussianInt) :
    c • 𝟙 (of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) = 0 ↔ c = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  rw [← ofSurface_product] at h
  refine (gradedTwist_of_smul _ h).resolve_right ?_
  rw [gradedTwist_product]
  exact one_ne_zero

end DisCob

end ClarkMorrisonWalker

end
