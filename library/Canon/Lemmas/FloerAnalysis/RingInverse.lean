/-
The derivative of a product with an inverse, for endomorphisms.
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Derivatives of inverses of endomorphisms

For a curve `f` of invertible endomorphisms of a Banach space, a constant `K` and a curve `g` this
file computes the derivative of `a ↦ (f a)⁻¹ K (g a)`.

## Main results

* `FloerAnalysis.hasDerivWithinAt_ringInverse`: the inverse, in any complete algebra.
* `FloerAnalysis.hasDerivWithinAt_inverse_mul_mul`: the product, for endomorphisms.
-/

namespace FloerAnalysis

/-- The derivative of the inverse of a curve of units of a complete algebra. -/
theorem hasDerivWithinAt_ringInverse {R : Type*} [NormedRing R] [HasSummableGeomSeries R]
    [NormedAlgebra ℝ R] {f : ℝ → R} {f' : R} {s : Set ℝ} {x : ℝ}
    (hf : HasDerivWithinAt f f' s x) (hx : IsUnit (f x)) :
    HasDerivWithinAt (fun a => Ring.inverse (f a))
      (-(Ring.inverse (f x) * f' * Ring.inverse (f x))) s x := by
  obtain ⟨u, hu⟩ := hx
  have h := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at h
  refine (h.comp_hasDerivWithinAt x hf).congr_deriv ?_
  rw [← hu, Ring.inverse_unit]
  rfl

/-- The derivative of the inverse of a curve of endomorphisms, times a constant and a second
curve. -/
theorem hasDerivWithinAt_inverse_mul_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f g : ℝ → E →L[ℝ] E} {f' g' : E →L[ℝ] E} {s : Set ℝ} {x : ℝ}
    (hf : HasDerivWithinAt f f' s x) (hx : IsUnit (f x)) (K : E →L[ℝ] E)
    (hg : HasDerivWithinAt g g' s x) :
    HasDerivWithinAt (fun a => Ring.inverse (f a) * K * g a)
      (-(Ring.inverse (f x) * f' * Ring.inverse (f x)) * K * g x + Ring.inverse (f x) * K * g')
      s x :=
  ((hasDerivWithinAt_ringInverse hf hx).mul_const K).mul hg

end FloerAnalysis
