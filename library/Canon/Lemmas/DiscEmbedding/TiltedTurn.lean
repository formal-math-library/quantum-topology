/-
A turn of the real line times the complex plane about a tilted axis.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Turns about a tilted axis

The rotation of `ℝ × ℂ` about a line in the plane of the first factor and the real axis of the
second, used to twist Whitney discs and to build the surface along which a torus is compressed.

## Main definitions and results

* `DiscEmbedding.tiltedTurn φ α`: the rotation through `α` about the axis at angle `φ`.
-/

noncomputable section

namespace DiscEmbedding

/-- The turn of `ℝ × ℂ` through `α` about the axis at angle `φ` from the real line of the second
factor towards the first factor. -/
def tiltedTurn (φ α : ℝ) (y : ℝ × ℂ) : ℝ × ℂ :=
  (Real.cos φ * (Real.cos α * (Real.cos φ * y.1 - Real.sin φ * y.2.re) - Real.sin α * y.2.im) +
      Real.sin φ * (Real.sin φ * y.1 + Real.cos φ * y.2.re),
    ⟨-Real.sin φ * (Real.cos α * (Real.cos φ * y.1 - Real.sin φ * y.2.re) - Real.sin α * y.2.im) +
        Real.cos φ * (Real.sin φ * y.1 + Real.cos φ * y.2.re),
      Real.sin α * (Real.cos φ * y.1 - Real.sin φ * y.2.re) + Real.cos α * y.2.im⟩)

/-- A turn keeps the square of the length. -/
theorem sq_add_normSq_tiltedTurn (φ α : ℝ) (y : ℝ × ℂ) :
    (tiltedTurn φ α y).1 ^ 2 + Complex.normSq (tiltedTurn φ α y).2 =
      y.1 ^ 2 + Complex.normSq y.2 := by
  simp only [tiltedTurn, Complex.normSq_apply]
  linear_combination
    ((Real.cos α * (Real.cos φ * y.1 - Real.sin φ * y.2.re) - Real.sin α * y.2.im) ^ 2 +
        (Real.sin φ * y.1 + Real.cos φ * y.2.re) ^ 2) * Real.sin_sq_add_cos_sq φ +
      ((Real.cos φ * y.1 - Real.sin φ * y.2.re) ^ 2 + y.2.im ^ 2) * Real.sin_sq_add_cos_sq α +
      (y.1 ^ 2 + y.2.re ^ 2) * Real.sin_sq_add_cos_sq φ

/-- A turn is additive and homogeneous. -/
theorem tiltedTurn_add_smul (φ α τ : ℝ) (y y' : ℝ × ℂ) :
    tiltedTurn φ α (y + τ • y') = tiltedTurn φ α y + τ • tiltedTurn φ α y' := by
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [tiltedTurn] <;> ring

/-- A turn is injective at zero. -/
theorem eq_zero_of_tiltedTurn_eq_zero {φ α : ℝ} {y : ℝ × ℂ} (h : tiltedTurn φ α y = 0) :
    y = 0 := by
  have h' := sq_add_normSq_tiltedTurn φ α y
  rw [h] at h'
  simp only [Prod.fst_zero, Prod.snd_zero, map_zero] at h'
  have h1 : y.1 = 0 := by nlinarith [Complex.normSq_nonneg y.2, sq_nonneg y.1]
  exact Prod.ext h1 (Complex.normSq_eq_zero.1 (by rw [h1] at h'; linarith))

end DiscEmbedding
