/-
Curves in the plane in coordinates.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Basic

/-!
# Curves in the plane in coordinates

Smoothness and velocities of curves in the complex plane that are given by their real and imaginary
parts.
-/

open Set
open scoped ContDiff

namespace ComparisonTheorems.AnnularIsotopy

/-- A map to the plane with smooth coordinates is smooth. -/
theorem contDiff_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : E → ℝ}
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) : ContDiff ℝ ∞ fun t => (⟨x t, y t⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.contDiff.comp (hx.prodMk hy)

/-- The velocity of a curve in the plane in coordinates. -/
theorem deriv_mk {x y : ℝ → ℝ} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (t : ℝ) :
    deriv (fun t => (⟨x t, y t⟩ : ℂ)) t = ⟨deriv x t, deriv y t⟩ := by
  have h1 := ((hx.differentiable (by simp)) t).hasDerivAt
  have h2 := ((hy.differentiable (by simp)) t).hasDerivAt
  exact (Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt t (h1.prodMk h2)).deriv

/-- The velocity between those of two curves in the plane in coordinates. -/
theorem deriv_mk_add_smul_sub {x y x' y' : ℝ → ℝ} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hx' : ContDiff ℝ ∞ x') (hy' : ContDiff ℝ ∞ y') (σ t : ℝ) :
    deriv (fun t => (⟨x t, y t⟩ : ℂ)) t +
        σ • (deriv (fun t => (⟨x' t, y' t⟩ : ℂ)) t - deriv (fun t => (⟨x t, y t⟩ : ℂ)) t) =
      ⟨deriv x t + σ * (deriv x' t - deriv x t), deriv y t + σ * (deriv y' t - deriv y t)⟩ := by
  rw [deriv_mk hx hy, deriv_mk hx' hy']
  refine Complex.ext ?_ ?_ <;> simp

/-- Points on segments travelled in the same time keep their order. -/
theorem add_mul_sub_lt {x x' u u' σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (hx : x < x') (hu : u < u') :
    x + σ * (u - x) < x' + σ * (u' - x') := by
  have h1 : x + σ * (u - x) = (1 - σ) * x + σ * u := by ring
  have h2 : x' + σ * (u' - x') = (1 - σ) * x' + σ * u' := by ring
  rw [h1, h2]
  rcases hσ.2.lt_or_eq with h3 | rfl
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx (sub_pos.2 h3))
      (mul_le_mul_of_nonneg_left hu.le hσ.1)
  · simpa using hu

end ComparisonTheorems.AnnularIsotopy
