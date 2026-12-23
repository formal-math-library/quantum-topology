import Canon.Algebra.Homology.MatrixFactorization.Duplex
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Tactic.LinearCombination

/-!
# The arc factorization

For elements `x`, `y` of a commutative ring `A` and `n : ℕ`, the arc factorization `L^x_y` is the
rank-one factorization `A --π_xy--> A --(x - y)--> A` of `x^{n+1} - y^{n+1}`, where
`π_xy = x^n + x^{n-1} y + ⋯ + y^n` is the divided difference of `t^{n+1}` between `x` and `y`.
Khovanov and Rozansky attach it to an arc with endpoints marked `x` and `y`; there
`A = ℚ⟦x, y⟧` and `n ≥ 1`.
-/

universe u

namespace Duplex

variable {A : Type u} [CommRing A]

/-- `(x^n + x^{n-1} y + ⋯ + y^n) (x - y) = x^{n+1} - y^{n+1}`. -/
theorem sum_pow_mul_pow_mul_sub (n : ℕ) (x y : A) :
    (∑ i ∈ Finset.range (n + 1), x ^ (n - i) * y ^ i) * (x - y) = x ^ (n + 1) - y ^ (n + 1) := by
  have h := geom_sum₂_mul y x (n + 1)
  simp only [Nat.add_sub_cancel] at h
  rw [Finset.sum_congr rfl fun i _ => mul_comm (x ^ (n - i)) (y ^ i)]
  linear_combination -h

/-- The arc factorization `L^x_y`: the `(A, x^{n+1} - y^{n+1})`-duplex with both modules `A`,
first map multiplication by `π_xy = x^n + x^{n-1} y + ⋯ + y^n` and second map multiplication by
`x - y`.
Here `A` is any commutative ring and `x`, `y` any two of its elements; the source takes
`A = ℚ⟦x, y⟧` with `x`, `y` the two variables, and `n ≥ 1`. For `n = 0` the first map is the
identity.
See more: khovanov-rozansky-matrix-factorizations-i p.34
See more: khovanov-rozansky-matrix-factorizations-i p.35 -/
abbrev arcFactorization (n : ℕ) (x y : A) : Duplex.{u} A (x ^ (n + 1) - y ^ (n + 1)) where
  X₀ := ModuleCat.of A A
  X₁ := ModuleCat.of A A
  d₀ := LinearMap.mulLeft A (∑ i ∈ Finset.range (n + 1), x ^ (n - i) * y ^ i)
  d₁ := LinearMap.mulLeft A (x - y)
  d₁_comp_d₀ := LinearMap.ext fun a =>
    show (x - y) * ((∑ i ∈ Finset.range (n + 1), x ^ (n - i) * y ^ i) * a) =
        (x ^ (n + 1) - y ^ (n + 1)) * a by
      rw [← sum_pow_mul_pow_mul_sub]; ring
  d₀_comp_d₁ := LinearMap.ext fun a =>
    show (∑ i ∈ Finset.range (n + 1), x ^ (n - i) * y ^ i) * ((x - y) * a) =
        (x ^ (n + 1) - y ^ (n + 1)) * a by
      rw [← sum_pow_mul_pow_mul_sub]; ring

end Duplex
