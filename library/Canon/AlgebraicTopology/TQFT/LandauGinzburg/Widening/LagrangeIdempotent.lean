import Canon.AlgebraicTopology.TQFT.LandauGinzburg
import Mathlib.Tactic.ComputeDegree

noncomputable section

namespace LandauGinzburgWidening.LagrangeIdempotent

open Polynomial

/-- `X² + 1` has no rational root.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (5.4)-(5.5).
Catalogue: qt-con-lagrange-interpolation-idempotents. -/
theorem sq_add_one_ne_zero (x : ℚ) : x ^ 2 + 1 ≠ 0 := by positivity

/-- The superpotential `W = 12X⁵ − 15X⁴ + 20X³ − 30X²` over `ℚ`, with
`W' = 60X(X − 1)(X² + 1)`: two rational roots and two that are not rational.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (5.4)-(5.5).
Catalogue: qt-con-lagrange-interpolation-idempotents. -/
def quinticQ : ℚ[X] := C 12 * X ^ 5 - C 15 * X ^ 4 + C 20 * X ^ 3 - C 30 * X ^ 2

/-- `W' = 60X(X − 1)(X² + 1)`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (5.4)-(5.5).
Catalogue: qt-con-lagrange-interpolation-idempotents. -/
theorem derivative_quinticQ : derivative quinticQ = C 60 * (X * (X - 1) * (X ^ 2 + 1)) := by
  rw [quinticQ, derivative_sub, derivative_add, derivative_sub, derivative_C_mul_X_pow,
    derivative_C_mul_X_pow, derivative_C_mul_X_pow, derivative_C_mul_X_pow]
  simp only [map_ofNat, map_mul, map_natCast]
  norm_num
  ring

/-- `W'` has degree `4`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (5.4)-(5.5).
Catalogue: qt-con-lagrange-interpolation-idempotents. -/
theorem natDegree_derivative_quinticQ : (derivative quinticQ).natDegree = 4 := by
  rw [derivative_quinticQ]
  compute_degree!

/-- `W' ≠ 0`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (5.4)-(5.5).
Catalogue: qt-con-lagrange-interpolation-idempotents. -/
theorem derivative_quinticQ_ne_zero : derivative quinticQ ≠ 0 := fun h => by
  have := natDegree_derivative_quinticQ
  rw [h, natDegree_zero] at this
  exact absurd this (by decide)

/-- The rational roots of `W' = 60X(X − 1)(X² + 1)` are `0` and `1`.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (5.4)-(5.5).
Catalogue: qt-con-lagrange-interpolation-idempotents. -/
theorem roots_derivative_quinticQ : (derivative quinticQ).roots.toFinset = {0, 1} := by
  ext x
  rw [Multiset.mem_toFinset, mem_roots derivative_quinticQ_ne_zero, IsRoot.def,
    derivative_quinticQ]
  simp only [eval_mul, eval_C, eval_X, eval_sub, eval_one, eval_add, eval_pow, mul_eq_zero,
    OfNat.ofNat_ne_zero, false_or, sq_add_one_ne_zero x, or_false, sub_eq_zero,
    Finset.mem_insert, Finset.mem_singleton]

/-- The Lagrange idempotent `ε₀` of `W` over `ℚ` is the class of `1 − X`: the product runs over
the rational root `1` alone (the roots of `W'` in `ℚ` are `0, 1`, and `α ≠ 0`).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (5.4)-(5.5).
Catalogue: qt-con-lagrange-interpolation-idempotents. -/
theorem lagrangeIdempotent_quinticQ_zero :
    lagrangeIdempotent quinticQ 0 = Ideal.Quotient.mk _ (1 - X) := by
  rw [lagrangeIdempotent, roots_derivative_quinticQ,
    Lagrange.basis_pair_left (v := id) (show (0 : ℚ) ≠ 1 by norm_num), Lagrange.basisDivisor]
  simp only [id_eq, zero_sub, inv_neg, inv_one, map_neg, C_1]
  congr 1
  ring

/-- Over `ℚ`, `ε₀` is not idempotent in `ℚ[X]/(W')`: `ε₀² − ε₀ = X² − X` has degree `2`, less
than the degree `4` of `W'`, and is not zero.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (5.4)-(5.5).
Catalogue: qt-con-lagrange-interpolation-idempotents. -/
theorem not_isIdempotentElem_lagrangeIdempotent_quinticQ_zero :
    ¬ IsIdempotentElem (lagrangeIdempotent quinticQ 0) := by
  rw [lagrangeIdempotent_quinticQ_zero, IsIdempotentElem, ← map_mul, Ideal.Quotient.eq,
    Ideal.mem_span_singleton]
  intro h
  have he : (1 - X) * (1 - X) - (1 - X) = (X ^ 2 - X : ℚ[X]) := by ring
  rw [he] at h
  have h2 : (X ^ 2 - X : ℚ[X]).natDegree = 2 := by compute_degree!
  have hne : (X ^ 2 - X : ℚ[X]) ≠ 0 := fun h0 => by
    rw [h0, natDegree_zero] at h2
    exact absurd h2 (by decide)
  have := natDegree_le_of_dvd h hne
  rw [natDegree_derivative_quinticQ, h2] at this
  exact absurd this (by decide)

/-- The dropped assumption: `ℚ` is not algebraically closed (`X² + 1` has no root in it).
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (5.4)-(5.5).
Catalogue: qt-con-lagrange-interpolation-idempotents. -/
theorem not_isAlgClosed_rat : ¬ IsAlgClosed ℚ := fun h => by
  have hd : (X ^ 2 + 1 : ℚ[X]).degree ≠ 0 := by
    rw [show (X ^ 2 + 1 : ℚ[X]).degree = 2 by compute_degree!]
    decide
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (X ^ 2 + 1 : ℚ[X]) hd
  simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_one] at hx
  exact sq_add_one_ne_zero x hx

/-- The two facts at one instance: over `ℚ` the Lagrange idempotent `ε₀` of `W` is the
class of `1 − X` and is not idempotent, while `ℚ` is not algebraically closed.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, Eq. (5.4)-(5.5).
Catalogue: qt-con-lagrange-interpolation-idempotents. -/
theorem widening :
    lagrangeIdempotent quinticQ 0 = Ideal.Quotient.mk _ (1 - X) ∧
      ¬ IsIdempotentElem (lagrangeIdempotent quinticQ 0) ∧ ¬ IsAlgClosed ℚ :=
  ⟨lagrangeIdempotent_quinticQ_zero, not_isIdempotentElem_lagrangeIdempotent_quinticQ_zero,
    not_isAlgClosed_rat⟩

end LandauGinzburgWidening.LagrangeIdempotent

end
