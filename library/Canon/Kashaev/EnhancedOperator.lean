import Canon.Kashaev.Invariant
import Canon.YangBaxter.Enhanced
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Kashaev's enhanced Yang–Baxter operator

Murakami and Murakami show that Kashaev's R-matrix `R_K`, the matrix `μ_K` and the scalars `-s`
and `1`, where `s = exp (πi / N)`, form an enhanced Yang–Baxter operator `S_K` on a complex
vector space of dimension `N`.  Kashaev's link invariant is the invariant that this operator
gives.  This file says which enhanced Yang–Baxter operator on a complex vector space with a
basis `e₀, …, e_{N-1}` is `S_K`.

## Main definitions

* `YangBaxter.EnhancedYangBaxterOperator.IsKashaev`: the enhanced Yang–Baxter operator is
  `S_K = (R_K, μ_K, -s, 1)` in the given basis.
-/

open TensorProduct

namespace YangBaxter

namespace EnhancedYangBaxterOperator

/-- An enhanced Yang–Baxter operator `S = (R, μ, a, b)` on a complex vector space `V` of
dimension `N` is Kashaev's operator `S_K = (R_K, μ_K, -s, 1)` in the basis `e₀, …, e_{N-1}` of
`V`: the matrix of `R` in the basis `e_a ⊗ e_b` of `V ⊗ V` is Kashaev's R-matrix `R_K`, the
matrix of `μ` in the basis `e` is `μ_K`, which sends `e_j` to `-s e_{j+1}` with the index read
modulo `N`, and the scalars are `a = -s` and `b = 1`, where `s = exp (πi / N)`.  As `S` is an
enhanced Yang–Baxter operator, the quadruple `(R_K, μ_K, -s, 1)` then satisfies the Yang–Baxter
equation, the commutation of `R_K` with `μ_K ⊗ μ_K` and the two partial trace identities.

See more: murakami-murakami-colored-jones-volume p.14
See more: murakami-murakami-colored-jones-volume p.13
See more: murakami-murakami-colored-jones-volume p.14
Convention: the basis e of V is the one in which the source writes R_K and μ_K as matrices, the standard basis when V is ℂ^N; the entry of the matrix of R in row (c, d) and column (a, b) is the coefficient of e_c ⊗ e_d in the image of e_a ⊗ e_b; every N is allowed, the source takes N ≥ 2. -/
def IsKashaev {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (e : Module.Basis (Fin N) ℂ V) (S : EnhancedYangBaxterOperator V) : Prop :=
  LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e) S.R.toLinearMap =
    Kashaev.rMatrix N ∧
  LinearMap.toMatrix e e S.μ.toLinearMap = Kashaev.mu N ∧
  (S.a : ℂ) = -Kashaev.s N ∧ (S.b : ℂ) = 1

end EnhancedYangBaxterOperator

end YangBaxter
