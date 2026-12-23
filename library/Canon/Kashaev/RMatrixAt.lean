/-
Kashaev's R-matrix at a chosen root of unity.
-/
import Canon.Kashaev.RMatrix

/-!
# Kashaev's R-matrix for a chosen parameter

Kashaev's R-matrix is written with a number `q = s²`, a primitive `N`-th root of unity.  The
matrix `Kashaev.rMatrix N` takes the standard value `s = exp (πi / N)`.  This file gives the
matrix for an arbitrary complex number `s`, by the same formula.

## Main definitions

* `Kashaev.rMatrixAt N s`: Kashaev's R-matrix for the integer `N` and the number `s`, an
  `N² × N²` complex matrix.
* `Kashaev.theta N n`, `Kashaev.coeffAt N s a b c d`: the indicator of `0 ≤ n < N` and the
  coefficients of the matrix for integer indices.
-/

namespace Kashaev

/-- The indicator `θ` of the integers `n` with `0 ≤ n < N`, with values `1` and `0`. -/
def theta (N : ℕ) (n : ℤ) : ℂ :=
  if 0 ≤ n ∧ n < N then 1 else 0

/-- The coefficient `K(a, b; c, d)` of Kashaev's R-matrix for integers `a`, `b`, `c`, `d`, with
`q = s²`: it is
`N q^{1 + c - b + (a - d)(c - b)} θ(α + γ) θ(β + δ) / ((q)_α (q⁻¹)_β (q)_γ (q⁻¹)_δ)` for the
residues `α = res(b - a - 1)`, `β = res(a - c)`, `γ = res(c - d)`, `δ = res(d - b)` modulo
`N`. -/
noncomputable def coeffAt (N : ℕ) (s : ℂ) (a b c d : ℤ) : ℂ :=
  N * (s ^ 2) ^ (1 + c - b + (a - d) * (c - b)) *
      theta N (res N (b - a - 1) + res N (c - d)) * theta N (res N (a - c) + res N (d - b)) /
    (pochhammer (s ^ 2) (res N (b - a - 1)) * pochhammer (s ^ 2)⁻¹ (res N (a - c)) *
      pochhammer (s ^ 2) (res N (c - d)) * pochhammer (s ^ 2)⁻¹ (res N (d - b)))

/-- Kashaev's R-matrix `R_K` for the integer `N` and the complex number `s`, as an operator on
the tensor square of the space with basis `e₀, …, e_{N-1}`: it sends `e_a ⊗ e_b` to the sum over
`c` and `d` of `K(a, b; c, d) e_c ⊗ e_d`.  With `q = s²`, with `(x)_n = (1 - x) ⋯ (1 - xⁿ)`, with
`res x` the residue of `x` modulo `N` among `0, …, N - 1` and with `θ` the indicator of
`0 ≤ n < N`,
`K(a, b; c, d) = N q^{1 + c - b + (a - d)(c - b)} θ(α + γ) θ(β + δ) / ((q)_α (q⁻¹)_β (q)_γ (q⁻¹)_δ)`
for `α = res(b - a - 1)`, `β = res(a - c)`, `γ = res(c - d)`, `δ = res(d - b)`.

See more: murakami-murakami-colored-jones-volume p.10
Convention: the entry in row `(c, d)` and column `(a, b)` is `K(a, b; c, d)`, the coefficient of `e_c ⊗ e_d` in the image of `e_a ⊗ e_b`; indices run from 0; the same formula is used for every `N` and every `s`, a quotient by zero being zero, where the source takes `N ≥ 2` and `q = s²` a primitive `N`-th root of unity. -/
noncomputable def rMatrixAt (N : ℕ) (s : ℂ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  fun cd ab => coeffAt N s ab.1 ab.2 cd.1 cd.2

end Kashaev
