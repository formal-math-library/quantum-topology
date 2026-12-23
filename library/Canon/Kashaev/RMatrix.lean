/-
Kashaev's R-matrix at a root of unity.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic

/-!
# Kashaev's R-matrix

For an integer `N ≥ 2` Kashaev's link invariant is built from an operator on `ℂ^N ⊗ ℂ^N` whose
matrix entries are quotients of products `(1 - q)(1 - q²) ⋯ (1 - qⁿ)` at the root of unity
`q = exp (2πi / N)`.  This file gives that matrix in the form in which Murakami and Murakami
write it.

## Main definitions

* `Kashaev.rMatrix N`: Kashaev's R-matrix, an `N² × N²` complex matrix.
* `Kashaev.s N`, `Kashaev.pochhammer x n`, `Kashaev.res N x`, `Kashaev.rEntry N a b c d`: the
  number `exp (πi / N)`, the products `(x)_n`, residues modulo `N` and the entries of the
  matrix for integer indices.
-/

namespace Kashaev

open Complex

/-- The number `s = exp (πi / N)`, a primitive `2N`-th root of unity; its square
`q = exp (2πi / N)` is a primitive `N`-th root of unity. -/
noncomputable def s (N : ℕ) : ℂ :=
  exp (Real.pi * I / N)

/-- The product `(x)_n = (1 - x)(1 - x²) ⋯ (1 - xⁿ)`, with `(x)_0 = 1`. -/
noncomputable def pochhammer (x : ℂ) (n : ℕ) : ℂ :=
  ∏ i ∈ Finset.range n, (1 - x ^ (i + 1))

/-- The residue of the integer `x` modulo `N`, as a natural number among `0, …, N - 1`. -/
def res (N : ℕ) (x : ℤ) : ℕ :=
  (x % (N : ℤ)).toNat

/-- The entry `(R_K)^{cd}_{ab}` of Kashaev's R-matrix for integers `a`, `b`, `c`, `d`, with
`q = s²` and `s = exp (πi / N)`: it is
`N q^{1 + c - b + (a - d)(c - b)} / ((q)_{res(b-a-1)} (q⁻¹)_{res(a-c)} (q)_{res(c-d)} (q⁻¹)_{res(d-b)})`
when `res(b-a-1) + res(c-d) < N` and `res(a-c) + res(d-b) < N`, and zero otherwise. -/
noncomputable def rEntry (N : ℕ) (a b c d : ℤ) : ℂ :=
  if res N (b - a - 1) + res N (c - d) < N ∧ res N (a - c) + res N (d - b) < N then
    N * (s N ^ 2) ^ (1 + c - b + (a - d) * (c - b)) /
      (pochhammer (s N ^ 2) (res N (b - a - 1)) * pochhammer (s N ^ 2)⁻¹ (res N (a - c)) *
        pochhammer (s N ^ 2) (res N (c - d)) * pochhammer (s N ^ 2)⁻¹ (res N (d - b)))
  else 0

/-- Kashaev's R-matrix `R_K` for the integer `N`, as an operator on the tensor square of the
space with basis `e₀, …, e_{N-1}`.  With `q = exp (2πi / N)`, with `(x)_n = (1 - x) ⋯ (1 - xⁿ)`
and with `res x` the residue of `x` modulo `N` among `0, …, N - 1`, its entry for
`0 ≤ a, b, c, d < N` is
`N q^{1 + c - b + (a - d)(c - b)} / ((q)_{res(b-a-1)} (q⁻¹)_{res(a-c)} (q)_{res(c-d)} (q⁻¹)_{res(d-b)})`
if `res(b-a-1) + res(c-d) < N` and `res(a-c) + res(d-b) < N`, and `0` otherwise.

See more: murakami-murakami-colored-jones-volume p.10
Convention: the entry in row `(c, d)` and column `(a, b)` is `(R_K)^{cd}_{ab}`, the coefficient of `e_c ⊗ e_d` in the image of `e_a ⊗ e_b`; indices run from 0; `q = s²` with `s = exp (πi / N)`; the same formula is used for `N < 2`, where the source takes `N ≥ 2`. -/
noncomputable def rMatrix (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  fun cd ab => rEntry N ab.1 ab.2 cd.1 cd.2

end Kashaev
