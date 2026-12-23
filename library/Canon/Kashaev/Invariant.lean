/-
Kashaev's invariant of a braid word.
-/
import Canon.Kashaev.RMatrix
import Canon.YangBaxter.BraidWord
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Kashaev's invariant

Kashaev's invariant `⟨L⟩_N` of a link `L` is a complex number for every integer `N ≥ 2`.
Following Murakami and Murakami it is computed from a braid whose closure is `L`: the generators
of the braid act on a tensor power of `ℂ^N` by Kashaev's R-matrix, all strands but the first are
closed up through the operator `μ_K`, and what is left is a scalar operator on `ℂ^N` whose
scalar, corrected by a power of `-s` for the exponent sum of the braid, is the invariant.  This
file gives that number for a word in the generators of the braid group.

## Main definitions

* `Kashaev.invariant N m w`: Kashaev's invariant of the closure of the braid word `w` on `m`
  strands.
* `Kashaev.mu N`: the operator `μ_K`.
-/

namespace Kashaev

open Complex

/-- The operator `μ_K` on the space with basis `e₀, …, e_{N-1}`: it sends `e_j` to `-s e_{j+1}`,
where `s = exp (πi / N)` and the index `j + 1` is read modulo `N`.  The entry in row `i` and
column `j` is the coefficient of `e_i` in the image of `e_j`. -/
noncomputable def mu (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => if (i : ℕ) = ((j : ℕ) + 1) % N then -s N else 0

/-- Kashaev's invariant `⟨L⟩_N` of the closure `L` of a braid word `w` on `m` strands, computed
as Murakami and Murakami do from the enhanced Yang–Baxter operator `(R_K, μ_K, -s, 1)`, where
`s = exp (πi / N)`.  A generator `σ_i` (letter `(i, true)`) acts on the tensor factors `i` and
`i + 1` of the `m`-th tensor power of `ℂ^N` by Kashaev's R-matrix `R_K`, its inverse (letter
`(i, false)`) by the inverse matrix, and the word by the product of the matrices of its
letters.  This operator is composed with `1 ⊗ μ_K ⊗ ⋯ ⊗ μ_K` and the partial trace over the
factors `1, …, m - 1` is taken; the result is an operator on `ℂ^N`.  In the source it is a
scalar multiple of the identity and the invariant is `(-s)^{-e}` times that scalar, where `e`
is the exponent sum of the word.  Here the scalar is taken as the trace divided by `N`, which
is the scalar whenever the operator is one.

See more: murakami-murakami-colored-jones-volume p.14
See more: murakami-murakami-colored-jones-volume p.3
See more: murakami-murakami-colored-jones-volume p.13
Convention: generators are numbered from 0; a word acts by the product of the matrices of its letters in word order; `δ_{i,j+1}` in `μ_K` is read modulo `N`; the scalar is the trace divided by `N`; the inverse is Mathlib's matrix inverse, 0 if singular; the value is 0 for `N = 0`, else 1 if `N = 1` or `m = 0`. -/
noncomputable def invariant (N m : ℕ) (w : List (Fin (m - 1) × Bool)) : ℂ :=
  (-s N) ^ (-YangBaxter.wordExponent w) * (N : ℂ)⁻¹ *
    (YangBaxter.oneTangle (rMatrix N) (rMatrix N)⁻¹ (mu N) m w).trace

end Kashaev
