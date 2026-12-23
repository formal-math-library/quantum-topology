/-
Symmetric Macdonald polynomials as eigenfunctions in the polynomial representation.
-/
import Canon.DAHA.TypeA.Polynomial
import Mathlib.Combinatorics.Young.YoungDiagram

/-!
# Symmetric Macdonald polynomials

A symmetric Laurent polynomial in `N = n + 1` variables is the Macdonald polynomial of the
partition `λ` when it is monic and triangular in the dominance order and is an eigenfunction of
the Macdonald operator `δ_1 = Y_1 + ⋯ + Y_N`, the parameters being generic enough for the
eigenvalue to separate `λ` from the partitions below it.

## Main definitions

* `DAHA.TypeA.partitionExponent`: a partition with at most `N` parts as an exponent.
* `DAHA.TypeA.macdonaldOperator`: the operator `D` of Macdonald, written in the algebra.
* `DAHA.TypeA.IsMacdonaldPolynomial`: the defining properties of `P_λ(q, t)`.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ}

/-- The exponent `(λ_1, …, λ_N)` of a partition. -/
def partitionExponent (n : ℕ) (μ : YoungDiagram) : Exponent n := fun j => (μ.rowLen j : ℤ)

/-- The first `k` parts of a partition added up. -/
def partialSum (μ : YoungDiagram) (k : ℕ) : ℤ := ∑ j ∈ Finset.range k, (μ.rowLen j : ℤ)

/-- An exponent is dominated by a partition: its entries in any order have partial sums at most
those of the partition, with the same total. -/
def IsDominated (a : Exponent n) (μ : YoungDiagram) : Prop :=
  (∀ s : Finset (Fin (n + 1)), ∑ j ∈ s, a j ≤ partialSum μ s.card) ∧
    ∑ j, a j = partialSum μ (n + 1)

/-- Gorsky–Negut's element `Y_(i+1)` without its factor `v^n`: the word
`T_(i+1) ⋯ T_n π⁻¹ T_1⁻¹ ⋯ T_i⁻¹`, where `π⁻¹` is their `γ`. -/
def deltaWord {q e v : Kˣ} (i : ℕ) : (ScaledAlgebra n q e v)ˣ :=
  (Words.up tUnit i)⁻¹ * Words.up tUnit n * piUnit⁻¹ * (Words.down tUnit i)⁻¹

/-- Macdonald's operator `D = δ_1 = Y_1 + ⋯ + Y_N` on Laurent polynomials for `t = v²`, with
Gorsky–Negut's elements `Y_i = v^n T_i ⋯ T_n π⁻¹ T_1⁻¹ ⋯ T_(i-1)⁻¹`.  On all Laurent polynomials it
is the sum over `i` of `t ^ ((N - 1) / 2) T_i ⋯ T_(N-1) γ T_1⁻¹ ⋯ T_(i-1)⁻¹`, with the
Demazure–Lusztig operators `T_i` and `γ = s_(N-1) ⋯ s_1 ∂_1`
(`DAHA.TypeA.macdonaldOperator_eq_sum_operators`).  On symmetric polynomials it is
`∑_j ∏_{l ≠ j} (t X_j - X_l) / (X_j - X_l) ∂_j` (`DAHA.TypeA.incl_macdonaldOperator`), and it is
`v^n` times the sum of the inverses of the elements `y i` of Cherednik's presentation
(`DAHA.TypeA.macdonaldOperator_eq`).

See more: gorsky-negut-refined-knot-invariants p.7
See more: cherednik-jones-polynomials-torus p.7
Convention: their γ = s_(N-1) ⋯ s_1 ∂_1 is π⁻¹ at e = 1; their Y_i differ from the y i of this library, which satisfy the same recursion but move X_1 ⋯ X_N by q⁻¹. -/
def macdonaldOperator (n : ℕ) (q v : Kˣ) : Module.End K (Laurent K n) :=
  ((v ^ n : Kˣ) : K) •
    ∑ i ∈ Finset.range (n + 1), polynomialRep n q v
      ((deltaWord i : (Algebra n q v)ˣ) : Algebra n q v)

/-- The eigenvalue `∑ q^(λ_i) t^(N - i)`, with `t = v²`. -/
def macdonaldEigenvalue (n : ℕ) (q v : Kˣ) (μ : YoungDiagram) : K :=
  ∑ j : Fin (n + 1), ((q ^ μ.rowLen j * v ^ (2 * (n - j)) : Kˣ) : K)

/-- The symmetric Macdonald polynomial `P_λ(X_1, …, X_N; q, t)` of a partition with at most `N`
parts, `N = n + 1` and `t = v²`: a symmetric polynomial, with coefficient `1` at `X^λ` and only
exponents dominated by `λ`, that `D` multiplies by `∑ q^(λ_i) t^(N - i)`.  The parameters must be
generic for `λ`: no other partition dominated by `λ` has the same eigenvalue, as is so for all `λ`
when `q` and `t` are independent.  For independent `q` and `v` these are the polynomials of both
sources: those that Cherednik defines by triangularity and constant terms
(`DAHA.TypeA.isMacdonaldPolynomial_iff_cherednik`) and, in `N` variables, the `P_λ` of Gorsky and
Neguț, the orthogonal family that is unitriangular in the monomial functions
(`DAHA.TypeA.isMacdonaldPolynomial_iff_gorskyNegut`); there is exactly one such family,
`DAHA.TypeA.existsUnique_isMacdonaldFamily`.

See more: cherednik-jones-polynomials-torus p.7
See more: gorsky-negut-refined-knot-invariants p.7
Convention: characterised by symmetry, triangularity and the first Macdonald operator, for q, t generic for λ; where the eigenvalue fails to separate λ there is none. -/
structure IsMacdonaldPolynomial (q v : Kˣ) (μ : YoungDiagram) (P : Laurent K n) :
    Prop where
  /-- The partition has at most `N` parts. -/
  length_le : μ.colLen 0 ≤ n + 1
  /-- The parameters are generic: the eigenvalue tells the partition apart from those below it. -/
  generic : ∀ ν : YoungDiagram, ν.colLen 0 ≤ n + 1 → IsDominated (partitionExponent n ν) μ →
    macdonaldEigenvalue n q v ν = macdonaldEigenvalue n q v μ →
      partitionExponent n ν = partitionExponent n μ
  /-- It is symmetric. -/
  symmetric : ∀ i : Fin n, simpleSwap i P = P
  /-- It is monic. -/
  monic : P.coeff (partitionExponent n μ) = 1
  /-- It is triangular. -/
  triangular : ∀ a, P.coeff a ≠ 0 → (∀ j, 0 ≤ a j) ∧ IsDominated a μ
  /-- It is an eigenfunction. -/
  eigen : macdonaldOperator n q v P = macdonaldEigenvalue n q v μ • P

end DAHA.TypeA
