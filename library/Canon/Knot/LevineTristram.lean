/-
The hermitian forms behind the Levine–Tristram signatures.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Levine–Tristram forms

A Seifert matrix `V` of an oriented knot and a unit complex number `ω ≠ 1` give the hermitian
matrix `(1 - ω) V + (1 - conj ω) Vᵀ`.  Its signature, where `ω` is no root of the Alexander
polynomial, is the Levine–Tristram signature of the knot at `ω`.

## Main definitions

* `Matrix.levineTristramForm ω V`: the matrix `(1 - ω) V + (1 - conj ω) Vᵀ`.
-/

open scoped ComplexConjugate

namespace Matrix

/-- The **Levine–Tristram form** of the square integer matrix `V` at the complex number `ω`: the
complex matrix `(1 - ω) V + (1 - conj ω) Vᵀ`.  It is hermitian because `V` is real.

See more: standard notion (Levine and Tristram signatures: the form `(1 - ω) V + (1 - conj ω) Vᵀ` of a Seifert matrix)
Convention: no factor `1/2`, which Livingston's survey writes and which changes neither the signature nor nonsingularity; the formula makes sense for every `ω` and every square integer matrix, and is used for a Seifert matrix and `|ω| = 1`, `ω ≠ 1`. -/
noncomputable def levineTristramForm {n : Type*} (ω : ℂ) (V : Matrix n n ℤ) : Matrix n n ℂ :=
  (1 - ω) • V.map (Int.cast : ℤ → ℂ) + (1 - conj ω) • Vᵀ.map (Int.cast : ℤ → ℂ)

end Matrix
