import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finite.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Feeds with rational multipliers and their Langlands duals

A feed `(I, ε, d)` in the sense of Fock and Goncharov, with multipliers allowed to be positive
rational numbers, and its Langlands dual `(I, -εᵀ, d⁻¹)`.
-/

namespace Cluster

/-- A feed `(I, ε, d)` on the finite index set `I`: an exchange matrix `ε` with integer entries
indexed by `I × I`, and multipliers `d i`, positive rational numbers, such that the matrix with
entries `ε i j / d j` is skew-symmetric. The feeds of Fock and Goncharov are those whose
multipliers are integers.

See more: fock-goncharov-quantum-dilogarithm p.12
See more: fock-goncharov-quantum-dilogarithm p.14
Convention: the multipliers are positive rational numbers, where p.12 asks for positive integers: the Langlands dual of p.14 has the multipliers `1 / d i`. A feed with integer multipliers is a `Cluster.Feed`. -/
@[ext]
structure RationalFeed (I : Type*) [Finite I] where
  /-- The exchange matrix. -/
  ε : Matrix I I ℤ
  /-- The multipliers. -/
  d : I → ℚ
  /-- The multipliers are positive. -/
  d_pos : ∀ i, 0 < d i
  /-- The matrix with entries `ε i j / d j` is skew-symmetric. -/
  skew : ∀ i j, (ε i j : ℚ) / d j = -((ε j i : ℚ) / d i)

namespace RationalFeed

variable {I : Type*} [Finite I]

/-- The Langlands dual of a feed `(I, ε, d)`: the feed on the same index set whose exchange
matrix is the negative transpose of `ε`, with entries `-ε j i`, and whose multipliers are the
reciprocals `1 / d i`.

See more: fock-goncharov-quantum-dilogarithm p.14 -/
def langlandsDual (f : RationalFeed I) : RationalFeed I where
  ε := -f.ε.transpose
  d i := (f.d i)⁻¹
  d_pos i := inv_pos.2 (f.d_pos i)
  skew i j := by
    have hi := (f.d_pos i).ne'
    have hj := (f.d_pos j).ne'
    have h := f.skew i j
    simp only [Matrix.neg_apply, Matrix.transpose_apply, Int.cast_neg, div_inv_eq_mul]
    field_simp at h
    linear_combination -h

end RationalFeed

end Cluster
