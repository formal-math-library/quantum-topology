import Canon.Data.ZMod.Elementary
import Mathlib.LinearAlgebra.Matrix.Notation

namespace ZModElementaryWidening.SquareAndMultiply

/-- Widening of `nt-con-square-and-multiply-exponentiation` to a non-commutative monoid: on the
`2 × 2` integer matrix `!![1, 1; 0, 1]` with exponent `13 = 1101₂`, square-and-multiply outputs
`!![1, 13; 0, 1]`.
See more: Stein, *Elementary Number Theory*, Algorithm 2.3.13.
Catalogue: nt-con-square-and-multiply-exponentiation. -/
theorem npowBinRec_thirteen_unipotent :
    npowBinRec 13 (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 13; 0, 1] := by
  decide

/-- The instance of `npowBinRec_thirteen_unipotent` lies outside the source's range: the
`2 × 2` integer matrices are not `ZMod n` for any `n`, not even up to a multiplicative
isomorphism, because `!![1, 1; 0, 1]` and `!![1, 0; 1, 1]` do not commute while `ZMod n` is
commutative.
See more: Stein, *Elementary Number Theory*, Algorithm 2.3.13.
Catalogue: nt-con-square-and-multiply-exponentiation. -/
theorem matrix_not_mulEquiv_zmod (n : ℕ) :
    IsEmpty (Matrix (Fin 2) (Fin 2) ℤ ≃* ZMod n) := by
  have hne : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 0; 1, 1] ≠
      !![1, 0; 1, 1] * !![1, 1; 0, 1] := by
    decide
  refine ⟨fun e => hne (e.injective ?_)⟩
  rw [map_mul, map_mul, mul_comm]

/-- The printed case of `nt-con-square-and-multiply-exponentiation` given back: run in `ZMod n`
(every product reduced modulo `n`), square-and-multiply computes the power `a ^ m`.
See more: Stein, *Elementary Number Theory*, Algorithm 2.3.13.
Catalogue: nt-con-square-and-multiply-exponentiation. -/
theorem npowBinRec_zmod_eq_pow (n m : ℕ) (a : ZMod n) : npowBinRec m a = a ^ m := by
  induction m with
  | zero => rw [npowBinRec_zero, pow_zero]
  | succ m ih => rw [npowBinRec_succ, ih, pow_succ]

end ZModElementaryWidening.SquareAndMultiply
