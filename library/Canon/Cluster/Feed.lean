import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Feeds

A feed in the sense of Fock and Goncharov: a finite set `I`, an integer matrix `ε` indexed by
`I` and positive integers `d k` for `k` in `I`, such that the rational matrix with entries
`ε k l / d l` is skew-symmetric.
-/

namespace Cluster

/-- A feed `(I, ε, d)` on the finite set `I`: an integer matrix `ε = (ε k l)` with rows and
columns indexed by `I` and a family `d = (d k)` of positive integers indexed by `I`, such that
the rational matrix with entries `ε k l / d l` is skew-symmetric.

See more: fock-goncharov-quantum-dilogarithm p.12 -/
structure Feed (I : Type*) [Finite I] where
  /-- The integer matrix `ε`. -/
  ε : Matrix I I ℤ
  /-- The family `d` of positive integers. -/
  d : I → ℕ
  /-- The integers `d k` are positive. -/
  d_pos : ∀ k, 0 < d k
  /-- The matrix with entries `ε k l / d l` is skew-symmetric. -/
  skew : ∀ k l, (ε k l : ℚ) / d l = -((ε l k : ℚ) / d k)

end Cluster
