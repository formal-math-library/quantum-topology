/-
Cartan matrices in the sense of Kac–Moody theory.
-/
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Algebra.Order.Ring.Int

/-!
# Cartan matrices

A Cartan matrix in the sense of Kac–Moody theory, also called a generalized Cartan matrix, is an
integer matrix with diagonal entries `2`, nonpositive entries off the diagonal, and zero
entries in symmetric positions. It need not be symmetrizable, and its index set need not be
finite.

* `KacMoody.IsCartanMatrix a`: the matrix `a` is a Cartan matrix.
-/

namespace KacMoody

/-- A Cartan matrix indexed by a set `I`, in the sense of Kac–Moody theory: an integer matrix
`a = (a i j)` with `a i i = 2` for all `i`, with `a i j ≤ 0` for `i ≠ j`, and with `a i j = 0`
if and only if `a j i = 0`. The index set may be infinite and no symmetrizer is asked for; the
Cartan matrix of a Cartan datum `QuantumGroup.CartanDatum` is of this kind.

See more: rouquier-2-kac-moody p.27 -/
structure IsCartanMatrix {I : Type*} (a : Matrix I I ℤ) : Prop where
  /-- The diagonal entries are `2`. -/
  diag : ∀ i, a i i = 2
  /-- The entries off the diagonal are nonpositive. -/
  nonpos : ∀ i j, i ≠ j → a i j ≤ 0
  /-- An entry vanishes exactly when the entry in the symmetric position does. -/
  zero_iff : ∀ i j, a i j = 0 ↔ a j i = 0

end KacMoody
