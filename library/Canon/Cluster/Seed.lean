import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finite.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Data.Set.Defs

/-!
# Seeds with a rational symmetrizer

A seed in the sense of Fock and Goncharov: a finite set `I`, a subset `J` of it, an integer-valued
cluster function on `I × I` and a symmetrizer with positive rational values making the cluster
function skew-symmetric.
-/

namespace Cluster

/-- A seed `(I, J, ε, d)` on the finite set `I`: a subset `J` of `I`, a cluster function `ε`
with integer values on `I × I`, and a symmetrizer `d`, a function on `I` with positive rational
values, such that the function `d i * ε i j` of `(i, j)` is skew-symmetric. The complement
of `J` in `I` is the frozen subset.

See more: fock-goncharov-moduli-local-systems p.153 -/
structure Seed (I : Type*) [Finite I] where
  /-- The subset `J` of `I`, whose complement is the frozen subset. -/
  J : Set I
  /-- The cluster function. -/
  ε : Matrix I I ℤ
  /-- The symmetrizer. -/
  d : I → ℚ
  /-- The symmetrizer has positive values. -/
  d_pos : ∀ i, 0 < d i
  /-- The cluster function multiplied by the symmetrizer is skew-symmetric. -/
  skew : ∀ i j, d i * ε i j = -(d j * ε j i)

end Cluster
