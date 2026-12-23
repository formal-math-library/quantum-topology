import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Set.Defs

/-!
# Seeds in coordinate form

A seed in coordinate form, in the sense of Fock and Goncharov, is a finite set of vertices with a
frozen subset, a rational exchange function that is integral away from pairs of frozen vertices,
and positive rational multipliers that make the exchange function skew-symmetrizable.

## Main definitions

* `Cluster.CoordinateSeed I`: the seeds in coordinate form on the finite set `I`.
-/

namespace Cluster

/-- A seed in coordinate form `(I, I₀, ε, d)` on the finite set `I` of vertices: the frozen
subset `I₀`, the exchange function `ε` on `I × I` with rational values, which is an integer at
every pair `(i, j)` that is not in `I₀ × I₀`, and the multipliers `d`, positive rationals such
that `ε i j / d j` is skew-symmetric in `(i, j)`.

See more: fock-goncharov-cluster-ensembles p.7 -/
@[ext]
structure CoordinateSeed (I : Type*) [Finite I] where
  /-- The frozen subset. -/
  frozen : Set I
  /-- The exchange function. -/
  ε : I → I → ℚ
  /-- The multipliers. -/
  d : I → ℚ
  /-- The exchange function is an integer at every pair of vertices that are not both frozen. -/
  integral : ∀ i j, ¬ (i ∈ frozen ∧ j ∈ frozen) → ∃ n : ℤ, ε i j = n
  /-- The multipliers are positive. -/
  d_pos : ∀ i, 0 < d i
  /-- The exchange function divided by the multipliers is skew-symmetric. -/
  skew : ∀ i j, ε i j / d j = -(ε j i / d i)

end Cluster
