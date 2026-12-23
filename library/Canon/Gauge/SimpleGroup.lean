/-
Compact simple simply connected groups of matrices.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.CStarAlgebra.Matrix
import Canon.Gauge.Connection

/-!
# Compact simple simply connected Lie groups

The gauge groups of Chern-Simons theory are the compact, simple, simply connected Lie groups,
such as `SU(n)`.  A compact Lie group is here a compact group of invertible matrices; it is
simple when its Lie algebra `Gauge.lieAlgebra G` is simple, that is, not abelian and without
ideals other than zero and itself.

## Main definition

* `Gauge.IsCompactSimplyConnectedSimple G`: the group `G` of complex matrices is a compact,
  simple, simply connected Lie group.
-/

open scoped Matrix.Norms.L2Operator

namespace Gauge

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The group `G` of complex matrices is a **compact, simple, simply connected Lie group**: it
consists of invertible matrices, it is compact and simply connected, and its Lie algebra is
simple.

The Lie algebra `Gauge.lieAlgebra G` is the set of the matrices `X` with `exp (t X)` in `G` for
all real `t`, with the commutator as bracket.  It is simple when it is not abelian and its only
ideals are zero and itself; an ideal is a real linear subspace `I` of the Lie algebra such that
`X Y - Y X` is in `I` whenever `X` is in the Lie algebra and `Y` in `I`.

The group `SU(2)` is one; the rotation group `SO(3)` is compact and simple but not simply
connected, the product `SU(2) × SU(2)` is compact and simply connected but not simple.

See more: standard textbooks
Convention: a Lie group is given as a set of complex matrices closed under products; a compact one is a compact set of invertible matrices, then a closed subgroup of `GL(n, ℂ)`; every compact Lie group is isomorphic to one of these; simple refers to the Lie algebra, so the centre may be finite, as for `SU(2)`. -/
structure IsCompactSimplyConnectedSimple (G : Submonoid (Matrix n n ℂ)) : Prop where
  /-- The matrices of `G` are invertible. -/
  isUnit : ∀ g ∈ G, IsUnit g
  /-- `G` is compact. -/
  isCompact : IsCompact (G : Set (Matrix n n ℂ))
  /-- `G` is simply connected. -/
  simplyConnectedSpace : SimplyConnectedSpace G
  /-- The Lie algebra of `G` is not abelian. -/
  exists_mul_ne_mul : ∃ X ∈ lieAlgebra G, ∃ Y ∈ lieAlgebra G, X * Y ≠ Y * X
  /-- The only ideals of the Lie algebra of `G` are zero and the Lie algebra itself. -/
  eq_bot_or_eq_of_ideal : ∀ I : Submodule ℝ (Matrix n n ℂ),
    (I : Set (Matrix n n ℂ)) ⊆ lieAlgebra G →
    (∀ X ∈ lieAlgebra G, ∀ Y ∈ I, X * Y - Y * X ∈ I) →
    I = ⊥ ∨ (I : Set (Matrix n n ℂ)) = lieAlgebra G

end Gauge
