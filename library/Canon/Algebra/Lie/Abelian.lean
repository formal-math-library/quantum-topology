import Mathlib.Algebra.Lie.Abelian

/-!
# Abelian Lie algebras

The predicate that the bracket of a Lie algebra vanishes identically.
-/

namespace LieAlgebra

/-- A Lie algebra `L` is *abelian* when its bracket vanishes identically: `⁅x, y⁆ = 0` for all
`x, y : L`. Only the bracket enters, so the predicate is stated for any Lie ring; a
finite-dimensional complex Lie algebra is a special case. It is Mathlib's `IsLieAbelian`,
unfolded.

See more: cdm-vassiliev-book p.463 -/
def IsAbelian (L : Type*) [LieRing L] : Prop :=
  ∀ x y : L, ⁅x, y⁆ = 0

end LieAlgebra
