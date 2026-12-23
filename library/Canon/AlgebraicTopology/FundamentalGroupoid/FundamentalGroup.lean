import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core

universe u v

open CategoryTheory

noncomputable section

namespace PathConnectedSpace

variable (X : Type u) [TopologicalSpace X] [PathConnectedSpace X]

/-- The fundamental group `π₁(X)` (or `π₁ X`) of a path-connected space, with the basepoint left
implicit: `π₁(X, x₀)` at a basepoint `x₀` chosen once and for all. It is defined only up to the
isomorphisms `PathConnectedSpace.fundamentalGroupMulEquiv`, which depend on a choice of path.

See more: standard textbooks
See more: Friedl, Algebraic Topology I–VI, §14.2, Corollary 14.12 and following paragraph; May, A
Concise Course in Algebraic Topology.
Catalogue: ht-not-abbreviated-notation-pi-1-x-for-path-connected-x. -/
abbrev FundamentalGroup : Type u :=
  _root_.FundamentalGroup.Concat X (PathConnectedSpace.nonempty (X := X)).some

/-- The isomorphism `π₁(X) ≃* π₁(X, x)` from the basepoint-free fundamental group of a
path-connected space to its fundamental group at a given basepoint `x`, the change of basepoint
along a chosen path.

See more: Friedl, Algebraic Topology I–VI, §14.2, Corollary 14.12 and following paragraph; May, A
Concise Course in Algebraic Topology.
Catalogue: ht-not-abbreviated-notation-pi-1-x-for-path-connected-x. -/
def fundamentalGroupMulEquiv (x : X) :
    FundamentalGroup X ≃* _root_.FundamentalGroup.Concat X x :=
  _root_.FundamentalGroup.Concat.basepointChange (somePath _ x)

end PathConnectedSpace

end
