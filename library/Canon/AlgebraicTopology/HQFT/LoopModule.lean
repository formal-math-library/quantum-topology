/-
Loop modules of a homotopy quantum field theory in dimension 1 + 1.
-/
import Canon.AlgebraicTopology.HQFT.Loop

/-!
# Loop modules of a homotopy quantum field theory in dimension 1 + 1

A connected X-manifold of dimension one is a pointed oriented circle with a map to the target
`X` that sends the base point to `x`: a loop in `X` at `x`. The module that a homotopy quantum
field theory in dimension `1 + 1` gives to it is the same, up to isomorphism, for all circles
whose loops have one class `α` in the fundamental group `π₁(X, x)`: it is the loop module `L_α`
of the theory.

## Main definitions

* `HQFT.IsLoopModule H α L`: the module `L` is the loop module `L_α` of the theory `H`.
* `HQFT.XManifold.IsLoop M α`: the X-manifold `M` is a circle whose loop has the class `α`; the
  condition on `M` in the definition of the loop module.

## Implementation notes

The loop module is determined up to isomorphism only, so it is given as a property of modules.
The homomorphism `τ(W)` of an X-surface `W`, between the modules of its two ends, is
`HQFT.Data.τ`; the laws of the theory `HQFT` say that it is unchanged by homotopies of the
characteristic map relative to the boundary, multiplicative under gluing, and the identity on
cylinders.
-/

open FundamentalGroup

universe u v w

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- The X-manifold `M` of dimension one is a **loop of class `α`**: a connected X-manifold, that
is, a pointed oriented circle mapped to `X` with the base point going to `x`, whose loop in `X`,
read once around the circle from the base point in the direction of the orientation, has the
homotopy class `α` in `π₁(X, x)`. -/
def XManifold.IsLoop (M : XManifold.{u} X x 1) (α : Concat X x) : Prop :=
  ∃ c : M.CircleParam, c.loopClass = α

variable {K : Type w} [CommRing K]

/-- The `K`-module `L` is the **loop module `L_α`** of the homotopy quantum field theory `H` of
dimension `1 + 1`, for a class `α` in `π₁(X, x)`: the module `A_M` that `H` gives to any connected
X-manifold `M` whose loop represents `α` is isomorphic to `L`. The source writes `L_α` for the
module `A_M` of any such `M`.

See more: turaev-hqft-dimension-2-group-algebras p.23
See more: turaev-hqft-dimension-2-group-algebras p.24
Convention: `L_α` is a module up to isomorphism, as the source's `A_M` for any `M` of class `α`; `X` is any pointed space (the source: `X = K(π, 1)`, `α ∈ π = π₁(X, x)`); the map `τ(W)` is `HQFT.Data.τ`. -/
def IsLoopModule (H : HQFT.{u} X x 1 K) (α : Concat X x) (L : Type*) [AddCommGroup L]
    [Module K L] : Prop :=
  ∀ M : XManifold.{u} X x 1, M.IsLoop α → Nonempty (H.space M ≃ₗ[K] L)

end HQFT
