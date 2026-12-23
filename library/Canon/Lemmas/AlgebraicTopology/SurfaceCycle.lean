/-
Singular 2-cycles of spaces whose singular 3-cycles are boundaries.
-/
import Canon.Lemmas.Bordism.Lagrangian

/-!
# Cycles as on a surface

The spaces that a group `3`-cocycle attaches to the principal bundles over a space, for a base
cycle `y` (`FiniteGauge.lineBundle`), are lines when every singular `3`-cycle of the space is a
boundary, as on a closed surface.  This file names the condition, under which the results on
these lines are stated, as a class: the constructions that take the law `∂y = 0` as an instance
argument find it.

## Main definitions

* `AlgebraicTopology.IsSurfaceCycle y`: the chain `y` is a `2`-cycle of a space whose singular
  `3`-cycles are boundaries.
-/

universe u

namespace AlgebraicTopology

variable {Y : Type u} [TopologicalSpace Y]

/-- The singular `2`-chain `y` of the space `Y` is a **cycle as on a surface**: the boundary of
`y` is zero, and every singular `3`-cycle of `Y` is the boundary of a singular `4`-chain.  The
cycles of a closed surface, of the empty space and of the boundary of a simplex are such. -/
class IsSurfaceCycle (y : singularChain Y 2) : Prop where
  /-- The chain is a cycle. -/
  boundary_eq_zero : singularChainBoundary Y 2 y = 0
  /-- Every singular `3`-cycle of the space is a boundary. -/
  exists_boundary_eq : ∀ c : singularChain Y 3, singularChainBoundary Y 3 c = 0 →
    ∃ b : singularChain Y 4, singularChainBoundary Y 4 b = c

/-- A cycle as on a surface is a cycle: the fact, for the instance arguments that ask for
cycles. -/
instance IsSurfaceCycle.fact_singularChainBoundary (y : singularChain Y 2) [h : IsSurfaceCycle y] :
    Fact (singularChainBoundary Y 2 y = 0) :=
  ⟨h.1⟩

/-- Every singular `2`-chain of the empty space is a cycle as on a surface. -/
instance isSurfaceCycle_of_isEmpty [IsEmpty Y] (y : singularChain Y 2) : IsSurfaceCycle y :=
  have e : ∀ (n : ℕ) (c : singularChain Y n), c = 0 := fun n _ =>
    have := isEmpty_singularSimplex (X := Y) n
    Subsingleton.elim _ _
  ⟨e 1 _, fun c _ => ⟨0, (map_zero _).trans (e 3 c).symm⟩⟩

end AlgebraicTopology
