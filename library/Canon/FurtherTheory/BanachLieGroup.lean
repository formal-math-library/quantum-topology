/-
Banach Lie groups.
-/
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Banach Lie groups

A Banach Lie group is a group that is a smooth manifold modelled on a Banach space, such that the
product and the inverse are smooth.

## Main definitions

* `FurtherTheory.BanachLieGroup`: the Banach Lie groups modelled on a given Banach space.
-/

open scoped Manifold ContDiff

namespace FurtherTheory

/-- A **Banach Lie group** modelled on the Banach space `V`: a group that is a smooth manifold with
charts in `V`, such that the product and the inverse are smooth.

See more: amm-lie-group-valued p.20 -/
structure BanachLieGroup (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] where
  /-- The elements. -/
  carrier : Type
  /-- The product. -/
  [group : Group carrier]
  /-- The topology. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- The charts. -/
  [chartedSpace : ChartedSpace V carrier]
  /-- The product and the inverse are smooth. -/
  [lieGroup : LieGroup 𝓘(ℝ, V) ∞ carrier]

end FurtherTheory
