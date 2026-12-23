/-
Smooth regular neighbourhoods in manifolds.
-/
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Smooth regular neighbourhoods in manifolds

The sublevel sets, at small levels, of smooth functions that vanish on a given compact set alone.

## Main definition

* `Supplements.IsSmoothRegularNeighbourhood n X N`: the subset `N` of an `n`-manifold is a smooth
  regular neighbourhood of `X`.
-/

open scoped Manifold ContDiff

namespace Supplements

/-- The subset `N` of the smooth `n`-manifold `M` is a **smooth regular neighbourhood** of `X`: it
is compact, and for some smooth function `r ≥ 0` on `M` with zero set `X` and some `ε > 0` it is the
set `{r ≤ ε}` and contains no critical point of `r` outside `X`.  The manifold has no boundary; on
`ℝⁿ` the notion is `Manifold3.IsSmoothRegularNeighbourhood`.

See more: standard textbooks -/
@[nolint unusedArguments]
def IsSmoothRegularNeighbourhood (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] (X N : Set M) : Prop :=
  IsCompact N ∧ ∃ (r : M → ℝ) (ε : ℝ), 0 < ε ∧ ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ r ∧ (∀ x, 0 ≤ r x) ∧
    (∀ x, r x = 0 ↔ x ∈ X) ∧ N = {x | r x ≤ ε} ∧
      ∀ x ∈ N, x ∉ X → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) r x ≠ 0

end Supplements
