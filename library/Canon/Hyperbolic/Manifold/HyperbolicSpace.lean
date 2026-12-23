/-
Hyperbolic 3-space as a metric space.
-/
import Canon.Hyperbolic.UpperHalfSpace
import Mathlib.CategoryTheory.ConcreteCategory.Bundled

/-!
# Hyperbolic 3-space

Hyperbolic 3-space is the set of the points `(z, t)` of `ℂ × ℝ` with `t > 0`, with the hyperbolic
metric. The library has these points as the type `Hyperbolic.UpperHalfSpace` and the metric as an
instance on it; this file puts the two together.

## Main definitions

* `ComparisonTheorems.H3`: hyperbolic 3-space, a metric space. Its isometry group is `H3 ≃ᵢ H3`.
-/

namespace ComparisonTheorems

/-- Hyperbolic 3-space `H³`, a metric space: its points are the pairs `(z, t)` of `ℂ × ℝ` with
`t > 0`, and its metric is the hyperbolic distance `Hyperbolic.UpperHalfSpace.hyperbolicDist`, the
geodesic distance of the Riemannian metric `(dx² + dy² + dt²) / t²`, where `z = x + i y`.

See more: purcell-hyperbolic-knot-theory p.49
Convention: the metric is given by its distance function and not by its first fundamental form. -/
noncomputable abbrev H3 : CategoryTheory.Bundled MetricSpace :=
  ⟨Hyperbolic.UpperHalfSpace, inferInstance⟩

end ComparisonTheorems
