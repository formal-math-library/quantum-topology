/-
Hyperbolic space of every dimension, as the agreements with the reference folder name it.
-/
import Canon.Hyperbolic.HyperbolicManifold
import Mathlib.CategoryTheory.ConcreteCategory.Bundled

/-!
# Hyperbolic space of the agreements

`RefAgreement.Mostow.HalfSpace n` is the library's hyperbolic space `Hyperbolic.Space n` together
with its metric, as a bundled metric space. It is reducible, so that where a type is expected it
is `Hyperbolic.Space n`, with the metric, the topology and the action of the isometries of that
type.
-/

open CategoryTheory

noncomputable section

namespace RefAgreement.Mostow

/-- Hyperbolic space of dimension `n` in the upper half-space model, as a metric space: for
`n ≥ 1` the points of `ℝⁿ` with positive last coordinate and the hyperbolic distance, and one point
for `n = 0`. The points and the metric are those of `Hyperbolic.Space n` of the library.

See more: standard textbooks
Convention: the metric of curvature -1 is given as its distance `2 arsinh (|x - y| / (2 √(xₙ yₙ)))`, for n ≥ 1; in dimension 0 the space is a single point. -/
abbrev HalfSpace (n : ℕ) : Bundled MetricSpace :=
  ⟨Hyperbolic.Space n, inferInstance⟩

end RefAgreement.Mostow
