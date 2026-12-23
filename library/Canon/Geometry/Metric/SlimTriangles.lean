/-
Geodesic metric spaces with slim triangles.
-/
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Real.Basic

/-!
# Slim triangles

## Main definitions

* `EMetric.IsGeodesic γ L x y`: `γ` is a geodesic of length `L` from `x` to `y`.
* `EMetric.IsSlimHyperbolic X δ`: the space `X` is geodesic and its geodesic triangles are
  `δ`-slim.
-/

open Set

namespace EMetric

variable {X : Type*} [PseudoEMetricSpace X]

/-- The map `γ` is a geodesic of length `L` from `x` to `y`: on `[0, L]` it preserves distances,
and it sends `0` to `x` and `L` to `y`.  Its values outside `[0, L]` are of no concern. -/
def IsGeodesic (γ : ℝ → X) (L : ℝ) (x y : X) : Prop :=
  0 ≤ L ∧ γ 0 = x ∧ γ L = y ∧
    ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, edist (γ s) (γ t) = ENNReal.ofReal |s - t|

variable (X) in
/-- The space `X` is `δ`-hyperbolic in the sense of slim triangles: it is geodesic, any two
points being joined by a geodesic, and in each geodesic triangle every point of a side is at
distance at most `δ` from some point of the union of the other two sides.

See more: masur-minsky-geometry-complex-curves p.6
Convention: distances may a priori be infinite, but a geodesic space has only finite ones; the empty space counts as geodesic; sides are geodesic segments and corners need not be distinct; for `δ < 0`, outside the source's range, the condition is the one for `δ = 0`. -/
def IsSlimHyperbolic (δ : ℝ) : Prop :=
  (∀ x y : X, ∃ (γ : ℝ → X) (L : ℝ), IsGeodesic γ L x y) ∧
    ∀ (x y z : X) (α β γ : ℝ → X) (a b c : ℝ),
      IsGeodesic α a x y → IsGeodesic β b y z → IsGeodesic γ c z x →
        ∀ s ∈ Icc 0 a, ∃ q ∈ β '' Icc 0 b ∪ γ '' Icc 0 c, edist (α s) q ≤ ENNReal.ofReal δ

end EMetric
