/-
The distance and the volume of a hyperbolic manifold, as the agreements name them.
-/
import Canon.Hyperbolic.GeometricNearness

/-!
# Distance and volume of hyperbolic manifolds in the agreements

The library's distance, finiteness of the volume and completeness with finite volume of a
hyperbolic structure, named for the comparison with the reference folder. Each abbreviates the
library's declaration, reducibly.

## Main definitions

* `RefAgreement.Mostow.structureEDist S`
* `RefAgreement.Mostow.HasFiniteTotalVolume S`
* `RefAgreement.Mostow.IsCompleteOfFiniteTotalVolume S`
-/

open scoped ENNReal

noncomputable section

namespace RefAgreement.Mostow

variable {M : Type*} [TopologicalSpace M]

/-- The distance of two points of a hyperbolic manifold: the infimum of the lengths of the paths
that join them, a path being cut into finitely many pieces that each lie in the domain of a chart
and are measured there by the distance of hyperbolic space of curvature `-1`.

See more: standard textbooks
Convention: the value is a non-negative extended real number, infinite when no path joins the points. -/
abbrev structureEDist {d : ℕ} (S : Hyperbolic.ManifoldStructure d M) (x y : M) : ℝ≥0∞ :=
  S.pathEDist x y

/-- A hyperbolic manifold of dimension `n + 1` has finite volume: countably many pieces of chart
domains cover it whose images in the upper half-space have hyperbolic volumes
`∫ dx₀ ⋯ dxₙ / xₙⁿ⁺¹` with a finite sum.

See more: standard textbooks
Convention: the volume is that of curvature -1, and completeness is not required. -/
abbrev HasFiniteTotalVolume {n : ℕ} (S : Hyperbolic.ManifoldStructure (n + 1) M) : Prop :=
  S.HasFiniteVolume

/-- A hyperbolic manifold of dimension `n + 1` is complete for the distance given by the lengths
of its paths, and has finite volume.

See more: standard textbooks
Convention: the manifold need not be connected, points joined by no path then being at infinite distance. -/
abbrev IsCompleteOfFiniteTotalVolume {n : ℕ} (S : Hyperbolic.ManifoldStructure (n + 1) M) :
    Prop :=
  S.IsCompleteOfFiniteVolume

end RefAgreement.Mostow

end
