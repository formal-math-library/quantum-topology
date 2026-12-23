import Canon.DefectTQFT.Orbifold.DualGraph

/-!
# Smoothed barycentric coordinates and smooth dual strata

The barycentric coordinates of a `C¹` triangulation of a smooth manifold are not smooth.  A smooth
map `l` is a choice of *smoothed coordinates* if it is uniformly close to them and if, in the
directions of the simplices at their large coordinates, it grows as they do.  The strata of the dual
are then smooth: that of the simplex `s` consists of the points at which the functions `l · v` with
`v` in `s` are the largest ones.  All choices of smoothed coordinates form a convex set.

## Main definitions

* `TriangulationB.IsSmoothedAt`: the conditions on smoothed coordinates at a point.
* `TriangulationB.IsSmoothed`: smoothed coordinates.
* `TriangulationB.dualStratum`: the strata of the dual.
-/

open Set Filter Topology
open DefectTQFT (coordinates)
open scoped Manifold ContDiff

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (T : TriangulationB M) (ε : ℝ)

/-- At the point `x` the values of `l` are barycentric coordinates smoothed up to `ε`: they differ
from the barycentric coordinates by less than `ε`, and if the barycentric coordinates of a curve `γ`
through `x` move with a constant velocity `c ≠ 0` that changes only coordinates which are at least
`ε` at `x`, then so do, on average, the values of `l`: the derivative of `∑ v, c v * l (γ a) v` is
positive. -/
structure IsSmoothedAt (l : M → Fin T.numVertices → ℝ) (x : M) : Prop where
  norm_sub_lt : ‖l x - coordinates T x‖ < ε
  deriv_pos : ∀ c : Fin T.numVertices → ℝ, c ≠ 0 → ∑ v, c v = 0 →
    (∀ v, c v ≠ 0 → ε ≤ coordinates T x v) →
    ∀ γ : ℝ → M, (∀ᶠ a in 𝓝 0, coordinates T (γ a) = coordinates T x + a • c) →
      0 < deriv (fun a => ∑ v, c v * l (γ a) v) 0

/-- Barycentric coordinates of the triangulation `T` of the smooth manifold `M`, smoothed up to
`ε`. -/
structure IsSmoothed (l : M → Fin T.numVertices → ℝ) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ, Fin T.numVertices → ℝ) ∞ l
  isSmoothedAt : ∀ x, T.IsSmoothedAt ε l x

/-- The stratum of the dual that belongs to the simplex `s`: the functions `l · v` with `v` in `s`
are the largest ones. -/
def dualStratum (l : M → Fin T.numVertices → ℝ) (s : Finset (Fin T.numVertices)) : Set M :=
  {x | ∀ v, v ∈ s ↔ ∀ w, l x w ≤ l x v}

end TriangulationB
