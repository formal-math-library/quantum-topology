/-
Preservation of orientation is locally constant.
-/
import Canon.Export.Manifold.Orientation
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Local constancy of preservation of orientation

The statement that whether a local embedding preserves orientation does not change near a point.
-/

universe u

namespace Export.Manifold

open Filter Topology

/-- Let `M` and `N` be oriented topological manifolds of dimension `n`, and let `f` be continuous
and injective on an open set `U` of `M`.  Near every point `x` of `U` the map preserves
orientation exactly at all points or at none, according as it does at `x`.

Catalogue: qt-thm-w-export-istopologicallyorientationpreservingat-eventually-iff -/
theorem preservesOrientationAt_eventually_iff {n : ℕ} {M N : Type u} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (o : TopManifold.ROrientation ℤ n M) (o' : TopManifold.ROrientation ℤ n N) {f : M → N}
    {U : Set M} (hU : IsOpen U) (hf : ContinuousOn f U) (hi : Set.InjOn f U) {x : M}
    (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, PreservesOrientationAt o o' f y ↔ PreservesOrientationAt o o' f x := sorry

end Export.Manifold
