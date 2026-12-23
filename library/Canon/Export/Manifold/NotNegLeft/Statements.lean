/-
A map does not preserve orientation for an orientation and for its reverse.
-/
import Canon.Export.Manifold.Orientation
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Preservation at a point fails for the reversed orientation

The statement that a map which preserves orientation at a point does not preserve it there when
the orientation of the source is reversed.
-/

universe u

namespace Export.Manifold

/-- Let `M` and `N` be topological manifolds of dimension `n ≥ 1` with orientations `o` and `o'`.
If a map which is continuous at `x` preserves orientation at `x` for `o` and `o'`, then it
does not for the reversed orientation `-o` and `o'`.

Catalogue: qt-thm-w-export-istopologicallyorientationpreservingat-not-neg-left -/
theorem preservesOrientationAt_not_neg_left {n : ℕ} [NeZero n] {M N : Type u} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (o : TopManifold.ROrientation ℤ n M) (o' : TopManifold.ROrientation ℤ n N)
    {f : M → N} {x : M} (hf : ContinuousAt f x)
    (h : PreservesOrientationAt o o' f x) : ¬ PreservesOrientationAt (reverseOrientation o) o' f x := sorry

end Export.Manifold
