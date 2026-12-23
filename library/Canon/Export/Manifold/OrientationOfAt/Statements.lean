/-
Preservation of orientation spreads over connected manifolds.
-/
import Canon.Export.Manifold.Orientation
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# One point decides preservation of orientation

The statement that an injective continuous map out of a connected manifold which preserves
orientation at one point preserves it everywhere.
-/

universe u

namespace Export.Manifold

/-- Let `M` and `N` be topological manifolds of the same dimension `n`, with `M` connected, and
with orientations `o` and `o'`.  A continuous injective map `f : M → N` is an open embedding, at
every point it carries the generator `o y` to `o' (f y)` or to its negative, so induces an
isomorphism of local homology, and if it preserves orientation at one point `x` then it preserves
orientation at every point.

Catalogue: qt-thm-w-export-istopologicallyorientationpreserving-of-at -/
theorem preservesOrientationAt_of_at {n : ℕ} {M N : Type u} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [ConnectedSpace M] [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (o : TopManifold.ROrientation ℤ n M) (o' : TopManifold.ROrientation ℤ n N) {f : M → N}
    (hf : Continuous f) (hi : Function.Injective f) :
    Topology.IsOpenEmbedding f ∧
      (∀ y, PreservesOrientationAt o o' f y ∨
        PreservesOrientationAt o (reverseOrientation o') f y) ∧
      ∀ x, PreservesOrientationAt o o' f x → ∀ y, PreservesOrientationAt o o' f y := sorry

end Export.Manifold
