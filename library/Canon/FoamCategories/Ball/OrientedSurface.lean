/-
Compact oriented surfaces embedded in a manifold.
-/
import Canon.Manifold.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Compact oriented surfaces in a manifold

A compact oriented smooth surface in a manifold is recorded by its points, its boundary points and
the positively oriented bases of its tangent planes, so that surfaces are compared as subsets with
orientations and not as parametrisations.

## Main definitions

* `FoamCat.OrientedSurface I W`: compact oriented smooth surfaces in `W`.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace FoamCat

/-- A compact oriented smooth surface in the manifold `W`, possibly with boundary, closed
components or no points at all.

* `carrier` is its set of points and `boundary` the set of its boundary points.
* `frames` is the set of positively oriented bases of its tangent planes, as pairs of vectors.

All three come from a smooth embedding of some compact oriented 2-manifold with boundary.

See more: mww-invariants-4-manifolds p.22
See more: mww-invariants-4-manifolds p.26
See more: mww-invariants-4-manifolds p.25
Convention: embedded, as on pp. 25 and 26, not immersed; two surfaces are equal when they are the same subset with the same boundary and orientation; unframed, where p. 25's are framed; where it is properly embedded is demanded of cobordisms. -/
@[ext]
structure OrientedSurface {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (W : Type*) [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold I ∞ W] where
  /-- The points of the surface. -/
  carrier : Set W
  /-- The boundary points of the surface. -/
  boundary : Set W
  /-- The positively oriented bases of the tangent planes. -/
  frames : Set (TangentBundle I W × TangentBundle I W)
  /-- An embedded compact oriented surface gives the three sets. -/
  exists_parametrization' : ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S)
    (_ : CompactSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
    (_ : IsManifold (𝓡∂ 2) ∞ S) (oS : Manifold.Orientation (𝓡∂ 2) S) (ι : S → W),
    ContMDiff (𝓡∂ 2) I ∞ ι ∧ Function.Injective ι ∧
    (∀ s, Function.Injective (mfderiv (𝓡∂ 2) I ι s)) ∧
    carrier = Set.range ι ∧ boundary = ι '' (𝓡∂ 2).boundary S ∧
    frames = {p | ∃ (s : S) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun s) ∧
      p = (⟨ι s, mfderiv (𝓡∂ 2) I ι s (b 0)⟩, ⟨ι s, mfderiv (𝓡∂ 2) I ι s (b 1)⟩)}

end FoamCat

end
