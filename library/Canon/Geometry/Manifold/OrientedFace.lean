/-
Oriented faces of manifolds with corners.
-/
import Canon.Manifold.SpinBoundary

/-!
# Oriented faces

The boundary of a manifold with corners `W` is put together from smooth pieces, the faces of `W`. An
orientation of `W` orients each of them, with the rule that a vector pointing out of `W` comes
first. Faces are given here by maps to `W`, since Mathlib's boundary is a set.

## Main definition

* `ComplementaryLemmas.IsOrientedFace I oN A j oW`: the map `j` takes the part `A` of the oriented manifold
  `N` to a face of the oriented manifold `W`, with its boundary orientation.
-/

open Function Manifold Module Set
open scoped ContDiff Manifold

namespace ComplementaryLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {W : Type*} [TopologicalSpace W] [ChartedSpace H' W]
  [IsManifold J 1 W]

variable (I) in
/-- The part `A` of the manifold `N`, whose tangent spaces have the orientations `oN`, is an
**oriented face** of the manifold `W` with the orientation `oW`, by the map `j`. On `A` this map is
smooth, goes to the boundary of `W` and has injective differentials, and the dimension of `W` is one
more than that of `N`. A basis of a tangent space of `N` is positive exactly when its image becomes
a positive basis of the tangent space of `W` after a vector that points out of `W` is put first. At
a corner of `W` this vector points out of all faces that meet there. The part `A` may be closed,
like a disk in a vector space; the differentials are then taken within `A`. -/
def IsOrientedFace (oN : ∀ x : N, _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E)))
    (A : Set N) (j : N → W) (oW : Manifold.Orientation J W) : Prop :=
  ContMDiffOn I J ∞ j A ∧ MapsTo j A (J.boundary W) ∧
    (∀ x ∈ A, Injective (mfderivWithin I J j A x)) ∧
    ∃ h : finrank ℝ E + 1 = finrank ℝ E', ∀ x ∈ A,
      ∀ (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x))
        (c : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace J (j x))),
        IsOutwardPointing J (j x) (c (Fin.cast h 0)) →
          (∀ i : Fin (finrank ℝ E), c (Fin.cast h i.succ) = mfderivWithin I J j A x (b i)) →
            (b.orientation = oN x ↔ c.orientation = oW.toFun (j x))

end ComplementaryLemmas
