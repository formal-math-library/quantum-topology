import Canon.FiniteTypeFoundations.ComplexVolume
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.UniformSign

/-!
# The orientation of a hyperbolic manifold

A complete hyperbolic structure whose projection from hyperbolic space is a local diffeomorphism is
that of exactly one of the two orientations of an oriented manifold.

## Main results

* `FiniteTypeFoundations.isOrientedUniformisation_neg_iff`
-/

open Hyperbolic
open scoped Manifold

namespace FiniteTypeFoundations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- If the projection from hyperbolic space, in the coordinates `(Re z, Im z, log t)`, is a local
diffeomorphism, a hyperbolic structure is that of `(M, -o)` exactly when it is not that of
`(M, o)`. -/
theorem isOrientedUniformisation_neg_iff (o : Manifold.Orientation I M) {S : CompleteStructure M}
    (hS : IsLocalDiffeomorph (𝓡 3) I 1 fun x : EuclideanSpace ℝ (Fin 3) =>
      S.proj (.mk (x 0 + x 1 * Complex.I) (Real.exp (x 2)) (Real.exp_pos _))) :
    IsOrientedUniformisation (-o) S ↔ ¬ IsOrientedUniformisation o S := by
  refine ⟨fun h h' => (h' 0).not_neg (h 0), fun h => ?_⟩
  rcases (Manifold.Orientation.euclidean 3).forall_preservesAt_or_forall_neg o le_rfl
    isPreconnected_univ fun x _ => hS x with h' | h'
  · exact (h fun x => h' x trivial).elim
  · exact fun x => h' x trivial

end FiniteTypeFoundations
