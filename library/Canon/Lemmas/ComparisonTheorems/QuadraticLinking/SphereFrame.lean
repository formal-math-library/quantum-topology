/-
A positive frame of the 3-sphere.
-/
import Canon.Lemmas.Manifold.QuaternionFrame
import Canon.Lemmas.NegativeDefiniteFilling.Domain.CollarFrame

/-!
# A positive frame of the 3-sphere

The unit quaternions have a framing, and framings are positive frames.

## Main results

* `ComparisonTheorems.QuadraticLinking.isPositiveFrame_of_isFraming`
* `ComparisonTheorems.QuadraticLinking.exists_isPositiveFrame_sphere`
-/

open scoped Manifold ContDiff
open Module FloerAnalysis

namespace ComparisonTheorems.QuadraticLinking

/-- A framing is a positive frame. -/
theorem isPositiveFrame_of_isFraming {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M}
    {F : ∀ p : M, EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hF : Manifold.IsFraming o F) :
    IsPositiveFrame o fun p => LinearMap.toContinuousLinearMap (F p).toLinearMap where
  continuous := hF.1
  bijective p := (F p).bijective
  positive p B hB := by
    rw [← hF.2 p, show B = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (F p) from
      Basis.eq_of_apply_eq fun i => by simp [hB], show
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (F p)).reindex
          (finCongr finrank_euclideanSpace_fin.symm) =
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
          (finCongr finrank_euclideanSpace_fin.symm)).map (F p) from
      Basis.eq_of_apply_eq fun i => by simp, Basis.orientation_map]
    exact congrArg _ (Basis.orientation_reindex _ _)

/-- The 3-sphere has a positive frame. -/
theorem exists_isPositiveFrame_sphere : ∃ e, IsPositiveFrame (Manifold.sphereOrientation 3) e :=
  ⟨_, isPositiveFrame_of_isFraming Manifold.isFraming_quatFrame⟩

end ComparisonTheorems.QuadraticLinking
