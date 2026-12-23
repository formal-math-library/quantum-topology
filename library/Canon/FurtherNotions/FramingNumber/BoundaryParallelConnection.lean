/-
Connections on a bounding four-manifold for which the boundary framing is parallel.
-/
import Canon.Manifold.FramingNumber

/-!
# Connections for which a boundary framing is parallel

Let `W` be a compact oriented four-manifold bounded by `M`, and `τ` a smooth framing of `M`.  The
outward normal `ν` and `τ` make up a frame `(ν, τ)` of the tangent bundle of `W` along the boundary,
which the collar of `W` extends to a neighbourhood of the boundary.

## Main definitions

* `ComparisonTheorems.FramingNumber.BoundaryParallelConnection W hτ`: the smooth connections on the
  tangent bundle of `W` for which `(ν, τ)` is parallel near the boundary.
-/

open scoped Manifold ContDiff

namespace ComparisonTheorems.FramingNumber

/-- A **smooth connection on the tangent bundle of `W` for which the frame `(ν, τ)` is parallel near
the boundary**, for a compact oriented four-manifold `W` bounded by `M`, its outward normal `ν` and
a smooth framing `τ` of `M`.  The collar of `W` carries the frame to a neighbourhood of the
boundary.

See more: standard textbooks
Convention: `τ` is any smooth field of frames, positive or not. -/
structure BoundaryParallelConnection {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (W : BordismB.Bounding (𝓡 3) M o)
    {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) Set.univ) extends
    CovariantDerivative ((𝓡∂ 1).prod (𝓡 3)) (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3))
      (fun x : W.carrier => TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x) where
  /-- The connection is smooth. -/
  contMDiff : CovariantDerivative.ContMDiffCovariantDerivative toCovariantDerivative ∞
  /-- The four fields of the frame are parallel on a neighbourhood of the boundary. -/
  isParallel : Manifold.IsParallelNearBoundary W τ toCovariantDerivative

end ComparisonTheorems.FramingNumber
