/-
Closed hyperbolic 3-manifolds are the closed 3-manifolds of constant curvature `-1`.
-/
import Canon.Lemmas.Checks.Hyperbolic.ClosedMetricForm
import Canon.Lemmas.Riemannian.CompactComplete

/-!
# Closed hyperbolic 3-manifolds and metrics of constant curvature

`Hyperbolic.nonempty_completeStructure_iff_exists_constantCurvature`: a compact connected space is
the orbit space of a free and properly discontinuous group of isometries of hyperbolic 3-space if
and only if it is homeomorphic to a compact connected smooth 3-manifold without boundary that has a
Riemannian metric of constant sectional curvature `-1`.
-/

open Set
open scoped Manifold ContDiff

universe u

namespace Hyperbolic

/-- **Closed hyperbolic 3-manifolds.** A compact connected space has a complete hyperbolic structure
if and only if it is homeomorphic to a compact connected smooth 3-manifold without boundary with a
Riemannian metric of constant sectional curvature `-1`. -/
theorem nonempty_completeStructure_iff_exists_constantCurvature {N : Type u} [TopologicalSpace N]
    [CompactSpace N] [ConnectedSpace N] :
    Nonempty (CompleteStructure N) ↔
      ∃ (M : Type u) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
        (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
        (_ : IsManifold (𝓡 3) ∞ M)
        (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
          (fun x : M => TangentSpace (𝓡 3) x)),
        Riemannian.HasConstantCurvature g (-1) ∧ Nonempty (N ≃ₜ M) := by
  constructor
  · intro h
    obtain ⟨h2, hc, hm, g, -, hg⟩ := nonempty_completeStructure_iff_exists_metric.1 h
    exact ⟨N, inferInstance, h2, inferInstance, inferInstance, hc, hm, g, hg, ⟨.refl N⟩⟩
  · rintro ⟨M, _, _, _, _, _, _, g, hg, ⟨e⟩⟩
    obtain ⟨S⟩ := nonempty_completeStructure_iff_exists_metric.2
      ⟨inferInstance, _, _, g, .of_compactSpace g, hg⟩
    exact ⟨{ S with homeomorph := e.trans S.homeomorph }⟩

end Hyperbolic
