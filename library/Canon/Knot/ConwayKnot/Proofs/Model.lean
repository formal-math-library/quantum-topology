/-
One model of the Conway knot is enough.
-/
import Canon.Knot.ConwayKnot.Proofs.Companion
import Canon.Lemmas.Kirby.SmoothZeroTrace.Unique
import Canon.Lemmas.Knot.DiagramUnique

/-!
# One model of the Conway knot

A Conway knot is isotopic to any other or to its reverse, so a 0-trace of one is one of all, and
a companion of one model serves every Conway knot.

* `Knot.IsConwayKnot.isSmoothZeroTrace_of`: the Conway knots have the same 0-traces.
* `Knot.conwayKnot_exists_trace_companion_of_model`: the statement from one model.
-/

open scoped Manifold ContDiff

namespace Knot

/-- **The Conway knots have the same 0-traces.** -/
theorem IsConwayKnot.isSmoothZeroTrace_of
    {C C₀ : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hC : IsConwayKnot C)
    (hC₀ : IsConwayKnot C₀) {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {o : Manifold.Orientation (𝓡∂ 4) W} (h : Kirby.IsSmoothZeroTrace C₀ W o) :
    Kirby.IsSmoothZeroTrace C W o := by
  obtain ⟨a, ha⟩ := hC
  obtain ⟨b, hb⟩ := hC₀
  rcases ha.isotopicB_or_reverse hb with e | e
  · exact h.of_isotopicB e.symm
  · exact h.reverse.of_isotopicB e.symm

/-- **The companion statement from one model**: one Conway knot with a companion of nonzero
Rasmussen invariant and diffeomorphic 0-trace. -/
theorem conwayKnot_exists_trace_companion_of_model
    {C₀ K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hC₀ : IsConwayKnot C₀) (hs : rasmussenInvariant K' ≠ 0)
    (h : ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
        (_ : IsManifold (𝓡∂ 4) ∞ W) (o : Manifold.Orientation (𝓡∂ 4) W)
        (W' : Type) (_ : TopologicalSpace W') (_ : ChartedSpace (EuclideanHalfSpace 4) W')
        (_ : IsManifold (𝓡∂ 4) ∞ W') (o' : Manifold.Orientation (𝓡∂ 4) W'),
        Kirby.IsSmoothZeroTrace K' W o ∧ Kirby.IsSmoothZeroTrace C₀ W' o' ∧
          o.Diffeomorphic o') :
    ∀ C : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, IsConwayKnot C →
      ∃ K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        rasmussenInvariant K' ≠ 0 ∧
        ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
          (_ : IsManifold (𝓡∂ 4) ∞ W) (o : Manifold.Orientation (𝓡∂ 4) W)
          (W' : Type) (_ : TopologicalSpace W') (_ : ChartedSpace (EuclideanHalfSpace 4) W')
          (_ : IsManifold (𝓡∂ 4) ∞ W') (o' : Manifold.Orientation (𝓡∂ 4) W'),
          Kirby.IsSmoothZeroTrace K' W o ∧ Kirby.IsSmoothZeroTrace C W' o' ∧
            o.Diffeomorphic o' := by
  intro C hC
  obtain ⟨W, _, _, _, o, W', _, _, _, o', hK, hW', ho⟩ := h
  exact ⟨K', hs, W, inferInstance, inferInstance, inferInstance, o, W', inferInstance,
    inferInstance, inferInstance, o', hK, hC.isSmoothZeroTrace_of hC₀ hW', ho⟩

end Knot
