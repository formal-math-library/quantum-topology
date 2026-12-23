/-
The trace embedding lemma: proof.
-/
import Canon.Kirby.ZeroTrace.Statements
import Canon.Lemmas.Kirby.ZeroTrace.ImmersionOfSlice
import Canon.Lemmas.Kirby.ZeroTrace.SphereEmbedding
import Canon.Lemmas.Kirby.ZeroTraceExistence
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Manifold.HalfSpaceImmersion

/-!
# Proof of the trace embedding lemma

A trace that immerses injectively in `ℝ⁴` gives a slice disc: after normalising on the ball, the
core of the handle lies outside and is inverted in the sphere.  A slice disc turned inside out,
with its tube, receives the handle.  A trace embedded in the 4-sphere misses a point once pushed
into its interior.  The last clause follows as the second depends only on the trace.

## Main result

* `Knot.trace_embedding_lemma_proved`: the trace embedding lemma.
-/

open Function
open scoped Manifold ContDiff

namespace Knot

/-- An injectively immersed diffeomorphic image carries sliceness from one knot to the other. -/
theorem isSlice_of_diffeomorph_trace
    {K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {W W' : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W']
    [IsManifold (𝓡∂ 4) ∞ W'] {o : Manifold.Orientation (𝓡∂ 4) W}
    {o' : Manifold.Orientation (𝓡∂ 4) W'} (h : Kirby.IsZeroTrace K W o)
    (h' : Kirby.IsZeroTrace K' W' o') (Φ : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W') (hK : IsSlice K') :
    IsSlice K := by
  obtain ⟨T, -, ⟨G⟩⟩ := h.exists_traceGluing
  obtain ⟨T', hlk', ⟨G'⟩⟩ := h'.exists_traceGluing
  obtain ⟨f, hf, hfi, hfd⟩ := G'.exists_immersion_of_isSlice hlk' hK
  refine G.isSlice_of_immersion (hf.comp Φ.contMDiff) (hfi.comp Φ.injective) fun x => ?_
  rw [mfderiv_comp x (hf.mdifferentiableAt (by simp)) (Φ.contMDiff.mdifferentiableAt (by simp))]
  exact (hfd _).comp (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective

/-- **Trace embedding lemma.**  Every knot has a 0-trace; the knot is slice exactly when the trace
embeds smoothly in the 4-sphere, and exactly when it does in `ℝ⁴`; so knots with diffeomorphic
traces are both slice or both not.

Route: the source leaves the lemma as an exercise; the proof is the usual one. A trace exists, by
gluing the bidisc to the ball along a zero-framed tube and rounding the corner
(`Kirby.exists_isZeroTrace`). An embedded trace, straightened on the ball by the disc theorem of
Palais and Cerf (`Manifold.exists_supportedFamily_eqOn_ball`), leaves the core of the handle
outside the ball, and inversion makes it a slice disc
(`Kirby.TraceGluing.isSlice_of_sphereEmbedding`, `Kirby.TraceGluing.isSlice_of_immersion`).
Conversely a slice disc has a tube (`Knot.Tube.exists_discTube`), which extends the zero-framed
one, as the meridian has infinite order in the homology of the complement
(`Knot.Tube.eq_zero_of_twisted_discTube`); inverted, it lies outside the ball
(`Kirby.TraceGluing.exists_outsideTube`), and the trace, pushed into its interior
(`Manifold.exists_inward_push`), immerses into the ball with this tube
(`Kirby.TraceGluing.exists_immersion_of_isSlice`). -/
theorem trace_embedding_lemma_proved :
    (∀ K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
        (_ : IsManifold (𝓡∂ 4) ∞ W) (o : Manifold.Orientation (𝓡∂ 4) W),
        Kirby.IsZeroTrace K W o) ∧
    (∀ (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (W : Type)
      [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
      (o : Manifold.Orientation (𝓡∂ 4) W), Kirby.IsZeroTrace K W o →
        (IsSlice K ↔ ∃ f : W → Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1,
          Manifold.IsSmoothEmbedding (𝓡∂ 4) (𝓡 4) ∞ f) ∧
        (IsSlice K ↔ ∃ f : W → EuclideanSpace ℝ (Fin 4),
          Manifold.IsSmoothEmbedding (𝓡∂ 4) (𝓡 4) ∞ f)) ∧
    ∀ (K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (W : Type)
      [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
      (o : Manifold.Orientation (𝓡∂ 4) W) (W' : Type) [TopologicalSpace W']
      [ChartedSpace (EuclideanHalfSpace 4) W'] [IsManifold (𝓡∂ 4) ∞ W']
      (o' : Manifold.Orientation (𝓡∂ 4) W'), Kirby.IsZeroTrace K W o →
        Kirby.IsZeroTrace K' W' o' → Nonempty (W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W') →
          (IsSlice K ↔ IsSlice K') := by
  refine ⟨Kirby.exists_isZeroTrace, ?_, ?_⟩
  · intro K W _ _ _ o h
    obtain ⟨T, hlk, ⟨G⟩⟩ := h.exists_traceGluing
    have := G.compactSpace
    refine ⟨⟨fun hK => ?_, fun ⟨f, hf⟩ => G.isSlice_of_sphereEmbedding hf⟩,
      ⟨fun hK => ?_, fun ⟨f, hf⟩ => ?_⟩⟩
    · obtain ⟨f, hf, hfi, hfd⟩ := G.exists_immersion_of_isSlice hlk hK
      exact G.exists_sphereEmbedding hf hfi hfd
    · obtain ⟨f, hf, hfi, hfd⟩ := G.exists_immersion_of_isSlice hlk hK
      exact ⟨f, Manifold.HalfSpace.isSmoothEmbedding_of_injective_mfderiv (by simp) hf hfi hfd⟩
    · exact G.isSlice_of_immersion hf.contMDiff hf.isEmbedding.injective fun x =>
        Manifold.IsImmersionAt.mfderiv_injective (by simp) (hf.isImmersion.isImmersionAt x)
  · intro K K' W _ _ _ o W' _ _ _ o' h h' ⟨Φ⟩
    exact ⟨fun hK => isSlice_of_diffeomorph_trace h' h Φ.symm hK,
      fun hK => isSlice_of_diffeomorph_trace h h' Φ hK⟩

end Knot
