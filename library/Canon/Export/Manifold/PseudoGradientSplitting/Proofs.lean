import Canon.Export.Manifold.PseudoGradientSplitting.Statements
import Canon.Bridge.Proofs.Export.Manifold.MorseSplitting

/-!
# Splittings of pseudo-gradients: proof

The given family of integral curves is the flow of the field, by uniqueness of integral curves,
and the older existence theorem of cuts applies to it.
-/

open Filter Manifold
open scoped Manifold ContDiff Topology

namespace Export.Manifold

/-- A pseudo-gradient of a Morse function on a closed three-manifold without orbits from high into
low critical points has a splitting.

Route: in place of Milnor's rearrangement of critical values (Theorem 4.1) the separating function
is built directly from the basins of the flow by the older
`Canon.HasNoConnection.exists_isFlowCut`, through
`Export.Manifold3.exists_flowCut_of_noConnection`; the indices are read on positive planes by
`Export.Manifold3.isLowCritical_iff`, and the given curves are identified with the smooth flow
`Canon.exists_isFlowOf` by `Export.Manifold3.isFlowOf_of_integralCurves`. -/
theorem exists_isSplitting_of_noConnection_proved {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction 3 f) {X : ∀ x : M, TangentSpace (𝓡 3) x}
    (hX : IsPseudoGradient 3 f X) {φ : ℝ → M → M}
    (hφ : ∀ x, φ 0 x = x ∧ IsMIntegralCurve (fun t => φ t x) X)
    (hno : ∀ x a b, IsNondegenerateCriticalPointB (𝓡 3) f a →
      IsNondegenerateCriticalPointB (𝓡 3) f b → 1 < morseIndexB (𝓡 3) f a →
      morseIndexB (𝓡 3) f b ≤ 1 → Tendsto (fun t => φ t x) atBot (𝓝 a) →
      ¬Tendsto (fun t => φ t x) atTop (𝓝 b)) :
    ∃ h : M → ℝ, IsSplitting f X h := by
  obtain ⟨h, hh, hpos, hneg⟩ := Manifold3.exists_flowCut_of_noConnection hf.contMDiff
    hf.nondegenerate hX.contMDiff_field hX.eq_zero hX.pos hφ
    fun x a b ha hb => hno x a b (hf.nondegenerate a ha) (hf.nondegenerate b hb)
  refine ⟨h, hX, hh, hpos, fun p hp => (hneg p hp).2,
    fun p hp h2 => lt_of_le_of_ne (not_lt.1 fun hlt => ?_) fun h0 => ?_⟩
  · have := (hneg p hp).1 hlt
    omega
  · have := hpos p h0.symm
    rw [hX.eq_zero p hp, map_zero] at this
    exact lt_irrefl _ this

end Export.Manifold
