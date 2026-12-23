/-
The amplitude of the reversed bordism is the adjoint.
-/
import Canon.Bordism.Reverse
import Canon.Lemmas.FiniteGauge.AmplitudeThree
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.FiniteGauge.AmplitudeGauge
import Canon.Lemmas.FiniteGauge.BundleIntegralLinear
import Canon.Lemmas.FiniteGauge.RestrictionIntegral
import Canon.Lemmas.Manifold.ModelTopology

/-!
# The amplitude of the reversed bordism

A bordism with the opposite orientation has the same flat bundles and the negatives of its
fundamental cycles, so its action is the conjugate.  Integrating first over the bundles of one
end and then over the bundles on the bordism with that restriction, or the other way round, is
integrating over all flat bundles on the bordism: the amplitude of the reversed bordism is the
adjoint of the amplitude, for the hermitian forms of the state spaces of the two ends.

## Main results

* `FiniteGauge.IsAmplitude₃.adjoint`: the amplitude of the reversed bordism is the adjoint.
-/

open AlgebraicTopology BordismB
open scoped ComplexConjugate Manifold

noncomputable section

namespace FiniteGauge

variable {G : Type*} [Group G] {α : G → G → G → Circle} {hα : groupCohomology.IsMulCocycle₃B α}
  {S S' : ClosedOrientedManifold 2}

/-- **The amplitude of the reversed bordism is the adjoint** of the amplitude, for the
hermitian forms of the two state spaces: for an amplitude `Φ` of a bordism `W` from `S` to `S'`
and an amplitude `Ψ` of the bordism with the opposite orientation, `(Φ u, v) = (u, Ψ v)`.  Both
are the integral, over all flat bundles on `W`, of the conjugate of the action times the
conjugate of `u` on the incoming end times `v` on the outgoing end. -/
theorem IsAmplitude₃.adjoint [Finite G] {W : BordismB S S'}
    {Φ : StateSpace₃ α hα S →ₗ[ℂ] StateSpace₃ α hα S'}
    {Ψ : StateSpace₃ α hα S' →ₗ[ℂ] StateSpace₃ α hα S} (hΦ : IsAmplitude₃ α hα W Φ)
    (hΨ : IsAmplitude₃ α hα W.reverse Ψ) {B : StateSpace₃ α hα S → StateSpace₃ α hα S → ℂ}
    {B' : StateSpace₃ α hα S' → StateSpace₃ α hα S' → ℂ} (hB : StateSpace₃.IsInner B)
    (hB' : StateSpace₃.IsInner B') (u : StateSpace₃ α hα S) (v : StateSpace₃ α hα S') :
    B' (Φ u) v = B u (Ψ v) := by
  obtain ⟨y, hy⟩ := S.exists_isFundamentalCycle
  obtain ⟨y', hy'⟩ := S'.exists_isFundamentalCycle
  obtain ⟨w, hw, hbd⟩ := W.exists_isFundamentalCycle_boundary_eq hy hy'
  rw [hB' y' hy' (Φ u) v, hB y hy u (Ψ v)]
  -- the integrand on the bordism
  let F : PathTransport W.carrier G → ℂ := fun ρ =>
    conj ((chainPhase (ρ.cochain₃ α) w : ℂ) * u (ρ.comap W.inEnd) y) * v (ρ.comap W.outEnd) y'
  have hF : ∀ (ρ : PathTransport W.carrier G) (k : W.carrier → G), F (ρ.gauge k) = F ρ := by
    intro ρ k
    have g := amplitude_integrand_gauge_out hα W u w y y' hy hbd ρ k
    have e1 : (ρ.gauge k).comap W.outEnd = (ρ.comap W.outEnd).gauge (k ∘ W.outEnd) :=
      PathTransport.ext' fun γ => rfl
    change conj ((chainPhase ((ρ.gauge k).cochain₃ α) w : ℂ) *
      u ((ρ.gauge k).comap W.inEnd) y) * v ((ρ.gauge k).comap W.outEnd) y' = _
    rw [g, e1, v.2.2.1 _ _ y' hy', map_mul, ← Circle.coe_inv_eq_conj]
    change _ = conj ((chainPhase (ρ.cochain₃ α) w : ℂ) * u (ρ.comap W.inEnd) y) *
      v (ρ.comap W.outEnd) y'
    have hne : ((chainPhase ((ρ.comap W.outEnd).prism₃ α (k ∘ W.outEnd)) y' : Circle) : ℂ) ≠
        0 := Circle.coe_ne_zero _
    rw [Circle.coe_inv]
    field_simp
  have hL : ∀ τ' : PathTransport S'.carrier G, conj ((Φ u) τ' y') * v τ' y' =
      bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = τ'} F := by
    intro τ'
    rw [hΦ u τ' w y y' hw hy hy' hbd, conj_bundleIntegral, ← bundleIntegral_mul_const]
    refine bundleIntegral_congr_of_mem _ _ fun ρ hρ => ?_
    have hρ' : ρ.comap W.outEnd = τ' := hρ
    change _ = conj ((chainPhase (ρ.cochain₃ α) w : ℂ) * u (ρ.comap W.inEnd) y) *
      v (ρ.comap W.outEnd) y'
    rw [hρ']
  have hbd' : singularChainBoundary W.reverse.carrier 3 (-w) =
      singularChainPush 2 W.reverse.outEnd y - singularChainPush 2 W.reverse.inEnd y' := by
    change singularChainBoundary W.carrier 3 (-w) =
      singularChainPush 2 W.inEnd y - singularChainPush 2 W.outEnd y'
    rw [map_neg, hbd, neg_sub]
  have hΨ' : ∀ τ : PathTransport S.carrier G, (Ψ v) τ y =
      bundleIntegral (Set.range W.inEnd) {ρ : PathTransport W.carrier G | ρ.comap W.inEnd = τ}
        fun ρ => (chainPhase (ρ.cochain₃ α) (-w) : ℂ) * v (ρ.comap W.outEnd) y' :=
    fun τ => hΨ v τ (-w) y' y (Manifold.IsFundamentalCycle.neg hw) hy' hy hbd'
  have hR : ∀ τ : PathTransport S.carrier G, conj (u τ y) * (Ψ v) τ y =
      bundleIntegral (Set.range W.inEnd) {ρ | ρ.comap W.inEnd = τ} F := by
    intro τ
    rw [hΨ' τ, mul_comm, ← bundleIntegral_mul_const]
    refine bundleIntegral_congr_of_mem _ _ fun ρ hρ => ?_
    have hρ' : ρ.comap W.inEnd = τ := hρ
    change (chainPhase (ρ.cochain₃ α) (-w) : ℂ) * v (ρ.comap W.outEnd) y' * conj (u τ y) =
      conj ((chainPhase (ρ.cochain₃ α) w : ℂ) * u (ρ.comap W.inEnd) y) *
        v (ρ.comap W.outEnd) y'
    rw [hρ', chainPhase_neg_right, Circle.coe_inv_eq_conj, map_mul]
    ring
  simp only [hL, hR]
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (2 + 1)) W.carrier
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 2) S.carrier
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 2) S'.carrier
  have hX := ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ (2 + 1)) W.carrier
  rw [← bundleIntegral_univ_eq_bundleIntegral_bundleIntegral hX W.outEnd
      (fun a b hab => (Prod.ext_iff.1 (W.injective_outCollar hab)).2) F hF,
    ← bundleIntegral_univ_eq_bundleIntegral_bundleIntegral hX W.inEnd
      (fun a b hab => (Prod.ext_iff.1 (W.injective_inCollar hab)).2) F hF]

end FiniteGauge
