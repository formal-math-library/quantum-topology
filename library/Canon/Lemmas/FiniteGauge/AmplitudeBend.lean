/-
The amplitude of a bordism with its outgoing end bent to the incoming side.
-/
import Canon.Bordism.Bend
import Canon.Lemmas.FiniteGauge.AmplitudeThree
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.FiniteGauge.AmplitudeGauge
import Canon.Lemmas.FiniteGauge.BundleIntegralLinear
import Canon.Lemmas.FiniteGauge.RestrictionIntegral
import Canon.Lemmas.FiniteGauge.StateSpaceConj
import Canon.Lemmas.FiniteGauge.StateSpaceTensor
import Canon.Lemmas.Manifold.ModelTopology

/-!
# The amplitude of a bent bordism

A bordism `W` from `S` to `S'` is, with the same underlying oriented manifold, a bordism from
the disjoint union of `S'` with the opposite orientation and `S` to the empty surface.  No gauge
is fixed on the empty outgoing end of the bent bordism, so its amplitude integrates over all
flat bundles on `W`; integrating first over the bundles with a given restriction to the end
`S'` gives the amplitude of `W`, and the integral over the restrictions that remains is the
hermitian form of the state space of `S'`.

## Main results

* `FiniteGauge.IsAmplitude₃.bendOut_apply`: the amplitude of the bent bordism at the product of
  the conjugate of a state `u` of `S'` and a state `v` of `S` is the hermitian form of `u` and
  the image of `v` under the amplitude of `W`.
-/

open AlgebraicTopology BordismB
open scoped ComplexConjugate Manifold

noncomputable section

namespace FiniteGauge

variable {G : Type*} [Group G] {α : G → G → G → Circle} {hα : groupCohomology.IsMulCocycle₃B α}
  {S S' : ClosedOrientedManifold 2}

/-- **The amplitude of a bordism with its outgoing end bent to the incoming side gives the
matrix coefficients of the amplitude of the bordism**: let `Φ` be an amplitude of the bordism
`W` from `S` to `S'` and `Ψ` an amplitude of `W` read as a bordism from the disjoint union of
`S'` with the opposite orientation and `S` to the empty surface.  If `u'` is the conjugate of
the state `u` of `S'`, that is `u' τ y = conj (u τ (-y))`, and `F` is a product of `u'` and a
state `v` of `S`, then the value of `Ψ F` is the hermitian form of `u` and `Φ v`. -/
theorem IsAmplitude₃.bendOut_apply [Finite G] {W : BordismB S S'}
    {Φ : StateSpace₃ α hα S →ₗ[ℂ] StateSpace₃ α hα S'}
    {Ψ : StateSpace₃ α hα (S'.reverse.sum S) →ₗ[ℂ]
      StateSpace₃ α hα (ClosedOrientedManifold.empty 2)}
    (hΦ : IsAmplitude₃ α hα W Φ) (hΨ : IsAmplitude₃ α hα W.bendOut Ψ)
    {B' : StateSpace₃ α hα S' → StateSpace₃ α hα S' → ℂ} (hB' : StateSpace₃.IsInner B')
    (u : StateSpace₃ α hα S') (v : StateSpace₃ α hα S) {u' : StateSpace₃ α hα S'.reverse}
    (hu : ∀ (τ : PathTransport S'.carrier G) (y : singularChain S'.carrier 2),
      u' τ y = conj (u τ (-y)))
    {F : StateSpace₃ α hα (S'.reverse.sum S)}
    (hF : ∀ (τ : PathTransport (S'.reverse.sum S).carrier G)
      (y₁ : singularChain S'.reverse.carrier 2) (y₂ : singularChain S.carrier 2),
      F τ (singularChainPush 2
          (ContinuousMap.sumInl : C(S'.reverse.carrier, (S'.reverse.sum S).carrier)) y₁ +
        singularChainPush 2
          (ContinuousMap.sumInr : C(S.carrier, (S'.reverse.sum S).carrier)) y₂) =
        u' (τ.comap (ContinuousMap.sumInl : C(S'.reverse.carrier, (S'.reverse.sum S).carrier)))
            y₁ *
          v (τ.comap (ContinuousMap.sumInr : C(S.carrier, (S'.reverse.sum S).carrier))) y₂)
    (τ : PathTransport (ClosedOrientedManifold.empty 2).carrier G) :
    Ψ F τ 0 = B' u (Φ v) := by
  obtain ⟨y, hy⟩ := S.exists_isFundamentalCycle
  obtain ⟨y', hy'⟩ := S'.exists_isFundamentalCycle
  obtain ⟨w, hw, hbd⟩ := W.exists_isFundamentalCycle_boundary_eq hy hy'
  rw [hB' y' hy' u (Φ v)]
  -- the cycles of the bent bordism
  have hyr : Manifold.IsFundamentalCycle S'.reverse.orientation (-y') :=
    (isFundamentalCycle_iff_reverse_neg S' y').1 hy'
  have hY : Manifold.IsFundamentalCycle (S'.reverse.sum S).orientation
      (singularChainPush 2
          (ContinuousMap.sumInl : C(S'.reverse.carrier, (S'.reverse.sum S).carrier)) (-y') +
        singularChainPush 2
          (ContinuousMap.sumInr : C(S.carrier, (S'.reverse.sum S).carrier)) y) :=
    Manifold.isFundamentalCycle_sum_iff.2 ⟨hyr, hy⟩
  have h0 : Manifold.IsFundamentalCycle (ClosedOrientedManifold.empty 2).orientation
      (0 : singularChain (ClosedOrientedManifold.empty 2).carrier 2) :=
    ⟨finrank_euclideanSpace_fin, by rw [map_zero]; exact Submodule.zero_mem _,
      fun x => isEmptyElim x⟩
  have e₁ : singularChainPush 2 W.bendOut.inEnd (singularChainPush 2
      (ContinuousMap.sumInl : C(S'.reverse.carrier, (S'.reverse.sum S).carrier)) (-y')) =
      singularChainPush 2 W.outEnd (-y') :=
    (singularChainPush_comp 2 W.bendOut.inEnd ContinuousMap.sumInl (-y')).symm
  have e₂ : singularChainPush 2 W.bendOut.inEnd (singularChainPush 2
      (ContinuousMap.sumInr : C(S.carrier, (S'.reverse.sum S).carrier)) y) =
      singularChainPush 2 W.inEnd y :=
    (singularChainPush_comp 2 W.bendOut.inEnd ContinuousMap.sumInr y).symm
  have e₃ : singularChainPush 2 W.bendOut.inEnd
      (singularChainPush 2
          (ContinuousMap.sumInl : C(S'.reverse.carrier, (S'.reverse.sum S).carrier)) (-y') +
        singularChainPush 2
          (ContinuousMap.sumInr : C(S.carrier, (S'.reverse.sum S).carrier)) y) =
      singularChainPush 2 W.outEnd (-y') + singularChainPush 2 W.inEnd y :=
    ((singularChainPush 2 W.bendOut.inEnd).map_add _ _).trans (congrArg₂ (· + ·) e₁ e₂)
  have e₄ : singularChainPush 2 W.bendOut.outEnd
      (0 : singularChain (ClosedOrientedManifold.empty 2).carrier 2) = 0 := map_zero _
  have e₅ : singularChainPush 2 W.outEnd y' - singularChainPush 2 W.inEnd y =
      0 - (singularChainPush 2 W.outEnd (-y') + singularChainPush 2 W.inEnd y) := by
    rw [map_neg]
    abel
  have hbd' : singularChainBoundary W.bendOut.carrier 3 w =
      singularChainPush 2 W.bendOut.outEnd 0 - singularChainPush 2 W.bendOut.inEnd
        (singularChainPush 2
          (ContinuousMap.sumInl : C(S'.reverse.carrier, (S'.reverse.sum S).carrier)) (-y') +
        singularChainPush 2
          (ContinuousMap.sumInr : C(S.carrier, (S'.reverse.sum S).carrier)) y) :=
    hbd.trans (e₅.trans (congrArg₂ (· - ·) e₄.symm e₃.symm))
  have key := hΨ F τ w _ 0 hw hY h0 hbd'
  rw [key]
  -- the integrand on the bordism
  let F' : PathTransport W.carrier G → ℂ := fun ρ =>
    (chainPhase (ρ.cochain₃ α) w : ℂ) * v (ρ.comap W.inEnd) y * conj (u (ρ.comap W.outEnd) y')
  have hF' : ∀ (ρ : PathTransport W.carrier G) (k : W.carrier → G), F' (ρ.gauge k) = F' ρ := by
    intro ρ k
    have g := amplitude_integrand_gauge_out hα W v w y y' hy hbd ρ k
    have e1 : (ρ.gauge k).comap W.outEnd = (ρ.comap W.outEnd).gauge (k ∘ W.outEnd) :=
      PathTransport.ext' fun γ => rfl
    change (chainPhase ((ρ.gauge k).cochain₃ α) w : ℂ) * v ((ρ.gauge k).comap W.inEnd) y *
      conj (u ((ρ.gauge k).comap W.outEnd) y') = _
    rw [g, e1, u.2.2.1 _ _ y' hy', map_mul, ← Circle.coe_inv_eq_conj]
    change _ = (chainPhase (ρ.cochain₃ α) w : ℂ) * v (ρ.comap W.inEnd) y *
      conj (u (ρ.comap W.outEnd) y')
    have hne : ((chainPhase ((ρ.comap W.outEnd).prism₃ α (k ∘ W.outEnd)) y' : Circle) : ℂ) ≠
        0 := Circle.coe_ne_zero _
    rw [Circle.coe_inv]
    field_simp
  have hr : Set.range W.bendOut.outEnd = ∅ := Set.range_eq_empty _
  have hC : ({ρ | ρ.comap W.bendOut.outEnd = τ} : Set (PathTransport W.bendOut.carrier G)) =
      Set.univ := Set.eq_univ_of_forall fun ρ => PathTransport.eq_of_isEmpty _ _
  have hI : (fun ρ : PathTransport W.bendOut.carrier G =>
      (chainPhase (ρ.cochain₃ α) w : ℂ) * F (ρ.comap W.bendOut.inEnd)
        (singularChainPush 2
          (ContinuousMap.sumInl : C(S'.reverse.carrier, (S'.reverse.sum S).carrier)) (-y') +
        singularChainPush 2
          (ContinuousMap.sumInr : C(S.carrier, (S'.reverse.sum S).carrier)) y)) = F' := by
    funext ρ
    have a₁ := hF (ρ.comap W.bendOut.inEnd) (-y') y
    have a₂ : u' ((ρ.comap W.bendOut.inEnd).comap
        (ContinuousMap.sumInl : C(S'.reverse.carrier, (S'.reverse.sum S).carrier))) (-y') =
        conj (u (ρ.comap W.outEnd) y') := by
      have a := hu ((ρ.comap W.bendOut.inEnd).comap
        (ContinuousMap.sumInl : C(S'.reverse.carrier, (S'.reverse.sum S).carrier))) (-y')
      rw [neg_neg] at a
      exact a
    have a₃ : (chainPhase (ρ.cochain₃ α) w : ℂ) * (conj (u (ρ.comap W.outEnd) y') *
        v (ρ.comap W.inEnd) y) = (chainPhase (ρ.cochain₃ α) w : ℂ) * v (ρ.comap W.inEnd) y *
          conj (u (ρ.comap W.outEnd) y') := by
      ring
    exact (congrArg (fun z => (chainPhase (ρ.cochain₃ α) w : ℂ) * z)
      (a₁.trans (congrArg (fun z => z * v (ρ.comap W.inEnd) y) a₂))).trans a₃
  rw [hr, hC, hI]
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (2 + 1)) W.carrier
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 2) S'.carrier
  have hX := ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ (2 + 1)) W.carrier
  refine (bundleIntegral_univ_eq_bundleIntegral_bundleIntegral hX W.outEnd
    (fun a b hab => (Prod.ext_iff.1 (W.injective_outCollar hab)).2) F' hF').trans ?_
  congr 1
  funext τ'
  rw [hΦ v τ' w y y' hw hy hy' hbd, mul_comm, ← bundleIntegral_mul_const]
  refine bundleIntegral_congr_of_mem _ _ fun ρ hρ => ?_
  have hρ' : ρ.comap W.outEnd = τ' := hρ
  change (chainPhase (ρ.cochain₃ α) w : ℂ) * v (ρ.comap W.inEnd) y *
    conj (u (ρ.comap W.outEnd) y') = _
  rw [hρ']

end FiniteGauge
