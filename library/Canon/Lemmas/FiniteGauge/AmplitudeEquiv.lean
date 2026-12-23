/-
The amplitude of a bordism depends only on its class; the amplitude of a cylinder.
-/
import Canon.Lemmas.Bordism.Equiv
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.FiniteGauge.AmplitudeExists
import Canon.Lemmas.FiniteGauge.BundleIntegralHomeomorph
import Canon.Lemmas.FiniteGauge.CylinderAmplitude
import Canon.Lemmas.Manifold.HalfLine

/-!
# Equivalent bordisms have the same amplitude; the cylinder

An orientation-preserving diffeomorphism of bordisms which respects the collars carries the
flat bundles, their automorphisms, the fundamental cycles and the two ends of one bordism to
those of the other, so the two bordisms have the same amplitude.  The amplitude of the cylinder
over a surface is the identity of its state space.
-/

open AlgebraicTopology BordismB

noncomputable section

namespace FiniteGauge

variable {G : Type*} [Group G] {α : G → G → G → Circle} {hα : groupCohomology.IsMulCocycle₃B α}
  {S S' : ClosedOrientedManifold 2}

/-- **Equivalent bordisms have the same amplitudes.** -/
theorem IsAmplitude₃.of_equiv {W W' : BordismB S S'} (hW : W.Equiv W')
    {Φ : StateSpace₃ α hα S →ₗ[ℂ] StateSpace₃ α hα S'} (h : IsAmplitude₃ α hα W Φ) :
    IsAmplitude₃ α hα W' Φ := by
  obtain ⟨φ, hφ, ⟨ε, hε, hin⟩, ⟨ε', hε', hout⟩⟩ := hW.symm
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by
    have h := Manifold.halfLineCoord_mk 0
    rwa [max_self] at h
  have hin0 : ∀ x : S.carrier, φ (W'.inEnd x) = W.inEnd x := fun x =>
    hin (Manifold.halfLineMk 0, x) (h0.trans_lt hε)
  have hout0 : ∀ x : S'.carrier, φ (W'.outEnd x) = W.outEnd x := fun x =>
    hout (Manifold.halfLineMk 0, x) (h0.trans_lt hε')
  intro f τ' w' y y' hw' hy hy' hbd'
  -- the fundamental cycle of `W` which corresponds to `w'`
  obtain ⟨hw, hbd⟩ := isFundamentalCycle_push_of_equiv φ hφ hin0 hout0 hw' hbd'
  rw [h f τ' _ y y' hw hy hy' hbd]
  -- the change of variables along the homeomorphism
  let e : W.carrier ≃ₜ W'.carrier := φ.symm.toHomeomorph
  have key := bundleIntegral_comap_homeomorph e (Set.range W'.outEnd)
    {ρ' : PathTransport W'.carrier G | ρ'.comap W'.outEnd = τ'}
    (fun ρ' => (chainPhase (ρ'.cochain₃ α) w' : ℂ) * f (ρ'.comap W'.inEnd) y)
    (fun ρ' k _ _ hk => amplitude_integrand_gauge hα W' f w' y y' hy hy' hbd' ρ' k hk)
  rw [← key]
  have hes : (e.symm : C(W'.carrier, W.carrier)) = ⟨φ, φ.continuous⟩ := rfl
  have hout' : (⟨φ, φ.continuous⟩ : C(W'.carrier, W.carrier)).comp W'.outEnd = W.outEnd :=
    ContinuousMap.ext hout0
  have hin' : (⟨φ, φ.continuous⟩ : C(W'.carrier, W.carrier)).comp W'.inEnd = W.inEnd :=
    ContinuousMap.ext hin0
  have hB : e ⁻¹' Set.range W'.outEnd = Set.range W.outEnd := by
    ext x
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨s, ?_⟩
      rw [← hout0 s, hs]
      exact φ.apply_symm_apply x
    · rintro ⟨s, rfl⟩
      refine ⟨s, ?_⟩
      rw [← hout0 s]
      exact (φ.symm_apply_apply _).symm
  have hcomap_out : ∀ ρ : PathTransport W.carrier G,
      (ρ.comap (e.symm : C(W'.carrier, W.carrier))).comap W'.outEnd = ρ.comap W.outEnd := by
    intro ρ
    rw [hes, PathTransport.comap_comap, hout']
  have hcomap_in : ∀ ρ : PathTransport W.carrier G,
      (ρ.comap (e.symm : C(W'.carrier, W.carrier))).comap W'.inEnd = ρ.comap W.inEnd := by
    intro ρ
    rw [hes, PathTransport.comap_comap, hin']
  have hC : {ρ : PathTransport W.carrier G | ρ.comap (e.symm : C(W'.carrier, W.carrier)) ∈
      {ρ' : PathTransport W'.carrier G | ρ'.comap W'.outEnd = τ'}} =
      {ρ | ρ.comap W.outEnd = τ'} := by
    ext ρ
    change (ρ.comap (e.symm : C(W'.carrier, W.carrier))).comap W'.outEnd = τ' ↔ _
    rw [hcomap_out]
    rfl
  rw [hB, hC]
  congr 1
  funext ρ
  rw [hcomap_in, chainPhase_singularChainPush]
  rfl

/-- **The identity is an amplitude of the cylinder.** -/
theorem isAmplitude_cylinder (S : ClosedOrientedManifold 2) :
    IsAmplitude₃ α hα (cylinder S) (LinearMap.id : StateSpace₃ α hα S →ₗ[ℂ] StateSpace₃ α hα S) :=
  fun f τ' w y y' _ hy hy' hw => (bundleIntegral_cylinder hα S f τ' w y y' hy hy' hw).symm

variable [Finite G]

/-- Equivalent bordisms have the same amplitude. -/
theorem amplitude_eq_of_equiv {W W' : BordismB S S'} (h : W.Equiv W') :
    amplitude α hα W = amplitude α hα W' :=
  ((isAmplitude_amplitude W).of_equiv h).eq_amplitude

/-- The amplitude of the cylinder is the identity. -/
theorem amplitude_cylinder (S : ClosedOrientedManifold 2) :
    amplitude α hα (cylinder S) = LinearMap.id :=
  (isAmplitude_cylinder S).eq_amplitude.symm

end FiniteGauge
