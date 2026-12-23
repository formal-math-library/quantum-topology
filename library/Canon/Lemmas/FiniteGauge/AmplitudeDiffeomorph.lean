/-
The amplitudes of Dijkgraaf–Witten theory are natural under diffeomorphisms of bordisms.
-/
import Canon.Lemmas.FiniteGauge.AmplitudeExists
import Canon.Lemmas.FiniteGauge.BundleIntegralHomeomorph
import Canon.Lemmas.FiniteGauge.StateSpaceMap

/-!
# Naturality of the amplitudes under diffeomorphisms

An orientation-preserving diffeomorphism `ψ` from a bordism `W` to a bordism `W'` which
restricts to diffeomorphisms `f` and `f'` of the incoming and of the outgoing ends carries the
flat bundles, their automorphisms and the fundamental cycles of `W'` back to those of `W`.  So
it carries the amplitude of `W` to the amplitude of `W'`, the states being transported along
`f` and `f'`.  When the ends are the same and `f`, `f'` are the identities this is the
invariance of the amplitude under equivalences of bordisms.

## Main results

* `FiniteGauge.IsAmplitude₃.of_diffeomorph`: the transported amplitude is an amplitude.
* `FiniteGauge.IsAmplitude₃.map_apply_of_diffeomorph`: an amplitude of `W'` at a transported
  state is the transport of the amplitude of `W`.
-/

open AlgebraicTopology BordismB
open scoped Manifold ContDiff

noncomputable section

namespace FiniteGauge

variable {G : Type*} [Group G] {α : G → G → G → Circle} {hα : groupCohomology.IsMulCocycle₃B α}
  {S₁ S₁' S₂ S₂' : ClosedOrientedManifold 2}

/-- **The amplitudes are natural under orientation-preserving diffeomorphisms.**  Let `ψ` be a
diffeomorphism from the bordism `W` to the bordism `W'` which preserves the orientations and
restricts to the diffeomorphisms `f` of the incoming ends and `f'` of the outgoing ends.  If
`Φ` is an amplitude of `W`, then `Φ`, carried over by the transports of states along `f` and
`f'`, is an amplitude of `W'`. -/
theorem IsAmplitude₃.of_diffeomorph {W : BordismB S₁ S₁'} {W' : BordismB S₂ S₂'}
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier)
    (f : S₁.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₂.carrier) (f' : S₁'.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₂'.carrier)
    (hψ : W.orientation.Preserves W'.orientation ψ)
    (hf : S₁.orientation.Preserves S₂.orientation f)
    (hf' : S₁'.orientation.Preserves S₂'.orientation f')
    (hin : ∀ x, ψ (W.inEnd x) = W'.inEnd (f x)) (hout : ∀ x, ψ (W.outEnd x) = W'.outEnd (f' x))
    {Φ : StateSpace₃ α hα S₁ →ₗ[ℂ] StateSpace₃ α hα S₁'} (h : IsAmplitude₃ α hα W Φ) :
    IsAmplitude₃ α hα W' ((StateSpace₃.map α hα f' hf').toLinearMap ∘ₗ Φ ∘ₗ
      (StateSpace₃.map α hα f hf).symm.toLinearMap) := by
  intro g τ' w' y y' hw' hy hy' hbd'
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  have hψs : W'.orientation.Preserves W.orientation ψ.symm :=
    Manifold.Orientation.Preserves.of_inverse hψ ψ.apply_symm_apply
      (ψ.contMDiff.mdifferentiable h1) (ψ.symm.contMDiff.mdifferentiable h1)
  -- the maps as continuous maps
  let ψc : C(W'.carrier, W.carrier) := ⟨ψ.symm, ψ.symm.continuous⟩
  let fc : C(S₁.carrier, S₂.carrier) := ⟨f, f.continuous⟩
  let fs : C(S₂.carrier, S₁.carrier) := ⟨f.symm, f.symm.continuous⟩
  let fc' : C(S₁'.carrier, S₂'.carrier) := ⟨f', f'.continuous⟩
  let fs' : C(S₂'.carrier, S₁'.carrier) := ⟨f'.symm, f'.symm.continuous⟩
  have hin' : ψc.comp W'.inEnd = W.inEnd.comp fs := ContinuousMap.ext fun z => by
    change ψ.symm (W'.inEnd z) = W.inEnd (f.symm z)
    have e := hin (f.symm z)
    rw [Diffeomorph.apply_symm_apply] at e
    rw [← e]
    exact ψ.symm_apply_apply _
  have hout' : ψc.comp W'.outEnd = W.outEnd.comp fs' := ContinuousMap.ext fun z => by
    change ψ.symm (W'.outEnd z) = W.outEnd (f'.symm z)
    have e := hout (f'.symm z)
    rw [Diffeomorph.apply_symm_apply] at e
    rw [← e]
    exact ψ.symm_apply_apply _
  have hinf : ψc.comp (W'.inEnd.comp ⟨f, f.continuous⟩) = W.inEnd :=
    ContinuousMap.ext fun x => by
      change ψ.symm (W'.inEnd (f x)) = W.inEnd x
      rw [← hin x]
      exact ψ.symm_apply_apply _
  -- the state of the first surface and the cycles of the first bordism
  set φ : StateSpace₃ α hα S₁ := (StateSpace₃.map α hα f hf).symm g with hφ
  have hg : g = StateSpace₃.map α hα f hf φ := by rw [hφ, LinearEquiv.apply_symm_apply]
  have hy₁ : Manifold.IsFundamentalCycle S₁.orientation (singularChainPush 2 fs y) :=
    hy.push_diffeomorph f.symm (preserves_symm f hf)
  have hy₁' : Manifold.IsFundamentalCycle S₁'.orientation (singularChainPush 2 fs' y') :=
    hy'.push_diffeomorph f'.symm (preserves_symm f' hf')
  have hw : Manifold.IsFundamentalCycle W.orientation (singularChainPush 3 ψc w') :=
    hw'.push_diffeomorph ψ.symm hψs
  have hbd : singularChainBoundary W.carrier 3 (singularChainPush 3 ψc w') =
      singularChainPush 2 W.outEnd (singularChainPush 2 fs' y') -
        singularChainPush 2 W.inEnd (singularChainPush 2 fs y) := by
    have e := singularChainBoundary_singularChainPush 3 ψc w'
    rw [e]
    change singularChainPush 2 ψc (singularChainBoundary W'.carrier 3 w') = _
    rw [hbd', map_sub, ← singularChainPush_comp, ← singularChainPush_comp,
      ← singularChainPush_comp, ← singularChainPush_comp, hin', hout']
  change StateSpace₃.map α hα f' hf' (Φ φ) τ' y' = _
  rw [StateSpace₃.map_apply, h φ (τ'.comap fc') _ _ _ hw hy₁ hy₁' hbd]
  -- the change of variables along the homeomorphism
  let e : W.carrier ≃ₜ W'.carrier := ψ.toHomeomorph
  have key := bundleIntegral_comap_homeomorph e (Set.range W'.outEnd)
    {ρ' : PathTransport W'.carrier G | ρ'.comap W'.outEnd = τ'}
    (fun ρ' => (chainPhase (ρ'.cochain₃ α) w' : ℂ) * g (ρ'.comap W'.inEnd) y)
    (fun ρ' k _ _ hk => amplitude_integrand_gauge hα W' g w' y y' hy hy' hbd' ρ' k hk)
  rw [← key]
  have hes : (e.symm : C(W'.carrier, W.carrier)) = ψc := rfl
  have hB : e ⁻¹' Set.range W'.outEnd = Set.range W.outEnd := by
    ext x
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨f'.symm z, ?_⟩
      have := congrArg (fun c : C(S₂'.carrier, W.carrier) => c z) hout'
      change ψ.symm (W'.outEnd z) = W.outEnd (f'.symm z) at this
      rw [← this, hz]
      exact ψ.symm_apply_apply x
    · rintro ⟨z, rfl⟩
      exact ⟨f' z, (hout z).symm⟩
  have hC : {ρ : PathTransport W.carrier G | ρ.comap (e.symm : C(W'.carrier, W.carrier)) ∈
      {ρ' : PathTransport W'.carrier G | ρ'.comap W'.outEnd = τ'}} =
      {ρ | ρ.comap W.outEnd = τ'.comap fc'} := by
    ext ρ
    change (ρ.comap (e.symm : C(W'.carrier, W.carrier))).comap W'.outEnd = τ' ↔
      ρ.comap W.outEnd = τ'.comap fc'
    rw [hes, PathTransport.comap_comap, hout']
    constructor
    · intro hρ
      rw [← hρ, PathTransport.comap_comap]
      have e1 : (W.outEnd.comp fs').comp fc' = W.outEnd := ContinuousMap.ext fun x => by
        change W.outEnd (f'.symm (f' x)) = W.outEnd x
        rw [Diffeomorph.symm_apply_apply]
      rw [e1]
    · intro hρ
      rw [← PathTransport.comap_comap, hρ, PathTransport.comap_comap]
      have e2 : fc'.comp fs' = ContinuousMap.id S₂'.carrier := ContinuousMap.ext fun z =>
        f'.apply_symm_apply z
      rw [e2, PathTransport.comap_id]
  rw [hB, hC]
  refine congrArg _ (funext fun ρ => ?_)
  rw [hg, StateSpace₃.map_apply, hes, PathTransport.comap_comap, PathTransport.comap_comap,
    hinf, chainPhase_singularChainPush]
  rfl

/-- **Naturality of the amplitude**: for a diffeomorphism `ψ` of bordisms which preserves the
orientations and restricts to `f` and `f'` on the ends, an amplitude of `W'` at the transport
along `f` of a state `φ` is the transport along `f'` of the amplitude of `W` at `φ`. -/
theorem IsAmplitude₃.map_apply_of_diffeomorph {W : BordismB S₁ S₁'} {W' : BordismB S₂ S₂'}
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier)
    (f : S₁.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₂.carrier) (f' : S₁'.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₂'.carrier)
    (hψ : W.orientation.Preserves W'.orientation ψ)
    (hf : S₁.orientation.Preserves S₂.orientation f)
    (hf' : S₁'.orientation.Preserves S₂'.orientation f')
    (hin : ∀ x, ψ (W.inEnd x) = W'.inEnd (f x)) (hout : ∀ x, ψ (W.outEnd x) = W'.outEnd (f' x))
    {Φ : StateSpace₃ α hα S₁ →ₗ[ℂ] StateSpace₃ α hα S₁'}
    {Φ' : StateSpace₃ α hα S₂ →ₗ[ℂ] StateSpace₃ α hα S₂'} (h : IsAmplitude₃ α hα W Φ)
    (h' : IsAmplitude₃ α hα W' Φ') (φ : StateSpace₃ α hα S₁) :
    Φ' (StateSpace₃.map α hα f hf φ) = StateSpace₃.map α hα f' hf' (Φ φ) := by
  rw [h'.unique (h.of_diffeomorph ψ f f' hψ hf hf' hin hout)]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

end FiniteGauge
