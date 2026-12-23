/-
Every bordism has exactly one amplitude.
-/
import Canon.Lemmas.FiniteGauge.AmplitudeThree
import Canon.Lemmas.Bordism.GluingBundleIntegral
import Canon.Lemmas.FiniteGauge.Amplitude
import Canon.Lemmas.FiniteGauge.AmplitudeCycles
import Canon.Lemmas.FiniteGauge.AmplitudeGauge
import Canon.Lemmas.FiniteGauge.BundleIntegralGauge
import Canon.Lemmas.FiniteGauge.BundleIntegralLinear
import Canon.Lemmas.Manifold.FundamentalCycleMaps
import Canon.Lemmas.Manifold.HalfLine

/-!
# Existence and uniqueness of the amplitude of a bordism

For a finite group `G` and a `3`-cocycle `α`, every oriented bordism `W` between closed
oriented surfaces has exactly one amplitude in the gauge theory with group `G` twisted by `α`:
the path integral over the flat bundles on `W` with a given restriction to the outgoing end is
a state of the outgoing end, it is linear in the incoming state, and it does not depend on the
fundamental cycles used to write it.

## Main definitions and results

* `FiniteGauge.bundleIntegral_amplitude_gauge`, `FiniteGauge.bundleIntegral_amplitude_add_push`:
  the gauge law and the boundary law of the path integral in the data of the outgoing end.
* `FiniteGauge.exists_isAmplitude`, `FiniteGauge.IsAmplitude₃.unique`: existence and uniqueness.
* `FiniteGauge.amplitude α hα W`: the amplitude of `W`.
-/

open AlgebraicTopology BordismB

noncomputable section

namespace FiniteGauge

variable {G : Type*} [Group G] {α : G → G → G → Circle} {hα : groupCohomology.IsMulCocycle₃B α}
  {S S' : ClosedOrientedManifold 2}

/-- **The gauge law of the path integral.**  As a function of the path transport `τ'` of the
outgoing end, the path integral of a bordism is multiplied, under a gauge transformation `h` of
the outgoing end, by the value of the prism cochain of `h` on the cycle of the outgoing end. -/
theorem bundleIntegral_amplitude_gauge (W : BordismB S S') (f : StateSpace₃ α hα S)
    (τ' : PathTransport S'.carrier G) (h : S'.carrier → G) {w : singularChain W.carrier 3}
    {y : singularChain S.carrier 2} {y' : singularChain S'.carrier 2}
    (hy : Manifold.IsFundamentalCycle S.orientation y)
    (hy' : Manifold.IsFundamentalCycle S'.orientation y')
    (hb : singularChainBoundary W.carrier 3 w =
      singularChainPush 2 W.outEnd y' - singularChainPush 2 W.inEnd y) :
    bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = τ'.gauge h} (fun ρ =>
        (chainPhase (ρ.cochain₃ α) w : ℂ) * f (ρ.comap W.inEnd) y) =
      (chainPhase (τ'.prism₃ α h) y' : ℂ) *
        bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = τ'} (fun ρ =>
          (chainPhase (ρ.cochain₃ α) w : ℂ) * f (ρ.comap W.inEnd) y) := by
  have hinj : Function.Injective W.outEnd := fun a b hab =>
    (Prod.ext_iff.1 (W.injective_outCollar hab)).2
  let k : W.carrier → G := Function.extend W.outEnd h 1
  have hk : ∀ x, k (W.outEnd x) = h x := fun x => hinj.extend_apply h 1 x
  rw [bundleIntegral_comap_eq_gauge W.outEnd τ' h k hk _
    (fun ρ m _ hm => amplitude_integrand_gauge hα W f w y y' hy hy' hb ρ m hm),
    mul_comm, ← bundleIntegral_mul_const]
  refine bundleIntegral_congr_of_mem _ _ fun ρ hρ => ?_
  have hρ' : ρ.comap W.outEnd = τ' := hρ
  have hko : k ∘ W.outEnd = h := funext hk
  rw [amplitude_integrand_gauge_out hα W f w y y' hy hb ρ k, hρ', hko, mul_comm]

/-- **The boundary law of the path integral.**  Adding to the fundamental cycle of a bordism a
chain `a` of the outgoing end multiplies the path integral, for the path transport `τ'` of the
outgoing end, by the value of the cochain of `τ'` on `a`. -/
theorem bundleIntegral_amplitude_add_push (W : BordismB S S') (f : StateSpace₃ α hα S)
    (τ' : PathTransport S'.carrier G) (w : singularChain W.carrier 3)
    (y : singularChain S.carrier 2) (a : singularChain S'.carrier 3) :
    bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = τ'} (fun ρ =>
        (chainPhase (ρ.cochain₃ α) (w + singularChainPush 3 W.outEnd a) : ℂ) *
          f (ρ.comap W.inEnd) y) =
      (chainPhase (τ'.cochain₃ α) a : ℂ) *
        bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = τ'} (fun ρ =>
          (chainPhase (ρ.cochain₃ α) w : ℂ) * f (ρ.comap W.inEnd) y) := by
  rw [mul_comm, ← bundleIntegral_mul_const]
  refine bundleIntegral_congr_of_mem _ _ fun ρ hρ => ?_
  have hρ' : ρ.comap W.outEnd = τ' := hρ
  have e : (ρ.cochain₃ α) ∘ singularSimplexMap 3 W.outEnd = (ρ.comap W.outEnd).cochain₃ α := rfl
  rw [chainPhase_add_right, chainPhase_singularChainPush, e, hρ', Circle.coe_mul]
  ring

/-- **Every bordism has an amplitude.** -/
theorem exists_isAmplitude [Finite G] (W : BordismB S S') :
    ∃ Φ : StateSpace₃ α hα S →ₗ[ℂ] StateSpace₃ α hα S', IsAmplitude₃ α hα W Φ := by
  classical
  obtain ⟨y₀, hy₀⟩ := S.exists_isFundamentalCycle
  -- a fundamental cycle of the bordism for each fundamental cycle of the outgoing end
  have hex : ∀ y' : singularChain S'.carrier 2, Manifold.IsFundamentalCycle S'.orientation y' →
      ∃ w : singularChain W.carrier 3, Manifold.IsFundamentalCycle W.orientation w ∧
        singularChainBoundary W.carrier 3 w =
          singularChainPush 2 W.outEnd y' - singularChainPush 2 W.inEnd y₀ :=
    fun y' hy' => W.exists_isFundamentalCycle_boundary_eq hy₀ hy'
  -- the path integral, and the function of the outgoing data which it defines
  let J : StateSpace₃ α hα S → PathTransport S'.carrier G → singularChain W.carrier 3 → ℂ :=
    fun f τ' w => bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = τ'} fun ρ =>
      (chainPhase (ρ.cochain₃ α) w : ℂ) * f (ρ.comap W.inEnd) y₀
  let Φ₀ : StateSpace₃ α hα S → PathTransport S'.carrier G → singularChain S'.carrier 2 → ℂ :=
    fun f τ' y' => if hy' : Manifold.IsFundamentalCycle S'.orientation y' then
      J f τ' (hex y' hy').choose else 0
  have hΦ₀ : ∀ (f : StateSpace₃ α hα S) (τ' : PathTransport S'.carrier G)
      (y' : singularChain S'.carrier 2) (w : singularChain W.carrier 3),
      Manifold.IsFundamentalCycle S'.orientation y' →
      Manifold.IsFundamentalCycle W.orientation w →
      singularChainBoundary W.carrier 3 w =
        singularChainPush 2 W.outEnd y' - singularChainPush 2 W.inEnd y₀ →
      Φ₀ f τ' y' = J f τ' w := by
    intro f τ' y' w hy' hw hb
    change dite _ _ _ = _
    rw [dif_pos hy']
    exact bundleIntegral_amplitude_congr W f τ' (hex y' hy').choose_spec.1 hw hy₀ hy₀
      (hex y' hy').choose_spec.2 hb
  have hΦ₀' : ∀ (f : StateSpace₃ α hα S) (τ' : PathTransport S'.carrier G)
      (y' : singularChain S'.carrier 2), ¬ Manifold.IsFundamentalCycle S'.orientation y' →
      Φ₀ f τ' y' = 0 := fun f τ' y' hy' => dif_neg hy'
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by
    have h := Manifold.halfLineCoord_mk 0
    rwa [max_self] at h
  have hmem : ∀ f : StateSpace₃ α hα S, Φ₀ f ∈ stateSubmodule₃ α S' := by
    intro f
    refine ⟨hΦ₀' f, fun τ' h y' hy' => ?_, fun τ' y' a hy' => ?_⟩
    · obtain ⟨w, hw, hb⟩ := hex y' hy'
      rw [hΦ₀ f _ y' w hy' hw hb, hΦ₀ f _ y' w hy' hw hb]
      exact bundleIntegral_amplitude_gauge W f τ' h hy₀ hy' hb
    · obtain ⟨w, hw, hb⟩ := hex y' hy'
      have hy'' : Manifold.IsFundamentalCycle S'.orientation
          (y' + singularChainBoundary S'.carrier 3 a) := hy'.add_boundary a rfl
      have hw' : Manifold.IsFundamentalCycle W.orientation
          (w + singularChainPush 3 W.outEnd a) :=
        hw.add_of_mem_boundary (singularChainPush_mem_singularChainsIn_of_forall 3 W.outEnd
          (fun x => W.boundary_eq ▸ Or.inr ⟨(Manifold.halfLineMk 0, x), h0, rfl⟩) a)
      have hb' : singularChainBoundary W.carrier 3 (w + singularChainPush 3 W.outEnd a) =
          singularChainPush 2 W.outEnd (y' + singularChainBoundary S'.carrier 3 a) -
            singularChainPush 2 W.inEnd y₀ := by
        have e := singularChainBoundary_singularChainPush 3 W.outEnd a
        rw [map_add, hb, e, map_add]
        change _ + singularChainPush 2 W.outEnd (singularChainBoundary S'.carrier 3 a) = _
        abel
      rw [hΦ₀ f τ' _ _ hy'' hw' hb', hΦ₀ f τ' y' w hy' hw hb]
      exact bundleIntegral_amplitude_add_push W f τ' w y₀ a
  refine ⟨
    { toFun := fun f => ⟨Φ₀ f, hmem f⟩
      map_add' := fun f g => ?_
      map_smul' := fun c f => ?_ }, fun f τ' w y y' hw hy hy' hb => ?_⟩
  · refine Subtype.ext (funext fun τ' => funext fun y' => ?_)
    change Φ₀ (f + g) τ' y' = Φ₀ f τ' y' + Φ₀ g τ' y'
    by_cases hy' : Manifold.IsFundamentalCycle S'.orientation y'
    · obtain ⟨w, hw, hb⟩ := hex y' hy'
      have := W.finite_quotient_gaugeSetoid_outEnd (G := G) τ'
      rw [hΦ₀ _ τ' y' w hy' hw hb, hΦ₀ f τ' y' w hy' hw hb, hΦ₀ g τ' y' w hy' hw hb,
        ← bundleIntegral_add]
      refine bundleIntegral_congr_of_mem _ _ fun ρ _ => ?_
      change _ * (f (ρ.comap W.inEnd) y₀ + g (ρ.comap W.inEnd) y₀) = _
      ring
    · rw [hΦ₀' _ τ' y' hy', hΦ₀' f τ' y' hy', hΦ₀' g τ' y' hy', add_zero]
  · refine Subtype.ext (funext fun τ' => funext fun y' => ?_)
    change Φ₀ (c • f) τ' y' = c * Φ₀ f τ' y'
    by_cases hy' : Manifold.IsFundamentalCycle S'.orientation y'
    · obtain ⟨w, hw, hb⟩ := hex y' hy'
      rw [hΦ₀ _ τ' y' w hy' hw hb, hΦ₀ f τ' y' w hy' hw hb, mul_comm,
        ← bundleIntegral_mul_const]
      refine bundleIntegral_congr_of_mem _ _ fun ρ _ => ?_
      change _ * (c * f (ρ.comap W.inEnd) y₀) = _
      ring
    · rw [hΦ₀' _ τ' y' hy', hΦ₀' f τ' y' hy', mul_zero]
  · obtain ⟨w₀, hw₀, hb₀⟩ := hex y' hy'
    change Φ₀ f τ' y' = _
    rw [hΦ₀ f τ' y' w₀ hy' hw₀ hb₀]
    exact bundleIntegral_amplitude_congr W f τ' hw₀ hw hy₀ hy hb₀ hb

/-- **The amplitude of a bordism is unique.** -/
theorem IsAmplitude₃.unique {W : BordismB S S'}
    {Φ Φ' : StateSpace₃ α hα S →ₗ[ℂ] StateSpace₃ α hα S'} (h : IsAmplitude₃ α hα W Φ)
    (h' : IsAmplitude₃ α hα W Φ') : Φ = Φ' := by
  refine LinearMap.ext fun f => Subtype.ext (funext fun τ' => funext fun y' => ?_)
  by_cases hy' : Manifold.IsFundamentalCycle S'.orientation y'
  · obtain ⟨y, hy⟩ := S.exists_isFundamentalCycle
    obtain ⟨w, hw, hb⟩ := W.exists_isFundamentalCycle_boundary_eq hy hy'
    exact (h f τ' w y y' hw hy hy' hb).trans (h' f τ' w y y' hw hy hy' hb).symm
  · exact ((Φ f).2.1 τ' y' hy').trans ((Φ' f).2.1 τ' y' hy').symm

/-- The amplitude of an oriented bordism between closed oriented surfaces, in the gauge theory
with finite gauge group `G` twisted by the `3`-cocycle `α`: the linear map between the state
spaces of the two ends given by the path integral over the flat bundles on the bordism. -/
def amplitude (α : G → G → G → Circle) (hα : groupCohomology.IsMulCocycle₃B α) [Finite G]
    (W : BordismB S S') : StateSpace₃ α hα S →ₗ[ℂ] StateSpace₃ α hα S' :=
  (exists_isAmplitude W).choose

/-- The amplitude of a bordism is an amplitude of it. -/
theorem isAmplitude_amplitude [Finite G] (W : BordismB S S') :
    IsAmplitude₃ α hα W (amplitude α hα W) :=
  (exists_isAmplitude W).choose_spec

/-- An amplitude of a bordism is its amplitude. -/
theorem IsAmplitude₃.eq_amplitude [Finite G] {W : BordismB S S'}
    {Φ : StateSpace₃ α hα S →ₗ[ℂ] StateSpace₃ α hα S'} (h : IsAmplitude₃ α hα W Φ) :
    Φ = amplitude α hα W :=
  h.unique (isAmplitude_amplitude W)

end FiniteGauge
