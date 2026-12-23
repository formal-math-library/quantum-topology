/-
The amplitude of a gluing of two bordisms is the composite of their amplitudes.
-/
import Canon.Lemmas.Bordism.FundamentalCycleGluing
import Canon.Lemmas.Bordism.FundamentalCycleUnique
import Canon.Lemmas.Bordism.GluingBundleIntegral
import Canon.Lemmas.FiniteGauge.AmplitudeExists
import Canon.Lemmas.FiniteGauge.AmplitudeGauge
import Canon.Lemmas.FiniteGauge.StateSpaceSections

/-!
# The gluing law of the amplitudes

When a bordism `X` is a gluing of `W₁` and `W₂` along a surface, a flat bundle on `X` is a pair
of flat bundles on the two pieces with the same restriction to the seam, the sum of fundamental
cycles of the pieces is a fundamental cycle of `X`, and the action is the product of the
actions.  So the path integral over `X` is the iterated path integral, and the amplitude of `X`
is the composite of the amplitudes of `W₁` and `W₂`.

## Main results

* `FiniteGauge.IsAmplitude₃.comp`: the composite of an amplitude of `W₁` and an amplitude of `W₂`
  is an amplitude of every gluing of `W₁` and `W₂`.
* `FiniteGauge.amplitude_comp`: the same for the amplitudes.
-/

open AlgebraicTopology BordismB

noncomputable section

namespace FiniteGauge

variable {G : Type*} [Group G] {α : G → G → G → Circle} {hα : groupCohomology.IsMulCocycle₃B α}
  {S S' S'' : ClosedOrientedManifold 2}

/-- **The gluing law.**  The composite of an amplitude of `W₁` and an amplitude of `W₂` is an
amplitude of every gluing of `W₁` and `W₂`. -/
theorem IsAmplitude₃.comp [Finite G] {W₁ : BordismB S S'} {W₂ : BordismB S' S''}
    {X : BordismB S S''} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (hX : IsGluing W₁ W₂ X j₁ j₂) {Φ₁ : StateSpace₃ α hα S →ₗ[ℂ] StateSpace₃ α hα S'}
    {Φ₂ : StateSpace₃ α hα S' →ₗ[ℂ] StateSpace₃ α hα S''} (h₁ : IsAmplitude₃ α hα W₁ Φ₁)
    (h₂ : IsAmplitude₃ α hα W₂ Φ₂) : IsAmplitude₃ α hα X (Φ₂ ∘ₗ Φ₁) := by
  intro f τ w y y'' hw hy hy'' hbd
  obtain ⟨y', hy'⟩ := S'.exists_isFundamentalCycle
  obtain ⟨w₁, hw₁, hb₁⟩ := W₁.exists_isFundamentalCycle_boundary_eq hy hy'
  obtain ⟨w₂, hw₂, hb₂⟩ := W₂.exists_isFundamentalCycle_boundary_eq hy' hy''
  obtain ⟨hwX, hbX⟩ := hX.isFundamentalCycle hw₁ hw₂ hb₁ hb₂
  obtain ⟨b, hb⟩ := X.exists_boundary_eq_sub hwX hw (hbX.trans hbd.symm)
  -- the action of a bundle on the gluing is the product of the actions on the pieces
  have hphase : ∀ ρ : PathTransport X.carrier G, chainPhase (ρ.cochain₃ α) w =
      chainPhase ((ρ.comap hX.left).cochain₃ α) w₁ *
        chainPhase ((ρ.comap hX.right).cochain₃ α) w₂ := by
    intro ρ
    have e : w = singularChainPush 3 hX.left w₁ + singularChainPush 3 hX.right w₂ +
        singularChainBoundary X.carrier 4 b := by
      rw [hb]
      change w = singularChainPush 3 hX.left w₁ + singularChainPush 3 hX.right w₂ +
        (w - (singularChainPush 3 hX.left w₁ + singularChainPush 3 hX.right w₂))
      abel
    have e₁ : (ρ.cochain₃ α) ∘ singularSimplexMap 3 hX.left = (ρ.comap hX.left).cochain₃ α := rfl
    have e₂ : (ρ.cochain₃ α) ∘ singularSimplexMap 3 hX.right = (ρ.comap hX.right).cochain₃ α :=
      rfl
    rw [e, chainPhase_add_right, chainPhase_add_right, chainPhase_singularChainPush,
      chainPhase_singularChainPush, e₁, e₂, chainPhase_cochain₃_boundary hα, mul_one]
  have hin : ∀ ρ : PathTransport X.carrier G,
      ρ.comap X.inEnd = (ρ.comap hX.left).comap W₁.inEnd := by
    intro ρ
    rw [← PathTransport.comap_comp]
    congr 1
    exact ContinuousMap.ext fun x => (hX.inCollar_zero x).symm
  -- the integrand on the two pieces
  let F : PathTransport W₁.carrier G → PathTransport W₂.carrier G → ℂ := fun ρ₁ ρ₂ =>
    (chainPhase (ρ₂.cochain₃ α) w₂ : ℂ) *
      ((chainPhase (ρ₁.cochain₃ α) w₁ : ℂ) * f (ρ₁.comap W₁.inEnd) y)
  have hF : ∀ (ρ₁ : PathTransport W₁.carrier G) (ρ₂ : PathTransport W₂.carrier G)
      (k₁ : W₁.carrier → G) (k₂ : W₂.carrier → G),
      ρ₁.comap W₁.outEnd = ρ₂.comap W₂.inEnd → ρ₂.comap W₂.outEnd = τ →
      (∀ y, k₁ (W₁.outEnd y) = k₂ (W₂.inEnd y)) → (∀ z, k₂ (W₂.outEnd z) = 1) →
      F (ρ₁.gauge k₁) (ρ₂.gauge k₂) = F ρ₁ ρ₂ := by
    intro ρ₁ ρ₂ k₁ k₂ h₁₂ _ hk hk₂
    have g₁ := amplitude_integrand_gauge_out hα W₁ f w₁ y y' hy hb₁ ρ₁ k₁
    -- the action on the second piece
    have g₂ : (chainPhase ((ρ₂.gauge k₂).cochain₃ α) w₂ : ℂ) =
        (chainPhase (ρ₂.cochain₃ α) w₂ : ℂ) /
          (chainPhase ((ρ₂.comap W₂.inEnd).prism₃ α (k₂ ∘ W₂.inEnd)) y' : ℂ) := by
      have e2 : (ρ₂.prism₃ α k₂) ∘ singularSimplexMap 2 W₂.inEnd =
          (ρ₂.comap W₂.inEnd).prism₃ α (k₂ ∘ W₂.inEnd) := rfl
      have e3 : (ρ₂.prism₃ α k₂) ∘ singularSimplexMap 2 W₂.outEnd =
          (ρ₂.comap W₂.outEnd).prism₃ α (fun _ => 1) := by
        have e : (k₂ ∘ W₂.outEnd) = fun _ => 1 := funext hk₂
        change (ρ₂.comap W₂.outEnd).prism₃ α (k₂ ∘ W₂.outEnd) = _
        rw [e]
      rw [ρ₂.cochain₃_gauge hα k₂, chainPhase_add_left, chainPhase_singularCoboundary, hb₂,
        chainPhase_sub_right, chainPhase_singularChainPush, chainPhase_singularChainPush, e2,
        e3, chainPhase_prism₃_one hα _ y'' (Manifold.IsFundamentalCycle.boundary_eq_zero hy'')]
      simp only [one_div, Circle.coe_mul, Circle.coe_inv]
      rw [div_eq_mul_inv]
    have hk' : k₁ ∘ W₁.outEnd = k₂ ∘ W₂.inEnd := funext hk
    change (chainPhase ((ρ₂.gauge k₂).cochain₃ α) w₂ : ℂ) *
        ((chainPhase ((ρ₁.gauge k₁).cochain₃ α) w₁ : ℂ) *
          f ((ρ₁.gauge k₁).comap W₁.inEnd) y) = _
    rw [g₁, g₂, h₁₂, hk']
    have hne : ((chainPhase ((ρ₂.comap W₂.inEnd).prism₃ α (k₂ ∘ W₂.inEnd)) y' : Circle) : ℂ) ≠
        0 := Circle.coe_ne_zero _
    change _ = (chainPhase (ρ₂.cochain₃ α) w₂ : ℂ) *
      ((chainPhase (ρ₁.cochain₃ α) w₁ : ℂ) * f (ρ₁.comap W₁.inEnd) y)
    field_simp
  have key := hX.bundleIntegral_eq_bundleIntegral_bundleIntegral τ F hF
  -- the left side
  rw [LinearMap.comp_apply, h₂ (Φ₁ f) τ w₂ y' y'' hw₂ hy' hy'' hb₂]
  have hL : ∀ ρ₂ : PathTransport W₂.carrier G,
      (chainPhase (ρ₂.cochain₃ α) w₂ : ℂ) * (Φ₁ f) (ρ₂.comap W₂.inEnd) y' =
        bundleIntegral (Set.range W₁.outEnd) {ρ₁ | ρ₁.comap W₁.outEnd = ρ₂.comap W₂.inEnd}
          fun ρ₁ => F ρ₁ ρ₂ := by
    intro ρ₂
    rw [h₁ f (ρ₂.comap W₂.inEnd) w₁ y y' hw₁ hy hy' hb₁, mul_comm,
      ← bundleIntegral_mul_const]
    congr 1
    funext ρ₁
    change _ = (chainPhase (ρ₂.cochain₃ α) w₂ : ℂ) *
      ((chainPhase (ρ₁.cochain₃ α) w₁ : ℂ) * f (ρ₁.comap W₁.inEnd) y)
    ring
  simp only [hL]
  rw [← key]
  congr 1
  funext ρ
  change (chainPhase ((ρ.comap hX.right).cochain₃ α) w₂ : ℂ) *
    ((chainPhase ((ρ.comap hX.left).cochain₃ α) w₁ : ℂ) *
      f ((ρ.comap hX.left).comap W₁.inEnd) y) = _
  rw [hphase ρ, hin ρ, Circle.coe_mul]
  ring

/-- The amplitude of a gluing is the composite of the amplitudes of the two pieces. -/
theorem amplitude_comp [Finite G] {W₁ : BordismB S S'} {W₂ : BordismB S' S''} {X : BordismB S S''}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    amplitude α hα W₂ ∘ₗ amplitude α hα W₁ = amplitude α hα X :=
  ((isAmplitude_amplitude W₁).comp h (isAmplitude_amplitude W₂)).eq_amplitude

end FiniteGauge
