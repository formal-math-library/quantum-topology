/-
The amplitude of a closed manifold is the multiplication by its Dijkgraaf–Witten invariant.
-/
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.FiniteGauge.Amplitude
import Canon.Lemmas.FiniteGauge.HolonomyCountComponents
import Canon.Lemmas.Manifold.ModelTopology

/-!
# Closed manifolds

A closed oriented `3`-manifold is a bordism from the empty surface to itself.  It has a
fundamental cycle, which splits into cycles carried by its connected components, so it has a
Dijkgraaf–Witten invariant; and the integral of the action over its flat bundles is this
invariant, so the amplitude of the manifold is the multiplication by its invariant.
-/

open AlgebraicTopology BordismB
open scoped Manifold

noncomputable section

namespace FiniteGauge

variable {G : Type*} [Group G] {α : G → G → G → Circle} {hα : groupCohomology.IsMulCocycle₃B α}

/-- The chain `0` is a fundamental cycle of the empty surface. -/
theorem isFundamentalCycle_zero_empty :
    Manifold.IsFundamentalCycle (ClosedOrientedManifold.empty 2).orientation
      (0 : singularChain (ClosedOrientedManifold.empty 2).carrier 2) := by
  obtain ⟨y, hy⟩ := (ClosedOrientedManifold.empty 2).exists_isFundamentalCycle
  rwa [singularChain_eq_zero_of_isEmpty y] at hy

/-- The boundary of a sum of cycles indexed by any type is zero. -/
theorem singularChainBoundary_finsum_eq_zero {X : Type} [TopologicalSpace X] {ι : Type*}
    {n : ℕ} (w : ι → singularChain X n) (hb : ∀ c, singularChainBoundary X n (w c) = 0) :
    singularChainBoundary X n (∑ᶠ c, w c) = 0 := by
  rcases (Function.support w).finite_or_infinite with hfin | hinf
  · rw [map_finsum _ hfin]
    simp only [hb, finsum_zero]
  · rw [finsum_of_infinite_support hinf, map_zero]

/-- **Every closed oriented `3`-manifold has a Dijkgraaf–Witten invariant.** -/
theorem exists_isDijkgraafWittenInvariant
    (M : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)) :
    ∃ z : ℂ, IsDijkgraafWittenInvariant₃ α hα M.orientation z := by
  obtain ⟨w₀, hw₀, hbd⟩ :=
    M.exists_isFundamentalCycle_boundary_eq isFundamentalCycle_zero_empty
      isFundamentalCycle_zero_empty
  rw [map_zero, map_zero, sub_zero] at hbd
  obtain ⟨w, hw, -, hsum, hcyc⟩ := exists_connectedComponents_decomposition w₀
  choose x hx using fun c : ConnectedComponents M.carrier =>
    ConnectedComponents.surjective_coe c
  have hset : ∀ c, ConnectedComponents.mk ⁻¹' {c} = connectedComponent (x c) := by
    intro c
    ext y
    rw [Set.mem_preimage, Set.mem_singleton_iff]
    conv_lhs => rw [← hx c]
    exact ConnectedComponents.coe_eq_coe'
  refine ⟨_, x, w, hx, fun c => ?_, hcyc hbd, ?_, rfl⟩
  · rw [← hset c]
    exact hw c
  · rw [hsum]
    exact hw₀

/-- **The amplitude of a closed manifold is the multiplication by its Dijkgraaf–Witten
invariant.** -/
theorem IsAmplitude₃.eq_smul_id [Finite G]
    {M : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
    {Φ : StateSpace₃ α hα (ClosedOrientedManifold.empty 2) →ₗ[ℂ]
      StateSpace₃ α hα (ClosedOrientedManifold.empty 2)} (h : IsAmplitude₃ α hα M Φ) {z : ℂ}
    (hz : IsDijkgraafWittenInvariant₃ α hα M.orientation z) : Φ = z • LinearMap.id := by
  obtain ⟨x, w, hx, hw, hb, hfund, rfl⟩ := hz
  have hloc : LocallyPathConnectedSpace M.carrier :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (2 + 1)) M.carrier
  have hfin : ∀ c, Finite (FundamentalGroup M.carrier (x c) →* G) := fun c =>
    finite_monoidHom_fundamentalGroup
      (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ (2 + 1)) M.carrier) (x c)
  have hbd : singularChainBoundary M.carrier 3 (∑ᶠ c, w c) =
      singularChainPush 2 M.outEnd 0 - singularChainPush 2 M.inEnd 0 := by
    rw [map_zero, map_zero, sub_zero]
    exact singularChainBoundary_finsum_eq_zero w hb
  refine LinearMap.ext fun f => Subtype.ext (funext fun τ' => funext fun y' => ?_)
  rw [singularChain_eq_zero_of_isEmpty y']
  have key := h f τ' (∑ᶠ c, w c) 0 0 hfund isFundamentalCycle_zero_empty
    isFundamentalCycle_zero_empty hbd
  have hrange : Set.range M.outEnd = (∅ : Set M.carrier) := Set.range_eq_empty _
  have hC : {ρ : PathTransport M.carrier G | ρ.comap M.outEnd = τ'} = Set.univ :=
    Set.eq_univ_of_forall fun ρ => PathTransport.eq_of_isEmpty _ _
  have hint : (fun ρ : PathTransport M.carrier G =>
      (chainPhase (ρ.cochain₃ α) (∑ᶠ c, w c) : ℂ) * f (ρ.comap M.inEnd) 0) =
      fun ρ => (chainPhase (ρ.cochain₃ α) (∑ᶠ c, w c) : ℂ) * f τ' 0 := by
    funext ρ
    rw [PathTransport.eq_of_isEmpty (ρ.comap M.inEnd) τ']
  rw [hrange, hC, hint, bundleIntegral_mul_const,
    bundleIntegral_chainPhase_finsum_eq_finprod hα x hx hfin w hw hb] at key
  exact key

end FiniteGauge
