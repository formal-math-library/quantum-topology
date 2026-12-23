/-
The states of a connected surface as twisted class functions of the holonomy.
-/
import Canon.Lemmas.FiniteGauge.HolonomyCountComponents
import Canon.Lemmas.FiniteGauge.SurfaceStateSpace

/-!
# States of a connected surface as twisted class functions

Fix a point `x` of a connected surface, a fundamental cycle and a path transport `τ γ` with
holonomy `γ` for every homomorphism `γ` from the fundamental group to the finite group `G`.  The
values of a state at these path transports are a function of `γ` which conjugation by `g`
multiplies by a phase `c g γ`, the value of a prism cochain, and every such function comes from
a state.

## Main result

* `FiniteGauge.StateSpace₃.exists_twist`: the phases, and the characterisation of the functions.
-/

namespace FiniteGauge.StateSpace₃

open AlgebraicTopology BordismB groupCohomology MulAction
open scoped Manifold

variable {G : Type*} [Group G] [Finite G] {α : G → G → G → Circle} {hα : IsMulCocycle₃B α}
  {S : ClosedOrientedManifold 2}

/-- **The values of the states of a connected surface on based bundles are the twisted class
functions.**  There are phases `c g γ` such that a function `φ` of the homomorphisms is the
family of values of a state at the path transports `τ γ` and the cycle `y` exactly when
`φ (g γ g⁻¹) = c g γ φ γ`. -/
theorem exists_twist [PathConnectedSpace S.carrier] (x : S.carrier)
    {y : singularChain S.carrier 2} (hy : Manifold.IsFundamentalCycle S.orientation y)
    (τ : (FundamentalGroup S.carrier x →* G) → PathTransport S.carrier G)
    (hτ : ∀ γ, (τ γ).holonomyHom x = γ) :
    ∃ c : G → (FundamentalGroup S.carrier x →* G) → Circle,
      ∀ φ : (FundamentalGroup S.carrier x →* G) → ℂ,
        (∀ g γ, φ ((MulAut.conj g).toMonoidHom.comp γ) = c g γ * φ γ) ↔
          ∃ f : StateSpace₃ α hα S, ∀ γ, f (τ γ) y = φ γ := by
  classical
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 2) S.carrier
  have : Finite (FundamentalGroup S.carrier x →* G) :=
    finite_monoidHom_fundamentalGroup
      (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 2) S.carrier) x
  let _ := MonoidHom.conjMulAction (FundamentalGroup S.carrier x) G
  have hx : ∀ c, ConnectedComponents.mk ((fun _ => x) c) = c := fun c => Subsingleton.elim _ c
  have hk : ∀ (g : G) (γ : FundamentalGroup S.carrier x →* G),
      ∃ k : S.carrier → G, k x = g⁻¹ ∧ τ (g • γ) = (τ γ).gauge k := by
    intro g γ
    obtain ⟨k, hk, e⟩ := PathTransport.exists_eq_gauge_of_forall_holonomyHom_conj (τ γ) (τ (g • γ))
      (fun _ => x) hx (fun _ => g⁻¹) fun c u => by
        rw [hτ, hτ]
        change g * γ u * g⁻¹ = (g⁻¹)⁻¹ * γ u * g⁻¹
        rw [inv_inv]
    exact ⟨k, hk (ConnectedComponents.mk x), e⟩
  choose k hk1 hk2 using hk
  refine ⟨fun g γ => chainPhase ((τ γ).prism₃ α (k g γ)) y, fun φ => ⟨fun hφ => ?_, ?_⟩⟩
  · have horbit : ∀ γ γ', (∃ m, τ γ' = (τ γ).gauge m) → γ' ∈ orbit G γ := by
      rintro γ γ' ⟨m, e⟩
      refine ⟨(m x)⁻¹, MonoidHom.ext fun u => ?_⟩
      have h := PathTransport.holonomyHom_gauge (τ γ) m x u
      rw [← e, hτ, hτ] at h
      change (m x)⁻¹ * γ u * ((m x)⁻¹)⁻¹ = γ' u
      rw [inv_inv, h]
    have hF : ∀ γ, ∃ F : StateSpace₃ α hα S,
        ∀ γ', F (τ γ') y = if γ' ∈ orbit G γ then φ γ' else 0 := by
      intro γ
      rcases eq_or_ne (φ γ) 0 with h0 | h0
      · refine ⟨0, fun γ' => ?_⟩
        rw [zero_apply]
        split_ifs with h
        · obtain ⟨g, rfl⟩ := h
          change 0 = φ ((MulAut.conj g).toMonoidHom.comp γ)
          rw [hφ, h0, mul_zero]
        · rfl
      · have hstab : ∀ m : S.carrier → G, (τ γ).gauge m = τ γ →
            chainPhase ((τ γ).prism₃ α m) y = 1 := by
          intro m hm
          have hfix : (m x)⁻¹ • γ = γ := MonoidHom.ext fun u => by
            have h := PathTransport.holonomyHom_gauge (τ γ) m x u
            rw [hm, hτ] at h
            change (m x)⁻¹ * γ u * ((m x)⁻¹)⁻¹ = γ u
            rw [inv_inv]
            exact h.symm
          have e : k (m x)⁻¹ γ = m := PathTransport.eq_of_gauge_eq_self_of_forall_eq (τ γ)
            (fun _ => x) hx (by rw [← hk2, hfix]) hm fun _ => by rw [hk1, inv_inv]
          have h : φ ((MulAut.conj (m x)⁻¹).toMonoidHom.comp γ) =
              (chainPhase ((τ γ).prism₃ α (k (m x)⁻¹ γ)) y : ℂ) * φ γ := hφ (m x)⁻¹ γ
          rw [show (MulAut.conj (m x)⁻¹).toMonoidHom.comp γ = γ from hfix, e] at h
          exact Circle.ext ((mul_eq_right₀ h0).1 h.symm)
        obtain ⟨f, -, hf1, hf0⟩ := exists_apply_gauge_eq_chainPhase (α := α) hα hy hstab
        refine ⟨φ γ • f, fun γ' => ?_⟩
        rw [smul_apply]
        split_ifs with h
        · obtain ⟨g, rfl⟩ := h
          change φ γ * f (τ (g • γ)) y = φ ((MulAut.conj g).toMonoidHom.comp γ)
          rw [hk2, hf1, hφ, mul_comm]
        · rw [hf0 _ (fun hm => h (horbit γ γ' hm)), mul_zero]
    choose F hF using hF
    have := Fintype.ofFinite (orbitRel.Quotient G (FundamentalGroup S.carrier x →* G))
    refine ⟨∑ q : orbitRel.Quotient G (FundamentalGroup S.carrier x →* G), F q.out, fun γ' => ?_⟩
    let ev : StateSpace₃ α hα S →ₗ[ℂ] ℂ :=
      { toFun := fun f => f (τ γ') y
        map_add' := fun f f' => add_apply f f' _ _
        map_smul' := fun a f => smul_apply a f _ _ }
    change ev _ = _
    rw [map_sum, Finset.sum_eq_single (Quotient.mk'' γ')]
    · change F _ (τ γ') y = φ γ'
      rw [hF, if_pos]
      have h : orbitRel G _ γ' (Quotient.mk'' γ' :
          orbitRel.Quotient G (FundamentalGroup S.carrier x →* G)).out :=
        Quotient.exact (Quotient.out_eq _).symm
      exact h
    · intro q _ hq
      change F _ (τ γ') y = 0
      rw [hF, if_neg]
      intro h
      refine hq ?_
      rw [← Quotient.out_eq q]
      exact (Quotient.sound (a := γ') (b := q.out) h).symm
    · exact fun h => absurd (Finset.mem_univ _) h
  · rintro ⟨f, hf⟩ g γ
    rw [← hf, ← hf γ, show (MulAut.conj g).toMonoidHom.comp γ = g • γ from rfl, hk2,
      apply_gauge f _ _ hy]

end FiniteGauge.StateSpace₃
