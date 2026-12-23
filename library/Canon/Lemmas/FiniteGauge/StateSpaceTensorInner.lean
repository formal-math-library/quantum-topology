/-
The tensor comparison of the state spaces is isometric.
-/
import Canon.Lemmas.FiniteGauge.BundleIntegralSum
import Canon.Lemmas.FiniteGauge.StateSpaceTensor

/-!
# The state space of a disjoint union, as a Hilbert space

The hermitian form of the state space of a disjoint union of two surfaces is the product of the
hermitian forms: the flat bundles on the disjoint union are the pairs of flat bundles, with the
products of the automorphism groups.
-/

open AlgebraicTopology BordismB
open scoped TensorProduct

noncomputable section

namespace FiniteGauge

variable {G : Type*} [Group G] {α : G → G → G → Circle} {hα : groupCohomology.IsMulCocycle₃B α}
  {S₁ S₂ : ClosedOrientedManifold 2}

/-- The product of the conjugate of a state and a state, at a fundamental cycle, takes the same
value on gauge equivalent path transports: the two states change by the same phase. -/
theorem StateSpace₃.conj_mul_gauge {S : ClosedOrientedManifold 2} (u v : StateSpace₃ α hα S)
    {y : singularChain S.carrier 2} (hy : Manifold.IsFundamentalCycle S.orientation y)
    (ρ : PathTransport S.carrier G) (k : S.carrier → G) :
    (starRingEnd ℂ) (u (ρ.gauge k) y) * v (ρ.gauge k) y = (starRingEnd ℂ) (u ρ y) * v ρ y := by
  have hu := u.2.2.1 ρ k y hy
  have hv := v.2.2.1 ρ k y hy
  have hc : (starRingEnd ℂ) (chainPhase (ρ.prism₃ α k) y : ℂ) *
      (chainPhase (ρ.prism₃ α k) y : ℂ) = 1 := by
    rw [Complex.conj_mul', Circle.norm_coe, Complex.ofReal_one, one_pow]
  change (starRingEnd ℂ) (u.1 (ρ.gauge k) y) * v.1 (ρ.gauge k) y =
    (starRingEnd ℂ) (u.1 ρ y) * v.1 ρ y
  rw [hu, hv, map_mul, mul_mul_mul_comm, hc, one_mul]

/-- **The tensor comparison is isometric**: the hermitian form of the state space of a disjoint
union, on two products of states, is the product of the hermitian forms. -/
theorem StateSpace₃.IsInner.tensorEquiv_tmul [Finite G]
    {B₁ : StateSpace₃ α hα S₁ → StateSpace₃ α hα S₁ → ℂ}
    {B₂ : StateSpace₃ α hα S₂ → StateSpace₃ α hα S₂ → ℂ}
    {B : StateSpace₃ α hα (S₁.sum S₂) → StateSpace₃ α hα (S₁.sum S₂) → ℂ}
    (h₁ : StateSpace₃.IsInner B₁) (h₂ : StateSpace₃.IsInner B₂) (h : StateSpace₃.IsInner B)
    (u₁ v₁ : StateSpace₃ α hα S₁) (u₂ v₂ : StateSpace₃ α hα S₂) :
    B (StateSpace₃.tensorEquiv α hα S₁ S₂ (u₁ ⊗ₜ[ℂ] u₂))
        (StateSpace₃.tensorEquiv α hα S₁ S₂ (v₁ ⊗ₜ[ℂ] v₂)) = B₁ u₁ v₁ * B₂ u₂ v₂ := by
  obtain ⟨y₁, hy₁⟩ := S₁.exists_isFundamentalCycle
  obtain ⟨y₂, hy₂⟩ := S₂.exists_isFundamentalCycle
  have hy : Manifold.IsFundamentalCycle (S₁.sum S₂).orientation
      (singularChainPush 2 (ContinuousMap.sumInl : C(S₁.carrier, (S₁.sum S₂).carrier)) y₁ +
        singularChainPush 2 (ContinuousMap.sumInr : C(S₂.carrier, (S₁.sum S₂).carrier)) y₂) :=
    Manifold.IsFundamentalCycle.sum hy₁ hy₂
  rw [h _ hy, h₁ y₁ hy₁, h₂ y₂ hy₂]
  have key := bundleIntegral_sum (G := G) (∅ : Set S₁.carrier) (∅ : Set S₂.carrier) Set.univ
    Set.univ (fun τ => (starRingEnd ℂ) (u₁ τ y₁) * v₁ τ y₁)
    (fun τ => (starRingEnd ℂ) (u₂ τ y₂) * v₂ τ y₂)
    (fun ρ k _ _ _ => StateSpace₃.conj_mul_gauge u₁ v₁ hy₁ ρ k)
    (fun ρ k _ _ _ => StateSpace₃.conj_mul_gauge u₂ v₂ hy₂ ρ k)
    (finite_quotient_gaugeSetoid_empty_univ S₁) (finite_quotient_gaugeSetoid_empty_univ S₂)
  rw [Set.image_empty, Set.image_empty, Set.union_self] at key
  have hC : {ρ : PathTransport (S₁.carrier ⊕ S₂.carrier) G |
      ρ.comap ⟨Sum.inl, continuous_inl⟩ ∈ (Set.univ : Set (PathTransport S₁.carrier G)) ∧
        ρ.comap ⟨Sum.inr, continuous_inr⟩ ∈ (Set.univ : Set (PathTransport S₂.carrier G))} =
      Set.univ :=
    Set.eq_univ_of_forall fun ρ => ⟨Set.mem_univ _, Set.mem_univ _⟩
  rw [hC] at key
  rw [← key]
  refine congrArg (bundleIntegral ∅ Set.univ) (funext fun τ => ?_)
  rw [StateSpace₃.tensorEquiv_tmul_apply, StateSpace₃.tensorEquiv_tmul_apply, map_mul,
    mul_mul_mul_comm]
  rfl

end FiniteGauge
