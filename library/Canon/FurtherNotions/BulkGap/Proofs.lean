/-
The bulk gap of a ground state is a gap of the spectrum of its bulk Hamiltonian: proof.
-/
import Canon.Lemmas.BulkGap.Core
import Canon.Lemmas.BulkGap.GeneratorCore
import Canon.Lemmas.BulkGap.GroundGroup
import Canon.Lemmas.BulkGap.Spectrum
import Canon.FurtherNotions.BulkGap.Statements

/-!
# The bulk gap and the spectrum of the bulk Hamiltonian

The bulk Hamiltonian `H` of a ground state has `H (π a Ω) = π (D a) Ω` for local `a`, and the
vectors `π a Ω` form a core of `H`.  The inequality of the bulk gap on local elements is `γ H ≤ H²`
on this core.

* `ComparisonTheorems.BulkGap.hasSpectralGap_iff_hasBulkGap_proved`: the theorem.
-/

open Filter Topology Quantum.Lattice Published.QuantumLattice
open scoped ComplexOrder CStarAlgebra InnerProductSpace

namespace ComparisonTheorems.BulkGap

section Derivation

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι)
  {Φ : ∀ X : Finset V, VolumeOp d X}

/-- The derivation of an interaction is the limit of the commutators. -/
theorem tendsto_interactionDerivation (a : (interactionDerivation hι Φ).domain) :
    Tendsto (fun Λ => ι Λ (volumeHamiltonian Φ Λ) * (a : A) - a * ι Λ (volumeHamiltonian Φ Λ)) atTop
      (𝓝 (interactionDerivation hι Φ a)) :=
  tendsto_nhds_limUnder a.2.2

/-- An element of a finite volume whose commutators converge is in the domain of the derivation. -/
theorem exists_interactionDerivation_eq {X : Finset V} {x : VolumeOp d X} {c : A}
    (h : Tendsto (fun Λ => ι Λ (volumeHamiltonian Φ Λ) * ι X x -
      ι X x * ι Λ (volumeHamiltonian Φ Λ)) atTop (𝓝 c)) :
    ∃ a : (interactionDerivation hι Φ).domain, (a : A) = ι X x ∧ interactionDerivation hι Φ a = c :=
  ⟨⟨ι X x, Set.mem_iUnion.2 ⟨X, x, rfl⟩, c, h⟩, rfl,
    tendsto_nhds_unique (tendsto_interactionDerivation hι _) h⟩

/-- For interactions of short range every local element is in the domain of the derivation, with a
local value. -/
theorem mem_domain_interactionDerivation {N : ℕ} (hΦ : IsShortRange Φ N) {a : A}
    (ha : a ∈ localAlgebra hι) : ∃ h : a ∈ (interactionDerivation hι Φ).domain,
      interactionDerivation hι Φ ⟨a, h⟩ ∈ localAlgebra hι := by
  obtain ⟨X, x, rfl⟩ := Set.mem_iUnion.1 ha
  obtain ⟨Y, _, ⟨b, rfl⟩, hb⟩ := exists_commutator_eq hι hΦ (apply_mem_localRange X x)
  have h := tendsto_const_nhds.congr' (hb.mono fun Λ h => h.symm)
  refine ⟨⟨ha, _, h⟩, ?_⟩
  rw [tendsto_nhds_unique (tendsto_interactionDerivation hι ⟨ι X x, ha, _, h⟩) h]
  exact Set.mem_iUnion.2 ⟨Y, b, rfl⟩

end Derivation

/-- **The bulk gap is a gap of the spectrum.**

Route: `H (π a Ω) = π (D a) Ω` (`hasDerivAt_unitaryGroup`), the vectors `π a Ω` of
local elements form a core of `H`, and the inequality is `γ H ≤ H²` on this core, which for positive
`H` is the condition on the spectrum (`forall_exists_isResolvent_iff`).  The local elements are
analytic (Bratteli–Robinson 2, Theorem 6.2.4) by `exists_forall_hasSum` and form a core of the
generator of the dynamics by `mem_closure_localGraph`; ground states are invariant by
`apply_eq_of_ground`; Stone's theorem is `UnitaryGroup.isSelfAdjoint_generator'`.  That the local
elements form a core is not assumed as a hypothesis; here it is proved. -/
theorem hasSpectralGap_iff_hasBulkGap_proved {V : Type*} [PseudoMetricSpace V] [DecidableEq V]
    (hV : ∀ r : ℝ, ∃ N : ℕ, ∀ x : V, (Metric.closedBall x r).encard ≤ N)
    {d : V → ℕ} {A : Type*} [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra d ι) {Φ : ∀ X : Finset V, VolumeOp d X}
    (hΦ : IsBoundedFiniteRange Φ) :
    (interactionDerivation hι Φ).domain = (localAlgebra hι).toSubmodule ∧
    (∀ a, interactionDerivation hι Φ a ∈ localAlgebra hι) ∧
    (∃! τ : ℝ → (A ≃⋆ₐ[ℂ] A), IsDynamics ι Φ τ) ∧
    ∀ (τ : ℝ → (A ≃⋆ₐ[ℂ] A)) (hτ : IsDynamics ι Φ τ),
      (∀ t a, Tendsto (fun Λ => heisenbergEvolution (ι Λ (volumeHamiltonian Φ Λ)) t a) atTop
        (𝓝 (τ t a))) ∧
      Complex.I • interactionDerivation hι Φ ≤ dynamicsGenerator hτ ∧
      (∀ a ∈ localAlgebra hι, AnalyticOnNhd ℝ (fun t => τ t a) Set.univ) ∧
      ∀ (φ : A →ₗ[ℂ] ℂ) (hφ : IsGroundStateOf hτ φ) (𝓗 : Type*) [NormedAddCommGroup 𝓗]
        [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗] (π : A →⋆ₐ[ℂ] (𝓗 →L[ℂ] 𝓗)) (Ω : 𝓗)
        (hπ : π.IsGNSTriple φ Ω),
        (∃! H : 𝓗 →ₗ.[ℂ] 𝓗, IsBulkHamiltonian hφ hπ H) ∧
        ∀ (H : 𝓗 →ₗ.[ℂ] 𝓗) (hH : IsBulkHamiltonian hφ hπ H),
          (∀ a : (interactionDerivation hι Φ).domain, ∃ ξ : H.domain, ξ = π a Ω ∧
            H ξ = π (interactionDerivation hι Φ a) Ω ∧
            φ (star (a : A) * interactionDerivation hι Φ a) = inner ℂ (ξ : 𝓗) (H ξ) ∧
            φ (star (interactionDerivation hι Φ a) * interactionDerivation hι Φ a) = ‖H ξ‖ ^ 2) ∧
          H.HasCore (Submodule.span ℂ ((fun a => π a Ω) '' localAlgebra hι)) ∧
          ∀ γ : ℝ, 0 < γ →
            (operatorSpectrum H \ {0} ⊆ (fun r : ℝ => (r : ℂ)) '' Set.Ici γ ↔
              ∀ a : (interactionDerivation hι Φ).domain,
                γ * (φ (star (a : A) * interactionDerivation hι Φ a)).re ≤
                  (φ (star (interactionDerivation hι Φ a) * interactionDerivation hι Φ a)).re) ∧
            (operatorSpectrum H \ {0} ⊆ (fun r : ℝ => (r : ℂ)) '' Set.Ici γ ↔ HasBulkGap ι Φ φ γ) ∧
            (HasSpectralGap hH γ ↔ (∀ ψ, IsGroundStateOf hτ ψ → ψ = φ) ∧ HasBulkGap ι Φ φ γ) := by
  have hsa := hΦ.isSelfAdjoint
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ X, ‖Φ X‖ ≤ M :=
    hΦ.bddAbove_norm.imp fun M hM X => hM ⟨X, rfl⟩
  obtain ⟨N, hS⟩ := exists_isShortRange (Φ := Φ) (fun r => (hV r).imp fun N hN x S hS => by
    have h : (S : Set V) ⊆ Metric.closedBall x r := fun y hy => by
      rw [Metric.mem_closedBall, dist_comm]
      exact hS y hy
    simpa using (Set.encard_le_encard h).trans (hN x)) <| hΦ.exists_range.imp fun R hR X hX => by
    obtain ⟨x, hx, y, hy, h⟩ := hX
    exact hR X (h.trans_le (Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hx hy))
  set D := interactionDerivation hι Φ with hDdef
  have hD := tendsto_interactionDerivation hι (Φ := Φ)
  refine ⟨le_antisymm (fun a ha => ha.1) fun a ha =>
    (mem_domain_interactionDerivation hι hS ha).1, fun a =>
    (mem_domain_interactionDerivation hι hS a.2.1).2, existsUnique_isDynamics hι hS hsa hM,
    fun τ hτ => ?_⟩
  have hloc : ∀ a : D.domain, AnalyticOnNhd ℝ (fun t => τ t a) Set.univ ∧
      HasDerivAt (fun t => τ t (a : A)) (Complex.I • D a) 0 := fun a => by
    obtain ⟨X, x, hx⟩ := Set.mem_iUnion.1 a.2.1
    have h := hD a
    rw [← hx] at h ⊢
    exact analyticOnNhd_dynamics hτ hS hM h
  refine ⟨fun t a => Checks.Quantum.tendsto_evolution hτ t a,
    ⟨fun a ha => (hloc ⟨a, ha⟩).2.differentiableAt, fun x y hxy => ?_⟩, fun a ha =>
    (hloc ⟨a, (mem_domain_interactionDerivation hι hS ha).1⟩).1,
    fun φ hφ 𝓗 _ _ _ π Ω hπ => ⟨?_, fun H hH => ?_⟩⟩
  · obtain ⟨y, hy⟩ := y
    obtain rfl : (x : A) = y := hxy
    exact (hloc x).2.deriv.symm
  · obtain ⟨H, ⟨h1, h2, h3⟩, hu⟩ := existsUnique_generator hτ.apply_add hτ.continuous hφ.isState
      (fun a b hab => by
        have h := hφ.nonneg ⟨a, hab.differentiableAt⟩
        rwa [show dynamicsGenerator hτ ⟨a, hab.differentiableAt⟩ = b from hab.deriv] at h) hπ
    exact ⟨H, ⟨h1, h2, h3⟩, fun K hK => hu K ⟨hK.isSelfAdjoint, hK.nonneg, hK.exists_unitaryGroup⟩⟩
  obtain ⟨-, hnn, U, hU, rfl, hcov⟩ := id hH
  have hmem : ∀ a : D.domain, (π a Ω, π (D a) Ω) ∈ (UnitaryGroup.generator U).graph := fun a => by
    refine (UnitaryGroup.mem_graph_generator _ _).2
      ((hasDerivAt_unitaryGroup hcov (hloc a).2).congr_deriv ?_)
    rw [map_smul, smul_apply]
  set S : Set (𝓗 × 𝓗) := Set.range fun a : D.domain => (π a Ω, π (D a) Ω) with hSdef
  have hSg : S ⊆ (UnitaryGroup.generator U).graph := Set.range_subset_iff.2 hmem
  have hcore : ((UnitaryGroup.generator U).graph : Set (𝓗 × 𝓗)) ⊆ closure S := by
    rintro ⟨v, w⟩ hvw
    refine closure_minimal ?_ isClosed_closure (mem_closure_graph hτ.apply_add hτ.continuous
      hπ.denseRange hU hcov ((UnitaryGroup.mem_graph_generator v w).1 hvw))
    rintro _ ⟨a, c, hac, rfl⟩
    have hL : Continuous fun a : A => π a Ω := (map_continuous π).clm_apply continuous_const
    refine map_mem_closure (f := Prod.map (fun a => π a Ω) fun a => π a Ω) (by fun_prop)
      (mem_closure_localGraph hτ hS hM hac) ?_
    rintro _ ⟨X, x, c, hc, rfl⟩
    obtain ⟨a, h1, h2⟩ := exists_interactionDerivation_eq hι hc
    exact ⟨a, by simp only [D, h1, h2, Prod.map_apply]⟩
  have hfst : Prod.fst '' S = (fun a => π a Ω) '' localAlgebra hι := by
    rw [← Set.range_comp]
    refine Set.Subset.antisymm (Set.range_subset_iff.2 fun a => ⟨a, a.2.1, rfl⟩) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨⟨a, (mem_domain_interactionDerivation hι hS ha).1⟩, rfl⟩
  refine ⟨fun a => ?_, hfst ▸ hasCore_generator hU hSg hcore, fun γ hγ => ?_⟩
  · obtain ⟨ξ, h1, h2⟩ := (LinearPMap.mem_graph_iff _).1 (hmem a)
    simp only at h1 h2
    refine ⟨ξ, h1, h2, ?_⟩
    rw [h1, h2, hπ.inner_apply_apply]
    exact ⟨rfl, (hπ.inner_apply_apply _ _).symm.trans (inner_self_eq_norm_sq_to_K _)⟩
  have hmain : operatorSpectrum (UnitaryGroup.generator U) \ {0} ⊆
      (fun r : ℝ => (r : ℂ)) '' Set.Ici γ ↔
      ∀ a : D.domain, γ * (φ (star (a : A) * D a)).re ≤ (φ (star (D a) * D a)).re := by
    have h1 := forall_exists_isResolvent_iff hU hγ (fun x => (Complex.nonneg_iff.1 (hnn x)).1)
      hSg hcore
    refine Iff.trans ⟨fun h z h0 hz => ?_, fun h z hz => ?_⟩ (h1.trans ?_)
    · by_contra hcon
      obtain ⟨r, hr, hrz⟩ := h ⟨hcon, h0⟩
      exact hz r hr hrz.symm
    · by_contra hcon
      exact hz.1 (h z hz.2 fun r hr hzr => hcon ⟨r, hr, hzr.symm⟩)
    · refine Set.forall_mem_range.trans (forall_congr' fun a => ?_)
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hπ.inner_apply_apply, hπ.inner_apply_apply]
      rfl
  have hgap : operatorSpectrum (UnitaryGroup.generator U) \ {0} ⊆
      (fun r : ℝ => (r : ℂ)) '' Set.Ici γ ↔ HasBulkGap ι Φ φ γ := by
    refine hmain.trans ⟨fun h => ⟨⟨hι, hφ.isState, hsa, fun X x => ?_⟩, hγ, fun X x b hb => ?_⟩,
      fun h a => ?_⟩
    · obtain ⟨hx, -⟩ := mem_domain_interactionDerivation hι hS (Set.mem_iUnion.2 ⟨X, x, rfl⟩)
      have h1 := (hloc ⟨ι X x, hx⟩).2
      have h2 := hφ.nonneg ⟨ι X x, h1.differentiableAt⟩
      rw [show dynamicsGenerator hτ ⟨ι X x, h1.differentiableAt⟩ = _ from h1.deriv, mul_smul_comm,
        map_smul, smul_eq_mul, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] at h2
      exact ⟨_, hD ⟨ι X x, hx⟩, h2⟩
    · obtain ⟨a, h1, h2⟩ := exists_interactionDerivation_eq hι hb
      rw [← h1, ← h2]
      exact h a
    · obtain ⟨X, x, hx⟩ := Set.mem_iUnion.1 a.2.1
      have h1 := hD a
      rw [← hx] at h1 ⊢
      exact h.mul_re_le X x _ h1
  exact ⟨hmain, hgap, and_congr_right fun _ => (and_iff_right hγ).trans hgap⟩

end ComparisonTheorems.BulkGap
