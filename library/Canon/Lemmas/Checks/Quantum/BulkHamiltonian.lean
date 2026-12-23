/-
The bulk Hamiltonian of a ground state: existence, uniqueness and positivity.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.PureState
import Canon.Lemmas.Checks.Quantum.GeneratorSpectrum
import Canon.Lemmas.FurtherTheory.HallConductance.UniqueGap

/-!
# The bulk Hamiltonian of a ground state

For bounded terms of finite range with a dynamics `τ`, the GNS representation of a ground state has
exactly one unitary group `U` with `U t (π a Ω) = π (τ t a) Ω`.  Its generator is positive: this is
the bulk Hamiltonian, and the vectors `π a Ω` of local elements are a core of it.  The state is a
gapped ground state exactly when it is the only ground state and the spectrum of this operator has a
gap above `0`.

* `Checks.Quantum.exists_bulkGroup`: the group in every GNS triple, with the core.
* `Checks.Quantum.existsUnique_bulkHamiltonian`: the bulk Hamiltonian.
* `Checks.Quantum.isGroundState_iff_generator`: ground states by the generator of the dynamics.
* `Checks.Quantum.isGappedGroundState_iff_spectrum`: the gap as a gap of the spectrum.
-/

open Filter Topology Complex
open Quantum.Lattice LatticeDynamics FurtherTheory
open scoped InnerProductSpace ComplexOrder

namespace Checks.Quantum

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ∀ X : Finset V, VolumeOp d X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H} {ω : A →ₗ[ℂ] ℂ}

/-- **The bulk group.** For bounded terms of finite range every GNS triple of a ground state has a
unitary group that moves `π a Ω` to `π (τ t a) Ω`, and the pairs `(π a Ω, π [H, a] Ω)` of local
elements `a` are dense in the graph of its generator. -/
theorem exists_bulkGroup {G : SiteGeometry V} {R : ℕ}
    (hR : ∀ X, Φ X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, G.dist x y ≤ R) (x₀ : V) {M : ℝ} (hM : ∀ X, ‖Φ X‖ ≤ M)
    {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} (hτ : IsDynamics ι Φ τ) (hω : IsGroundState ι Φ ω)
    (hπ : π.IsGNSTriple ω Ω) :
    ∃ U : ℝ → H →L[ℂ] H, UnitaryGroup U ∧ (∀ t a, U t (π a Ω) = π (τ t a) Ω) ∧
      ∀ v w, HasDerivAt (fun t => U t v) (I • w) 0 →
        (v, w) ∈ closure {q : H × H | ∃ (X : Finset V) (a : VolumeOp d X) (c : A),
          HasCommutator ι Φ (ι X a) c ∧ (π (ι X a) Ω, π c Ω) = q} := by
  have hι := hω.isQuasiLocalAlgebra
  have hsa : ∀ i : SmallSet G R, IsSelfAdjoint (smallTerm ι Φ i) := fun i =>
    (hτ.isSelfAdjoint _).map (ι i.1)
  have hlim := tendsto_heisenberg_ballHamiltonian hR hM hτ x₀
  have hnn : ∀ S, ∀ x ∈ localRange ι S, ∀ᶠ n in atTop, 0 ≤ ω (star x *
      (ballHamiltonian G R ι Φ x₀ n * x - x * ballHamiltonian G R ι Φ x₀ n)) := by
    rintro S _ ⟨a, rfl⟩
    obtain ⟨e, he, he0⟩ := hω.nonneg S a
    exact (HasCommutator.eventually_eq hR hι x₀ he).mono fun n hn => by rwa [← hn] at he0
  obtain ⟨K, _, _, _, ρ, Θ, W, hρ, hW, hΘ, hcov, hcore⟩ := exists_groundRepresentation
    (E := ballSequence G R x₀) (h := smallTerm ι Φ) hι.isLocalNet_localRange
    ((norm_nonneg _).trans (hM ∅)) (fun i => apply_mem_localRange _ _) hsa
    (fun i => by simpa [smallTerm, hι.norm_apply] using hM i.1) hlim hτ.continuous
    hι.dense_localRange hω.isState hnn
  obtain ⟨e, heΘ, he⟩ := hρ.exists_unitary hπ
  have heπ : ∀ a, e (ρ a Θ) = π a Ω := fun a => by rw [he, heΘ]
  let U : ℝ → H →L[ℂ] H := fun t =>
    (e : K →L[ℂ] H) ∘L W t ∘L (e.symm : H →L[ℂ] K)
  have hUe : ∀ t v, U t (e v) = e (W t v) := fun t v => by
    show e (W t (e.symm (e v))) = _
    rw [e.symm_apply_apply]
  refine ⟨U, ⟨?_, fun s t => ?_, fun t x => ?_, fun x => ?_⟩, fun t a => ?_, fun v w h => ?_⟩
  · refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨v, rfl⟩ := e.surjective x
    rw [hUe, hW.zero_apply]
    rfl
  · refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨v, rfl⟩ := e.surjective x
    show U (s + t) (e v) = U s (U t (e v))
    rw [hUe, hUe, hUe, hW.apply_apply]
  · obtain ⟨v, rfl⟩ := e.surjective x
    rw [hUe, e.norm_map, hW.norm_map, e.norm_map]
  · obtain ⟨v, rfl⟩ := e.surjective x
    simp only [hUe]
    exact e.continuous.comp (hW.continuous v)
  · rw [← heπ, hUe, hcov, hΘ, heπ]
  · obtain ⟨v, rfl⟩ := e.surjective v
    obtain ⟨w, rfl⟩ := e.surjective w
    have h0 : HasDerivAt (fun t => W t v) (I • w) 0 := by
      have h1 := ((e.symm : H →L[ℂ] K).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
      refine (h1.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
      · show e.symm (I • e w) = _
        rw [map_smul, e.symm_apply_apply]
      · show W t v = e.symm (U t (e v))
        rw [hUe, e.symm_apply_apply]
    refine map_mem_closure (f := Prod.map e e) (by fun_prop) (hcore v w h0) ?_
    rintro _ ⟨S, _, ⟨a, rfl⟩, c, hc, rfl⟩
    obtain ⟨b, hb, -⟩ := hω.nonneg S a
    obtain ⟨n, h1, h2⟩ := (hc.and (HasCommutator.eventually_eq hR hι x₀ hb)).exists
    exact ⟨S, a, c, h1.symm.trans h2 ▸ hb, by rw [Prod.map_apply, heπ, heπ]; rfl⟩

/-- A vector moved from the cyclic one by a local element has the commutator as derivative. -/
theorem hasDerivAt_bulkGroup {G : SiteGeometry V} {R : ℕ}
    (hR : ∀ X, Φ X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, G.dist x y ≤ R) (x₀ : V) {M : ℝ} (hM : ∀ X, ‖Φ X‖ ≤ M)
    {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} (hτ : IsDynamics ι Φ τ) {X : Finset V} {a : VolumeOp d X} {c : A}
    (hc : HasCommutator ι Φ (ι X a) c) : HasDerivAt (fun t => τ t (ι X a)) (I • c) 0 := by
  have hsa : ∀ i : SmallSet G R, IsSelfAdjoint (smallTerm ι Φ i) := fun i =>
    (hτ.isSelfAdjoint _).map (ι i.1)
  have hlim := tendsto_heisenberg_ballHamiltonian hR hM hτ x₀
  have h := hasDerivAt_limit_dynamics hsa hlim hτ.continuous
    (HasCommutator.eventually_eq hR hτ.isQuasiLocalAlgebra x₀ hc) 0
  rwa [show τ 0 c = c from tendsto_nhds_unique (hlim 0 c) (by simp)] at h

/-- The vectors moved by a differentiable path of elements are differentiable. -/
theorem hasDerivAt_apply_vector {f : ℝ → A} {b : A} (h : HasDerivAt f b 0) :
    HasDerivAt (fun t => π (f t) Ω) (π b Ω) 0 := by
  let L : A →L[ℂ] H := LinearMap.mkContinuous
    { toFun := fun a => π a Ω
      map_add' := fun a b => by rw [map_add, add_apply]
      map_smul' := fun z a => by rw [map_smul, smul_apply, RingHom.id_apply] } ‖Ω‖ fun a => by
      rw [mul_comm]
      exact ((π a).le_opNorm Ω).trans
        (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le π a) (norm_nonneg Ω))
  exact (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h

section Range

variable {G : SiteGeometry V} {R : ℕ} (hR : ∀ X, Φ X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, G.dist x y ≤ R)
  (x₀ : V) {M : ℝ} (hM : ∀ X, ‖Φ X‖ ≤ M) {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} (hτ : IsDynamics ι Φ τ)
include hR x₀ hM hτ

/-- **The bulk Hamiltonian.** For bounded terms of finite range exactly one positive operator `T` on
the space of a ground state has `exp (i t T) (π a Ω) = π (τ t a) Ω`. -/
theorem existsUnique_bulkHamiltonian (hω : IsGroundState ι Φ ω) (hπ : π.IsGNSTriple ω Ω) :
    ∃! T : H →ₗ.[ℂ] H, (∀ x : T.domain, 0 ≤ ⟪(x : H), T x⟫_ℂ) ∧
      ∃ U : ℝ → H →L[ℂ] H, UnitaryGroup U ∧ UnitaryGroup.generator U = T ∧
        ∀ t a, U t (π a Ω) = π (τ t a) Ω := by
  obtain ⟨U, hU, hcov, hcore⟩ := exists_bulkGroup hR x₀ hM hτ hω hπ
  refine ⟨UnitaryGroup.generator U, ⟨fun x => ?_, U, hU, rfl, hcov⟩, ?_⟩
  · have hd := UnitaryGroup.hasDerivAt_generator x
    have him := congrArg Complex.im (inner_conj_symm (x : H) (UnitaryGroup.generator U x))
    rw [hU.inner_deriv_symm hd hd, conj_im] at him
    refine Complex.nonneg_iff.2 ⟨?_, by linarith⟩
    refine closure_minimal (t := {q : H × H | 0 ≤ (⟪q.1, q.2⟫_ℂ).re}) ?_
      (isClosed_le (by fun_prop) (by fun_prop)) (hcore _ _ hd)
    rintro _ ⟨X, a, c, hc, rfl⟩
    obtain ⟨b, hb, h0⟩ := hω.nonneg X a
    obtain rfl := tendsto_nhds_unique hb hc
    show 0 ≤ (⟪π (ι X a) Ω, π b Ω⟫_ℂ).re
    rw [hπ.inner_apply_apply]
    exact (Complex.nonneg_iff.1 h0).1
  · rintro _ ⟨-, W, hW, rfl, hcov'⟩
    congr 1
    funext t
    refine DFunLike.coe_injective (hπ.denseRange.equalizer (W t).continuous (U t).continuous ?_)
    funext a
    exact (hcov' t a).trans (hcov t a).symm

/-- **Ground states by the generator.** For bounded terms of finite range a state is a ground state
exactly when `-i ω (a* δ a)` is real and at least `0` for every `a` in the domain of the generator
`δ` of the dynamics. -/
theorem isGroundState_iff_generator (hω : CStarAlgebra.IsState ω) :
    IsGroundState ι Φ ω ↔
      ∀ a b : A, HasDerivAt (fun t => τ t a) b 0 → 0 ≤ -I * ω (star a * b) := by
  have hι := hτ.isQuasiLocalAlgebra
  constructor
  · intro h a b hab
    obtain ⟨K, _, _, _, ρ, ξ, -, hξ⟩ := hω.exists_gns
    obtain ⟨L, _, _, _, σ, Θ, hσ⟩ := StarAlgHom.exists_isGNSTriple_of_vector ρ ξ ω fun b =>
      (hξ b).symm
    obtain ⟨T, ⟨hT, U, hU, rfl, hcov⟩, -⟩ := existsUnique_bulkHamiltonian hR x₀ hM hτ h hσ
    have hd : HasDerivAt (fun t => U t (σ a Θ)) (I • σ (-I • b) Θ) 0 := by
      simp only [hcov]
      refine (hasDerivAt_apply_vector hab).congr_deriv ?_
      rw [map_smul, smul_apply, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]
    obtain ⟨x, hx1, hx2⟩ := (LinearPMap.mem_graph_iff _).1
      ((UnitaryGroup.mem_graph_generator _ _).2 hd)
    simp only at hx1 hx2
    have h0 := hT x
    rwa [hx1, hx2, hσ.inner_apply_apply, mul_smul_comm, map_smul, smul_eq_mul] at h0
  · refine fun h => ⟨hι, hω, hτ.isSelfAdjoint, fun X a => ?_⟩
    obtain ⟨c, hc⟩ := hι.exists_commutator_volumeHamiltonian_eq Φ X
      (X.biUnion fun x => G.ball x R) (fun Y hY hYN => by
        by_contra h0
        obtain ⟨x, hxY, hxX⟩ := Finset.not_disjoint_iff.1 hY
        exact hYN fun y hy => Finset.mem_biUnion.2
          ⟨x, hxX, (G.mem_ball _ _ _).2 (hR Y h0 x hxY y hy)⟩) a
    have hlim : HasCommutator ι Φ (ι X a) c := tendsto_const_nhds.congr'
      ((eventually_ge_atTop _).mono fun Λ hΛ => (hc Λ hΛ).symm)
    refine ⟨c, hlim, ?_⟩
    have h0 := h _ _ (hasDerivAt_bulkGroup hR x₀ hM hτ hlim)
    rwa [mul_smul_comm, map_smul, smul_eq_mul, ← mul_assoc, neg_mul, I_mul_I, neg_neg,
      one_mul] at h0

/-- **The gap is a gap of the spectrum.** For bounded terms of finite range let `T` be the bulk
Hamiltonian of a ground state, the generator of the unitary group with `U t (π a Ω) = π (τ t a) Ω`.
The state is a gapped ground state with the gap `γ` exactly when it is the only ground state, `γ` is
positive and the spectrum of `T` lies in `{0} ∪ [γ, ∞)`: for every other number `z` the operator
`T - z` maps its domain bijectively onto the space. -/
theorem isGappedGroundState_iff_spectrum (hω : IsGroundState ι Φ ω) (hπ : π.IsGNSTriple ω Ω)
    {U : ℝ → H →L[ℂ] H} (hU : UnitaryGroup U) (hcov : ∀ t a, U t (π a Ω) = π (τ t a) Ω) {γ : ℝ} :
    IsGappedGroundState ι Φ ω γ ↔ (∀ φ, IsGroundState ι Φ φ → φ = ω) ∧ 0 < γ ∧
      ∀ z : ℂ, z ≠ 0 → (∀ r : ℝ, γ ≤ r → z ≠ r) →
        Function.Bijective fun x : (UnitaryGroup.generator U).domain =>
          UnitaryGroup.generator U x - z • (x : H) := by
  have hcore : ∀ v w, HasDerivAt (fun t => U t v) (I • w) 0 →
      (v, w) ∈ closure {q : H × H | ∃ (X : Finset V) (a : VolumeOp d X) (c : A),
        HasCommutator ι Φ (ι X a) c ∧ (π (ι X a) Ω, π c Ω) = q} := by
    obtain ⟨W, -, hW, hcore⟩ := exists_bulkGroup hR x₀ hM hτ hω hπ
    rwa [show U = W from funext fun t => DFunLike.coe_injective (hπ.denseRange.equalizer
      (U t).continuous (W t).continuous (funext fun a => (hcov t a).trans (hW t a).symm))]
  have hnn : ∀ x y, HasDerivAt (fun t => U t x) (I • y) 0 → 0 ≤ (⟪x, y⟫_ℂ).re := fun x y h => by
    refine closure_minimal (t := {q : H × H | 0 ≤ (⟪q.1, q.2⟫_ℂ).re}) ?_
      (isClosed_le (by fun_prop) (by fun_prop)) (hcore _ _ h)
    rintro _ ⟨X, a, c, hc, rfl⟩
    obtain ⟨b, hb, h0⟩ := hω.nonneg X a
    obtain rfl := tendsto_nhds_unique hb hc
    show 0 ≤ (⟪π (ι X a) Ω, π b Ω⟫_ℂ).re
    rw [hπ.inner_apply_apply]
    exact (Complex.nonneg_iff.1 h0).1
  constructor
  · refine fun h => ⟨h.unique, h.pos, fun z h0 hz => bijective_generator_sub hU h.pos.le hnn
      (fun x y hxy => ?_) h0 hz⟩
    refine closure_minimal (t := {q : H × H | γ * (⟪q.1, q.2⟫_ℂ).re ≤ ‖q.2‖ ^ 2}) ?_
      (isClosed_le (by fun_prop) (by fun_prop)) (hcore _ _ hxy)
    rintro _ ⟨X, a, c, hc, rfl⟩
    show γ * (⟪π (ι X a) Ω, π c Ω⟫_ℂ).re ≤ ‖π c Ω‖ ^ 2
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hπ.inner_apply_apply, hπ.inner_apply_apply]
    exact h.hasBulkGap.mul_re_le X a c hc
  · rintro ⟨hu, hγ, hb⟩
    refine isGappedGroundState_of_unique hR x₀ hM hτ ⟨hω, hγ, fun X a c hc => ?_⟩ hu
    have hd : HasDerivAt (fun t => U t (π (ι X a) Ω)) (I • π c Ω) 0 := by
      simp only [hcov]
      refine (hasDerivAt_apply_vector (hasDerivAt_bulkGroup hR x₀ hM hτ hc)).congr_deriv ?_
      rw [map_smul, smul_apply]
    have h := mul_re_inner_le_of_bijective hU hγ hnn hb hd
    rwa [← inner_self_eq_norm_sq (𝕜 := ℂ), hπ.inner_apply_apply, hπ.inner_apply_apply] at h

end Range

end Checks.Quantum
