/-
Ground states of a one-parameter group of automorphisms and their bulk Hamiltonians.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.PureState
import Canon.Lemmas.Analysis.UnitaryGroup.InvariantCore
import Canon.Lemmas.FurtherTheory.StateInequalities
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# The bulk Hamiltonian of a ground state

Let `τ` be a strongly continuous one-parameter group of automorphisms of a C*-algebra with the
generator `δ`, and let `φ` be a state with `-i φ (a* δ a) ≥ 0` on the whole domain of `δ`.  Then `φ`
is invariant, in every GNS triple of `φ` the group is implemented by a unitary group, and the
generator of that group is positive.

* `ComparisonTheorems.BulkGap.dense_differentiableAt`: the generator `δ` is densely defined.
* `ComparisonTheorems.BulkGap.apply_eq_of_ground`: ground states are invariant.
* `ComparisonTheorems.BulkGap.exists_unitaryGroup_of_invariant`: the unitary group of an invariant state.
* `ComparisonTheorems.BulkGap.mem_closure_graph`: the vectors `π a Ω` with `a` in the domain of `δ` are a
  core of the generator of this group.
* `ComparisonTheorems.BulkGap.existsUnique_generator`: the bulk Hamiltonian.
-/

open Complex Filter Topology
open scoped InnerProductSpace ComplexOrder

namespace ComparisonTheorems.BulkGap

variable {A : Type*} [CStarAlgebra A] {τ : ℝ → (A ≃⋆ₐ[ℂ] A)}

/-- An automorphism of a C*-algebra as a continuous real-linear map. -/
private noncomputable def autCLM (e : A ≃⋆ₐ[ℂ] A) : A →L[ℝ] A :=
  (⟨(e : A →ₗ[ℂ] A), (StarAlgEquiv.isometry e).continuous⟩ : A →L[ℂ] A).restrictScalars ℝ

section Dynamics

variable (hadd : ∀ (s t : ℝ) (a : A), τ (s + t) a = τ s (τ t a))
include hadd

/-- A one-parameter group of automorphisms starts at the identity. -/
theorem apply_zero_eq (a : A) : τ 0 a = a :=
  EquivLike.injective (τ 0) (by rw [← hadd, add_zero])

/-- An element differentiable along the group at `0` is differentiable at every time. -/
theorem hasDerivAt_apply {a b : A} (h : HasDerivAt (fun t => τ t a) b 0) (s : ℝ) :
    HasDerivAt (fun t => τ t a) (τ s b) s := by
  rw [← sub_self s] at h
  refine ((autCLM (τ s)).hasFDerivAt.comp_hasDerivAt s
    (h.comp_sub_const s s)).congr_of_eventuallyEq (.of_forall fun t => ?_)
  show τ t a = τ s (τ (t - s) a)
  rw [← hadd, add_sub_cancel]

/-- The group moves an element differentiable along it to such an element. -/
theorem hasDerivAt_apply_apply {a b : A} (h : HasDerivAt (fun t => τ t a) b 0) (s : ℝ) :
    HasDerivAt (fun t => τ t (τ s a)) (τ s b) 0 := by
  have h1 := (show HasDerivAt (fun t => τ t a) (τ s b) (0 + s) by
    rw [zero_add]; exact hasDerivAt_apply hadd h s).comp_add_const 0 s
  simpa only [hadd] using h1

variable (hc : ∀ a : A, Continuous fun t => τ t a)
include hc

/-- The elements differentiable along the group are dense. -/
theorem dense_differentiableAt : Dense {a : A | DifferentiableAt ℝ (fun t => τ t a) 0} := by
  intro a
  have hi : ∀ u v : ℝ, IntervalIntegrable (fun s => τ s a) MeasureTheory.volume u v := fun u v =>
    (hc a).intervalIntegrable u v
  have hF : ∀ r, HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, τ s a) (τ r a) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (hi 0 r) ((hc a).stronglyMeasurableAtFilter _ _)
      (hc a).continuousAt
  have hlim : Tendsto (fun t : ℝ => t⁻¹ • ∫ s in (0 : ℝ)..t, τ s a) (𝓝[≠] 0) (𝓝 a) := by
    have h := hasDerivAt_iff_tendsto_slope.1 (hF 0)
    rw [apply_zero_eq hadd] at h
    refine h.congr fun t => ?_
    rw [slope_def_module, intervalIntegral.integral_same, sub_zero, sub_zero]
  refine mem_closure_of_tendsto hlim (.of_forall fun r => ?_)
  have hmove : ∀ t : ℝ, τ t (r⁻¹ • ∫ s in (0 : ℝ)..r, τ s a) =
      r⁻¹ • ((∫ s in (0 : ℝ)..t + r, τ s a) - ∫ s in (0 : ℝ)..t, τ s a) := fun t => by
    show autCLM (τ t) (r⁻¹ • ∫ s in (0 : ℝ)..r, τ s a) = _
    rw [map_smul, ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hi 0 r),
      intervalIntegral.integral_interval_sub_left (hi 0 _) (hi 0 _)]
    congr 1
    show ∫ s in (0 : ℝ)..r, τ t (τ s a) = _
    simp only [← hadd]
    rw [intervalIntegral.integral_comp_add_left (fun s => τ s a) t, add_zero]
  show DifferentiableAt ℝ (fun t => τ t (r⁻¹ • ∫ s in (0 : ℝ)..r, τ s a)) 0
  simp only [hmove]
  exact ((((hF (0 + r)).comp_add_const 0 r).sub (hF 0)).const_smul r⁻¹).differentiableAt

variable {φ : A →ₗ[ℂ] ℂ} (hφ : CStarAlgebra.IsState φ)
  (hnn : ∀ a b : A, HasDerivAt (fun t => τ t a) b 0 → 0 ≤ -I * φ (star a * b))
include hφ hnn

/-- **Ground states are invariant.** A state with `-i φ (a* δ a) ≥ 0` on the domain of the generator
`δ` is invariant under the group. -/
theorem apply_eq_of_ground (t : ℝ) (a : A) : φ (τ t a) = φ a := by
  let f : A →L[ℂ] ℂ := φ.mkContinuous 1 fun a => (one_mul ‖a‖).symm ▸ hφ.norm_apply_le a
  have hzero : ∀ a b : A, HasDerivAt (fun t => τ t a) b 0 → φ b = 0 := fun a b h => by
    have h0 : -I * φ b = 0 := FurtherTheory.eq_zero_of_forall_nonneg (x := -I * φ (star a * b))
      fun c => by
        have h1 := hnn (a + c • 1) b (by
          simpa only [map_add, map_smul, map_one] using h.add_const (c • (1 : A)))
        rwa [star_add, star_smul, star_one, add_mul, smul_mul_assoc, one_mul, map_add, map_smul,
          mul_add, smul_eq_mul, mul_left_comm] at h1
    exact (mul_eq_zero.1 h0).resolve_left (neg_ne_zero.2 I_ne_zero)
  have hcl : IsClosed {a : A | f (τ t a) = f a} :=
    isClosed_eq (f.continuous.comp (StarAlgEquiv.isometry (τ t)).continuous) f.continuous
  refine hcl.closure_subset_iff.2 (fun b (hb : DifferentiableAt ℝ (fun t => τ t b) 0) => ?_)
    (dense_differentiableAt hadd hc a)
  have hd : ∀ s, HasDerivAt (fun t => f (τ t b)) 0 s := fun s => by
    refine ((f.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_apply hadd hb.hasDerivAt s)).congr_deriv ?_
    exact hzero _ _ (hasDerivAt_apply_apply hadd hb.hasDerivAt s)
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  rwa [apply_zero_eq hadd] at h

end Dynamics

section Representation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H} {φ : A →ₗ[ℂ] ℂ} {U : ℝ → H →L[ℂ] H}

/-- The vector `π a Ω` depends continuously on `a`. -/
private noncomputable def orbitCLM (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H) : A →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun a => π a Ω
      map_add' := fun a b => by rw [map_add, add_apply]
      map_smul' := fun z a => by rw [map_smul, smul_apply, RingHom.id_apply] } ‖Ω‖ fun a => by
    rw [mul_comm]
    exact ((π a).le_opNorm Ω).trans
      (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le π a) (norm_nonneg Ω))

/-- **The unitary group of an invariant state.** In every GNS triple `(H, π, Ω)` of an invariant
functional a unitary group has `U t (π a Ω) = π (τ t a) Ω`. -/
theorem exists_unitaryGroup_of_invariant (hadd : ∀ (s t : ℝ) (a : A), τ (s + t) a = τ s (τ t a))
    (hc : ∀ a : A, Continuous fun t => τ t a) (hinv : ∀ t a, φ (τ t a) = φ a)
    (hπ : π.IsGNSTriple φ Ω) :
    ∃ U : ℝ → H →L[ℂ] H, UnitaryGroup U ∧ ∀ t a, U t (π a Ω) = π (τ t a) Ω := by
  have hπt : ∀ t, (π.comp (τ t : A →⋆ₐ[ℂ] A)).IsGNSTriple φ Ω := fun t =>
    ⟨fun b => (hπ.inner_apply (τ t b)).trans (hinv t b),
      hπ.denseRange.comp (EquivLike.surjective (τ t)).denseRange (orbitCLM π Ω).continuous⟩
  choose e heΩ he using fun t => hπ.exists_unitary (hπt t)
  have hcov : ∀ t a, e t (π a Ω) = π (τ t a) Ω := fun t a => by rw [he, heΩ]; rfl
  refine ⟨fun t => (e t : H →L[ℂ] H),
    ⟨?_, fun s t => ?_, fun t => (e t).norm_map, fun x => ?_⟩, hcov⟩
  · refine DFunLike.coe_injective (hπ.denseRange.equalizer (e 0).continuous continuous_id ?_)
    funext a
    show e 0 (π a Ω) = π a Ω
    rw [hcov, apply_zero_eq hadd]
  · refine DFunLike.coe_injective (hπ.denseRange.equalizer (e (s + t)).continuous
      ((e s).continuous.comp (e t).continuous) ?_)
    funext a
    show e (s + t) (π a Ω) = e s (e t (π a Ω))
    rw [hcov, hcov, hcov, hadd]
  · refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
    obtain ⟨a, ha⟩ := hπ.denseRange.exists_dist_lt x hε
    refine ⟨fun t => e t (π a Ω), ?_, fun t => hεu ?_⟩
    · simp only [hcov]
      exact (orbitCLM π Ω).continuous.comp (hc a)
    · show dist (e t x) (e t (π a Ω)) < ε
      rwa [(e t).dist_map]

/-- Where the group is differentiable at `a`, its unitary group is differentiable at `π a Ω`. -/
theorem hasDerivAt_unitaryGroup (hcov : ∀ t a, U t (π a Ω) = π (τ t a) Ω) {a b : A}
    (h : HasDerivAt (fun t => τ t a) b 0) : HasDerivAt (fun t => U t (π a Ω)) (π b Ω) 0 := by
  simp only [hcov]
  exact ((orbitCLM π Ω).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h

/-- **The vectors of the domain of the generator are a core.** The graph of the generator of the
unitary group is the closure of the pairs `(π a Ω, π b Ω)` with `δ a = i b`. -/
theorem mem_closure_graph (hadd : ∀ (s t : ℝ) (a : A), τ (s + t) a = τ s (τ t a))
    (hc : ∀ a : A, Continuous fun t => τ t a) (hπ : DenseRange fun a => π a Ω)
    (hU : UnitaryGroup U) (hcov : ∀ t a, U t (π a Ω) = π (τ t a) Ω) {v w : H}
    (h : HasDerivAt (fun t => U t v) (I • w) 0) :
    (v, w) ∈ closure {q : H × H | ∃ a b : A,
      HasDerivAt (fun t => τ t a) (I • b) 0 ∧ (π a Ω, π b Ω) = q} := by
  let S : Submodule ℂ H :=
    { carrier := {v | ∃ a b : A, HasDerivAt (fun t => τ t a) b 0 ∧ π a Ω = v}
      zero_mem' := ⟨0, 0, by simpa only [map_zero] using hasDerivAt_const (0 : ℝ) (0 : A), by
        rw [map_zero, zero_apply]⟩
      add_mem' := by
        rintro _ _ ⟨a, b, h, rfl⟩ ⟨a', b', h', rfl⟩
        exact ⟨a + a', b + b', by simpa only [map_add] using h.fun_add h', by
          rw [map_add, add_apply]⟩
      smul_mem' := by
        rintro c _ ⟨a, b, h, rfl⟩
        exact ⟨c • a, c • b, by simpa only [map_smul] using h.fun_const_smul c, by
          rw [map_smul, smul_apply]⟩ }
  set T := (UnitaryGroup.generator U).domRestrict S
  have hle : ∀ x : T.domain, HasDerivAt (fun t => U t (x : H)) (I • T x) 0 := fun x =>
    UnitaryGroup.hasDerivAt_generator (U := U) ⟨x, x.2.2⟩
  have hD : Dense (S : Set H) := by
    refine (hπ.dense_image (orbitCLM π Ω).continuous (dense_differentiableAt hadd hc)).mono ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, _, ha.hasDerivAt, rfl⟩
  have hsub : (S : Set H) ⊆ T.domain := by
    rintro _ ⟨a, b, h, rfl⟩
    exact ⟨⟨a, b, h, rfl⟩, (hasDerivAt_unitaryGroup hcov h).differentiableAt⟩
  obtain ⟨hclos, heq⟩ := hU.closure_eq_generator_of_invariant hle hD hsub (by
    rintro t _ ⟨a, b, h, rfl⟩
    exact ⟨τ t a, τ t b, hasDerivAt_apply_apply hadd h t, (hcov t a).symm⟩)
  have hmem := (UnitaryGroup.mem_graph_generator v w).2 h
  rw [← heq, ← hclos.graph_closure_eq_closure_graph] at hmem
  refine closure_mono ?_ hmem
  rintro ⟨x, y⟩ hxy
  obtain ⟨z, rfl, rfl⟩ := (LinearPMap.mem_graph_iff T).1 hxy
  obtain ⟨a, b, h, hz⟩ := z.2.1
  refine ⟨a, -I • b, ?_, Prod.ext hz ?_⟩
  · rwa [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]
  · refine smul_right_injective H I_ne_zero ?_
    have h1 := (hasDerivAt_unitaryGroup hcov h).unique (by rw [hz]; exact hle z)
    show I • π (-I • b) Ω = I • T z
    rw [← h1, map_smul, smul_apply, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]

/-- The generator of the unitary group of a ground state is positive. -/
theorem inner_nonneg_of_ground (hadd : ∀ (s t : ℝ) (a : A), τ (s + t) a = τ s (τ t a))
    (hc : ∀ a : A, Continuous fun t => τ t a)
    (hnn : ∀ a b : A, HasDerivAt (fun t => τ t a) b 0 → 0 ≤ -I * φ (star a * b))
    (hπ : π.IsGNSTriple φ Ω) (hU : UnitaryGroup U) (hcov : ∀ t a, U t (π a Ω) = π (τ t a) Ω)
    {v w : H} (h : HasDerivAt (fun t => U t v) (I • w) 0) : 0 ≤ ⟪v, w⟫_ℂ := by
  refine closure_minimal (t := {q : H × H | 0 ≤ ⟪q.1, q.2⟫_ℂ}) ?_
    (isClosed_le (by fun_prop) (by fun_prop)) (mem_closure_graph hadd hc hπ.denseRange hU hcov h)
  rintro _ ⟨a, b, hab, rfl⟩
  have h0 := hnn a _ hab
  rw [mul_smul_comm, map_smul, smul_eq_mul, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul] at h0
  show 0 ≤ ⟪π a Ω, π b Ω⟫_ℂ
  rwa [hπ.inner_apply_apply]

/-- A unitary group is determined by its values on the vectors `π a Ω`. -/
theorem unitaryGroup_unique (hπ : DenseRange fun a => π a Ω) {W : ℝ → H →L[ℂ] H}
    (hU : ∀ t a, U t (π a Ω) = π (τ t a) Ω) (hW : ∀ t a, W t (π a Ω) = π (τ t a) Ω) : U = W :=
  funext fun t => DFunLike.coe_injective (hπ.equalizer (U t).continuous (W t).continuous
    (funext fun a => (hU t a).trans (hW t a).symm))

/-- **The bulk Hamiltonian.** Let `φ` be a state with `-i φ (a* δ a) ≥ 0` on the domain of the
generator `δ` of the group.  On the space of a GNS triple of `φ` exactly one positive self-adjoint
operator `T` has `exp (i t T) (π a Ω) = π (τ t a) Ω`. -/
theorem existsUnique_generator (hadd : ∀ (s t : ℝ) (a : A), τ (s + t) a = τ s (τ t a))
    (hc : ∀ a : A, Continuous fun t => τ t a) (hφ : CStarAlgebra.IsState φ)
    (hnn : ∀ a b : A, HasDerivAt (fun t => τ t a) b 0 → 0 ≤ -I * φ (star a * b))
    (hπ : π.IsGNSTriple φ Ω) :
    ∃! T : H →ₗ.[ℂ] H, IsSelfAdjoint T ∧ (∀ x : T.domain, 0 ≤ ⟪(x : H), T x⟫_ℂ) ∧
      ∃ U : ℝ → H →L[ℂ] H, UnitaryGroup U ∧ UnitaryGroup.generator U = T ∧
        ∀ t a, U t (π a Ω) = π (τ t a) Ω := by
  obtain ⟨U, hU, hcov⟩ := exists_unitaryGroup_of_invariant hadd hc
    (apply_eq_of_ground hadd hc hφ hnn) hπ
  refine ⟨UnitaryGroup.generator U, ⟨hU.isSelfAdjoint_generator', fun x =>
    inner_nonneg_of_ground hadd hc hnn hπ hU hcov (UnitaryGroup.hasDerivAt_generator x),
    U, hU, rfl, hcov⟩, ?_⟩
  rintro _ ⟨-, -, W, hW, rfl, hcov'⟩
  rw [unitaryGroup_unique hπ.denseRange hcov' hcov]

end Representation

end ComparisonTheorems.BulkGap
