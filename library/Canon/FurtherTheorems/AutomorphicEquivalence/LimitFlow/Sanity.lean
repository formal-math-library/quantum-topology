/-
Tests for the infinite-volume spectral flow and for the flow of a time-dependent interaction.
-/
import Canon.Lemmas.FurtherTheorems.SpectralFlow.TurningQubit
import Canon.Lemmas.FurtherTheorems.SpectralFlow.WeightFlow
import Canon.FurtherTheorems.AutomorphicEquivalence.LimitFlow
import Canon.Quantum.Lattice.SpectralFlow.Sanity

/-!
# Tests for the infinite-volume spectral flow

* The flow exists for the paths of interactions of the source, and an interaction generates it.  On
  `[0, 1]` the path of interactions and the volumes determine it, and so does the interaction that
  generates it.
* The flows of the volumes converge on the whole quasi-local algebra.  So the limit flow is strongly
  continuous, and along a gap it carries the limit states at `s` to those at `0`.
* When there are finitely many sites, the limit flow is the spectral flow of all of them.
* A path that does not move has the identity as its limit flow, and the interaction without terms
  generates the identity.
* A qubit in a turning field, at one site of any lattice: the limit flow turns its observables, so
  it is not the identity, and the flip of the qubit generates it.
-/

namespace FurtherTheorems.AutomorphicEquivalence.LimitFlowSanity

open Filter Set Topology
open Quantum.Lattice Quantum.Lattice.TwoSiteResponse Quantum.SpectralFlow
open FurtherTheorems.SpectralFlow StandardForms.SpectralFlow

section General

variable {Γ : Type*} [DecidableEq Γ] {d : Γ → ℕ} {A : Type*} [CStarAlgebra A] {γ : ℝ} {w : ℝ → ℝ}
  {ι : ∀ X : Finset Γ, VolumeOp d X →⋆ₐ[ℂ] A} {Φ Ψ : ℝ → ∀ X : Finset Γ, VolumeOp d X}
  {Λ : ℕ → Finset Γ} {α β : ℝ → A ≃⋆ₐ[ℂ] A}

/-- Automorphisms of the quasi-local algebra with the same values on local observables agree. -/
theorem eq_of_forall_apply_eq (hι : IsQuasiLocalAlgebra d ι) {φ ψ : A ≃⋆ₐ[ℂ] A}
    (h : ∀ (X : Finset Γ) (a : VolumeOp d X), φ (ι X a) = ψ (ι X a)) : φ = ψ := by
  refine StarAlgEquiv.ext fun a => congrFun (Continuous.ext_on hι.dense ?_ ?_ ?_) a
  · exact (StarAlgEquiv.isometry φ).continuous
  · exact (StarAlgEquiv.isometry ψ).continuous
  · rintro _ ⟨_, ⟨X, rfl⟩, a, rfl⟩
    exact h X a

/-- **Uniqueness** of the limit flow on the interval. -/
theorem eqOn_of_isLimitFlow (hα : IsLimitFlow γ w ι Φ Λ α) (hβ : IsLimitFlow γ w ι Φ Λ β) :
    EqOn α β (Icc 0 1) := fun _ hs =>
  eq_of_forall_apply_eq hα.isQuasiLocalAlgebra fun X a => tendsto_nhds_unique
    ((hα.tendstoUniformlyOn X a).tendsto_at hs) ((hβ.tendstoUniformlyOn X a).tendsto_at hs)

/-- The spectral flow does not increase distances. -/
theorem norm_flow_sub_le (W : ℝ → ℝ) (H : ℝ → A) (s t : ℝ) (a b : A) :
    ‖flow W H s t a - flow W H s t b‖ ≤ ‖a - b‖ := by
  rw [flow, flow]
  split_ifs with h
  · have hU := h.2.choose_spec.mem_unitary t h.1
    rw [← sub_mul, ← mul_sub, CStarRing.norm_mul_mem_unitary _ hU,
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hU)]
  · rfl

/-- The flows of the volumes converge on the whole quasi-local algebra. -/
theorem tendstoUniformlyOn_of_isLimitFlow (h : IsLimitFlow γ w ι Φ Λ α) (a : A) :
    TendstoUniformlyOn (fun n s => flow (Quantum.SpectralFlow.filter w)
      (fun r => ι (Λ n) (volumeHamiltonian (Φ r) (Λ n))) 0 s a) (fun s => α s a) atTop
      (Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨_, hb, hX⟩ := Metric.dense_iff.1 h.isQuasiLocalAlgebra.dense a (ε / 3) (by positivity)
  obtain ⟨X, b, rfl⟩ := mem_iUnion.1 hX
  rw [Metric.mem_ball'] at hb
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (h.tendstoUniformlyOn X b) (ε / 3)
    (by positivity)] with n hn s hs
  have h1 : dist (α s a) (α s (ι X b)) = dist a (ι X b) := (StarAlgEquiv.isometry (α s)).dist_eq _ _
  have h2 := norm_flow_sub_le (Quantum.SpectralFlow.filter w)
    (fun r => ι (Λ n) (volumeHamiltonian (Φ r) (Λ n))) 0 s (ι X b) a
  rw [← dist_eq_norm, ← dist_eq_norm, dist_comm (ι X b)] at h2
  linarith [hn s hs, dist_triangle4 (α s a) (α s (ι X b)) (flow (Quantum.SpectralFlow.filter w)
    (fun r => ι (Λ n) (volumeHamiltonian (Φ r) (Λ n))) 0 s (ι X b)) (flow
      (Quantum.SpectralFlow.filter w) (fun r => ι (Λ n) (volumeHamiltonian (Φ r) (Λ n))) 0 s a)]

/-- The spectral flow of an element is continuous. -/
theorem continuousOn_flow (W : ℝ → ℝ) (H : ℝ → A) (a : A) :
    ContinuousOn (fun s => flow W H 0 s a) (Icc 0 1) := by
  by_cases h : ∃ U, IsPropagator (fun r => -generator W (H r) (derivWithin H (Icc 0 1) r)) 0 U
  · obtain ⟨U, hU⟩ := h
    have hc : ContinuousOn U (Icc 0 1) := fun s hs => (hU.hasDerivWithinAt s hs).continuousWithinAt
    exact ((hc.star.mul continuousOn_const).mul hc).congr fun s hs =>
      flow_eq_conj hU (fun _ _ => rfl) hs a
  · exact continuousOn_const.congr fun s _ => dif_neg fun h' => h h'.2

/-- The limit flow is strongly continuous. -/
theorem continuousOn_apply_of_isLimitFlow (h : IsLimitFlow γ w ι Φ Λ α) (a : A) :
    ContinuousOn (fun s => α s a) (Icc 0 1) :=
  (tendstoUniformlyOn_of_isLimitFlow h a).continuousOn
    (Eventually.frequently (.of_forall fun _ => continuousOn_flow _ _ a))

/-- **Along a gap the limit flow carries the limit states** at `s` to those at `0`: when the
energies of the volumes in `[l s, u s]` are separated by the gap `γ` from the others, the limits of
states of these energies at `s` are those at `0`, composed with `α s`. -/
theorem limitStates_eq_image_of_isLimitFlow (h : IsLimitFlow γ w ι Φ Λ α) (hγ : 0 < γ) {l u : ℝ → ℝ}
    (hl : ContinuousOn l (Icc 0 1)) (hu : ContinuousOn u (Icc 0 1))
    (hgap : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1,
      (spectrum ℝ (volumeHamiltonian (Φ s) (Λ n)) ∩ Icc (l s) (u s)).Nonempty ∧
      ∀ e ∈ spectrum ℝ (volumeHamiltonian (Φ s) (Λ n)),
        e ∈ Icc (l s) (u s) ∨ e ≤ l s - γ ∨ u s + γ ≤ e) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    limitStates h.isQuasiLocalAlgebra (Φ s) Λ (fun _ => Icc (l s) (u s)) =
      (fun ω : A →ₗ[ℂ] ℂ => ω ∘ₗ (α s).toAlgEquiv.toLinearMap) ''
        limitStates h.isQuasiLocalAlgebra (Φ 0) Λ (fun _ => Icc (l 0) (u 0)) :=
  limitStates_eq_image h.isQuasiLocalAlgebra h.isSelfAdjoint h.contDiffOn hl hu hγ hgap h.isWeight
    h.integrable_filter hs fun a => (tendstoUniformlyOn_of_isLimitFlow h a).tendsto_at hs

/-- When a volume contains all sites, the limit flow is the spectral flow of this volume. -/
theorem apply_eq_flow_of_forall_mem (h : IsLimitFlow γ w ι Φ Λ α) {m : ℕ} (hm : ∀ x, x ∈ Λ m)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (a : A) : α s a = flow (Quantum.SpectralFlow.filter w)
      (fun r => ι (Λ m) (volumeHamiltonian (Φ r) (Λ m))) 0 s a := by
  refine tendsto_nhds_unique ((tendstoUniformlyOn_of_isLimitFlow h a).tendsto_at hs)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [(h.monotone hn).antisymm fun x _ => hm x]

/-- A path of interactions that does not move has the identity as its limit flow. -/
theorem eq_refl_of_const {Φ : ∀ X : Finset Γ, VolumeOp d X}
    (h : IsLimitFlow γ w ι (fun _ => Φ) Λ α) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : α s = .refl ℂ A :=
  eq_of_forall_apply_eq h.isQuasiLocalAlgebra fun X a =>
    tendsto_nhds_unique ((h.tendstoUniformlyOn X a).tendsto_at hs) (by
      simp only [Quantum.SpectralFlow.Sanity.flow_const _ _ (left_mem_Icc.2 zero_le_one) hs]
      exact tendsto_const_nhds)

/-- **Uniqueness** of the automorphisms that an interaction generates. -/
theorem eqOn_of_isGeneratedBy (hα : IsGeneratedBy ι Ψ α) (hβ : IsGeneratedBy ι Ψ β) :
    EqOn α β (Icc 0 1) := by
  obtain ⟨U, hU, hαU⟩ := hα.exists_isPropagator
  obtain ⟨V, hV, hβV⟩ := hβ.exists_isPropagator
  refine fun s hs => eq_of_forall_apply_eq hα.isQuasiLocalAlgebra fun X a =>
    tendsto_nhds_unique ((hαU X a).tendsto_at hs) ?_
  simp only [fun Λ => (hU Λ).eqOn (hV Λ) hs]
  exact (hβV X a).tendsto_at hs

/-- The automorphisms that an interaction generates start at the identity. -/
theorem apply_zero_of_isGeneratedBy (h : IsGeneratedBy ι Ψ α) : α 0 = .refl ℂ A := by
  obtain ⟨U, hU, hα⟩ := h.exists_isPropagator
  refine eq_of_forall_apply_eq h.isQuasiLocalAlgebra fun X a =>
    tendsto_nhds_unique ((hα X a).tendsto_at (left_mem_Icc.2 zero_le_one)) ?_
  simp only [(hU _).apply_self, map_one, star_one, one_mul, mul_one]
  exact tendsto_const_nhds

/-- The interaction without terms generates the identity. -/
theorem isGeneratedBy_zero (hι : IsQuasiLocalAlgebra d ι) :
    IsGeneratedBy ι (fun _ _ => 0) fun _ => .refl ℂ A := by
  refine ⟨hι, fun s _ X => IsSelfAdjoint.zero (VolumeOp d X), fun X => continuousOn_const,
    fun _ _ => 1, fun Λ => ?_, fun X a => tendstoUniformlyOn_of_eventually (.of_forall ?_)⟩
  · have h : volumeHamiltonian (fun X : Finset Γ => (0 : VolumeOp d X)) Λ = 0 :=
      Finset.sum_eq_zero fun X _ => by rw [← includeHom_apply, map_zero]
    simp only [h, neg_zero]
    exact (Quantum.SpectralFlow.Sanity.isPropagator_zero_iff 1).2 rfl
  · exact fun Λ s _ => by simp

end General

section Existence

variable {Γ : Type*} [MetricSpace Γ] [DecidableEq Γ] {F : ℝ → ℝ} {d : Γ → ℕ} {A : Type*}
  [CStarAlgebra A] {ι : ∀ X : Finset Γ, VolumeOp d X →⋆ₐ[ℂ] A}
  {Φ : ℝ → ∀ X : Finset Γ, VolumeOp d X} {w : ℝ → ℝ} {C γ δ : ℝ}

/-- **Existence.**  On a set of sites of polynomial growth, a path of interactions with exponential
decay has a limit flow for every weight of the source's decay, and an interaction generates it. -/
theorem exists_isLimitFlow
    (hball : ∃ κ ν : ℝ, ∀ (x : Γ) (r : ℝ) (S : Finset Γ), 1 ≤ r → (∀ y ∈ S, dist x y ≤ r) →
      (S.card : ℝ) ≤ κ * r ^ ν)
    (hF : IsDecayFunction Γ F C)
    (hFgrowth : ∃ C : ℝ, ∀ r, 1 < r → Real.exp (-δ * r / Real.log r ^ 2) ≤ C * F r)
    (hι : IsQuasiLocalAlgebra d ι) (hsa : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Φ s X))
    (hdiff : ∀ X, ContDiffOn ℝ 1 (fun s => Φ s X) (Icc 0 1))
    (hnorm : ∃ a > 0, interactionNorm (fun r => Real.exp (-a * r) * F r) (Icc (0 : ℝ) 1) Φ < ⊤ ∧
      interactionNorm (fun r => Real.exp (-a * r) * F r) (Icc (0 : ℝ) 1)
        (fun s X => (X.card : ℂ) • derivWithin (fun r => Φ r X) (Icc 0 1) s) < ⊤)
    (hγ : 0 < γ) (hw : IsWeight γ w) (hdec : ∃ K T, ∀ t, T ≤ |t| →
      |w t| ≤ K * |t| * Real.exp (-(2 / 7) * (γ * |t|) / Real.log (γ * |t|) ^ 2))
    {Λ : ℕ → Finset Γ} (hΛ : Monotone Λ) (hΛ' : ∀ x, ∃ n, x ∈ Λ n) :
    ∃ (α : ℝ → A ≃⋆ₐ[ℂ] A) (Ψ : ℝ → ∀ X : Finset Γ, VolumeOp d X),
      IsLimitFlow γ w ι Φ Λ α ∧ IsGeneratedBy ι Ψ α := by
  obtain ⟨hi, Ψ, hΨ, hΨc, -, hlim⟩ :=
    exists_weightFlow hball hF hFgrowth hι hsa hdiff hnorm hγ hw.integrable hdec
  obtain ⟨α, hα, U, hU, hαU⟩ := hlim Λ (tendsto_atTop_finset_of_monotone hΛ hΛ')
  exact ⟨α, Ψ, ⟨hι, hw, hi, hsa, hdiff, hΛ, hΛ', fun X a => hα (ι X a)⟩,
    ⟨hι, fun s _ => hΨ s, fun X => (hΨc X).continuousOn, U, hU, fun X a => hαU (ι X a)⟩⟩

end Existence

section Qubit

variable {Γ : Type} [DecidableEq Γ] {A : Type*} [CStarAlgebra A] {w : ℝ → ℝ}
  {ι : ∀ X : Finset Γ, VolumeOp (Qubits Γ) X →⋆ₐ[ℂ] A} {Λ : ℕ → Finset Γ}

/-- **A qubit in a turning field.**  At one site of a lattice of qubits the field turns, and nothing
else happens.  The limit flow for a weight at the gap `1` turns the observables of that qubit. -/
theorem isLimitFlow_turning (hι : IsQuasiLocalAlgebra (Qubits Γ) ι) (hw : IsWeight 1 w)
    (hi : MeasureTheory.Integrable (Quantum.SpectralFlow.filter w)) (hΛ : Monotone Λ)
    (hΛ' : ∀ x, ∃ n, x ∈ Λ n) (x : Γ) : IsLimitFlow 1 w ι (turningField x) Λ (turning ι x) := by
  refine ⟨hι, hw, hi, fun s _ => isSelfAdjoint_turningField x s, fun X =>
    (contDiff_turningField x X).contDiffOn, hΛ, hΛ', fun X a => tendstoUniformlyOn_of_eventually ?_⟩
  obtain ⟨m, hm⟩ := hΛ' x
  filter_upwards [eventually_ge_atTop m] with n hn s hs
  simp only [turningField, apply_volumeHamiltonian_oneSite hι _ (hΛ hn hm), turning,
    Unitary.conjStarAlgAut_star_apply]
  exact flow_turning ((ι {x}).comp (siteHom x)) hw hi hs _

/-- The flip of the qubit generates the turning flow. -/
theorem isGeneratedBy_turning (hι : IsQuasiLocalAlgebra (Qubits Γ) ι) (x : Γ) :
    IsGeneratedBy ι (fun _ => oneSite x (siteHom x flipMatrix)) (turning ι x) := by
  refine ⟨hι, fun s _ => isSelfAdjoint_oneSite ?_, fun X => continuousOn_const, fun Λ s =>
    if h : {x} ⊆ Λ then includeHom h (siteHom x (turningUnitary s)) else 1, fun Λ => ?_,
    fun X a => tendstoUniformlyOn_of_eventually ?_⟩
  · rw [isSelfAdjoint_iff, ← map_star, star_flipMatrix]
  · by_cases h : {x} ⊆ Λ
    · simp only [dif_pos h]
      refine (isPropagator_turning ((includeHom h).comp (siteHom x))).congr fun s _ =>
        congrArg Neg.neg (hι.injective Λ ?_)
      rw [apply_volumeHamiltonian_oneSite hι _ (Finset.singleton_subset_iff.1 h)]
      exact ((congrArg (ι Λ) (includeHom_apply h _)).trans (hι.apply_includeOp h _)).symm
    · simp only [dif_neg h, volumeHamiltonian_oneSite _ (mt Finset.singleton_subset_iff.2 h),
        neg_zero]
      exact (Quantum.SpectralFlow.Sanity.isPropagator_zero_iff 1).2 rfl
  · filter_upwards [eventually_ge_atTop {x}] with Λ h s hs
    simp only [dif_pos (h), includeHom_apply, hι.apply_includeOp, turning,
      Unitary.conjStarAlgAut_star_apply]

/-- The turning flow is the only limit flow of the field, along any volumes. -/
theorem eqOn_turning_of_isLimitFlow {x : Γ} {α : ℝ → A ≃⋆ₐ[ℂ] A}
    (h : IsLimitFlow 1 w ι (turningField x) Λ α) : EqOn α (turning ι x) (Icc 0 1) :=
  eqOn_of_isLimitFlow h (isLimitFlow_turning h.isQuasiLocalAlgebra h.isWeight h.integrable_filter
    h.monotone h.exists_mem x)

/-- The identity is not the limit flow of the field. -/
theorem not_isLimitFlow_refl (x : Γ) :
    ¬ IsLimitFlow 1 w ι (turningField x) Λ fun _ => .refl ℂ A := fun h =>
  turning_ne_refl h.isQuasiLocalAlgebra x ⟨zero_lt_one, le_rfl⟩
    (eqOn_turning_of_isLimitFlow h ⟨zero_le_one, le_rfl⟩).symm

/-- On the chain of qubits indexed by the integers there is such a flow. -/
theorem exists_isLimitFlow_chain : ∃ (A : Type) (_ : CStarAlgebra A)
    (ι : ∀ X : Finset ℤ, VolumeOp (Qubits ℤ) X →⋆ₐ[ℂ] A) (w : ℝ → ℝ),
    IsLimitFlow 1 w ι (turningField 0) (fun n => Finset.Icc (-n) n) (turning ι 0) := by
  obtain ⟨A, _, ι, hι⟩ := exists_isQuasiLocalAlgebra (fun _ : ℤ => 2) fun _ => one_le_two
  obtain ⟨w, hw, -, -, hi⟩ := Quantum.SpectralFlow.Sanity.exists_isWeight_filter one_pos
  refine ⟨A, _, ι, w, isLimitFlow_turning hι hw hi ?_ ?_ 0⟩
  · exact fun m n h => Finset.Icc_subset_Icc (by simpa using h) (by simpa using h)
  · exact fun x => ⟨x.natAbs, by rw [Finset.mem_Icc]; omega⟩

/-- The interaction without terms does not generate the turning flow. -/
theorem not_isGeneratedBy_turning (x : Γ) : ¬ IsGeneratedBy ι (fun _ _ => 0) (turning ι x) :=
  fun h => turning_ne_refl h.isQuasiLocalAlgebra x ⟨zero_lt_one, le_rfl⟩
    (eqOn_of_isGeneratedBy h (isGeneratedBy_zero h.isQuasiLocalAlgebra) ⟨zero_le_one, le_rfl⟩)

end Qubit

end FurtherTheorems.AutomorphicEquivalence.LimitFlowSanity
