/-
The spectral flow of the operators of closed orbits.
-/
import Canon.Lemmas.Analysis.AxisCrossings
import Canon.Lemmas.EmbeddedContact.Ends.FixedVectors
import Canon.Lemmas.EmbeddedContact.Ends.FlowParameters
import Canon.Lemmas.EmbeddedContact.Ends.LoopOperator
import Canon.Lemmas.SpectralFlow.RegularFamily

/-!
# The spectral flow of the operators of closed orbits

The eigenvectors of the operator `-i d/dt - S` on loops for the eigenvalue `μ` are the fixed vectors
of the linear flow of `S + μ`.  The least and the greatest turns of this flow grow with `μ`, and the
eigenvalues are the numbers `μ` where one of them is an integer.  So the eigenvalues in an interval
are counted by the turns at its ends, and the spectral flow of a family of loops is the difference
of the Conley–Zehnder indices.

## Main results

* `EmbeddedContact.Ends.eigenCount_loopOperator`: the number of eigenvalues in an interval.
* `EmbeddedContact.Ends.isSpectralFlow_loopOperator`: the spectral flow.
-/

open Complex Filter Manifold3 Module Set SpectralFlow Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

/-- The number of eigenvalues in a finite set. -/
theorem SpectralFlow.eigenCount_coe_finset {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ.[ℝ] V) (E : Finset ℝ) (h : FiniteDimensional ℝ (spectralSubspace T E)) :
    eigenCount T E = ∑ μ ∈ E, finrank ℝ (eigenspace T μ) := by
  induction E using Finset.induction_on with
  | empty => rw [eigenCount, Finset.coe_empty, spectralSubspace, iSup_emptyset, finrank_bot,
      Finset.sum_empty]
  | insert μ E hμ ih =>
    have hf {s : Set ℝ} (hs : s ⊆ ↑(insert μ E)) : FiniteDimensional ℝ (spectralSubspace T s) :=
      Submodule.finiteDimensional_of_le (spectralSubspace_mono T hs)
    have h1 := hf (s := E) (Finset.coe_subset.2 (Finset.subset_insert μ E))
    have h2 := hf (s := {μ}) (by simp)
    have h3 : spectralSubspace T {μ} = eigenspace T μ := iSup_singleton
    rw [Finset.sum_insert hμ, ← ih h1, Finset.coe_insert, insert_eq,
      eigenCount_union T (disjoint_singleton_left.2 (by simpa using hμ)), eigenCount, h3]

namespace EmbeddedContact.Ends

variable {S : ℝ → ℂ →L[ℝ] ℂ}

theorem IsSymmetricLoop.add_smul_id (hS : IsSymmetricLoop S) (μ : ℝ) :
    IsSymmetricLoop fun t => S t + μ • ContinuousLinearMap.id ℝ ℂ where
  contDiff := hS.contDiff.add contDiff_const
  periodic t := by simp only [hS.periodic t]
  inner_apply t v w := by
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left, inner_add_right,
      hS.inner_apply t v w, real_inner_smul_left, real_inner_smul_right]

theorem continuous_add_smul_id (hS : IsSymmetricLoop S) :
    Continuous fun q : ℝ × ℝ => S q.2 + q.1 • ContinuousLinearMap.id ℝ ℂ :=
  (hS.contDiff.continuous.comp continuous_snd).add (continuous_fst.smul continuous_const)

section Eigenvectors

variable (hS : IsSymmetricLoop S) {μ : ℝ} {Φ : ℝ → ℂ →L[ℝ] ℂ}
  (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
  (hΦ : ∀ t, HasDerivAt Φ (I • (S t + μ • ContinuousLinearMap.id ℝ ℂ).comp (Φ t)) t)
include h0 hΦ

/-- **The eigenvectors** are the fixed vectors of the flow. -/
theorem finrank_eigenspace_loopOperator :
    finrank ℝ (eigenspace ((loopOperator hS).toPMap ⊤) μ) =
      finrank ℝ (LinearMap.eqLocus (Φ 1 : ℂ →ₗ[ℝ] ℂ) LinearMap.id) := by
  let ev : loops →ₗ[ℝ] ℂ := (LinearMap.proj 0).comp loops.subtype
  have hd (v : ℂ) (t : ℝ) : HasDerivAt (fun t => Φ t v) (I * (S t (Φ t v) + μ * Φ t v)) t :=
    (hasDerivAt_flow_apply hΦ v t).congr_deriv (by simp)
  have hinj : Function.Injective (ev.domRestrict (eigenspace ((loopOperator hS).toPMap ⊤) μ)) :=
    (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext <| Subtype.ext <|
      eq_zero_of_apply_eq_zero hS (hasDerivAt_eigenvector hS (mem_eigenspace_toPMap_iff.1 f.2)) hf
  have key : (eigenspace ((loopOperator hS).toPMap ⊤) μ).map ev =
      LinearMap.eqLocus (Φ 1 : ℂ →ₗ[ℝ] ℂ) LinearMap.id := by
    ext v
    constructor
    · rintro ⟨f, hf, rfl⟩
      have h1 := congrFun (eq_zero_of_apply_eq_zero (μ := μ) (t := 0) hS
        (x := fun t => (f : ℝ → ℂ) t - Φ t ((f : ℝ → ℂ) 0)) (fun t => ((hasDerivAt_eigenvector hS
          (mem_eigenspace_toPMap_iff.1 hf) t).fun_sub (hd _ t)).congr_deriv (by
            rw [map_sub]
            ring)) (by simp [h0])) 1
      have h2 := periodic_loop f 0
      rw [zero_add] at h2
      exact (sub_eq_zero.1 h1).symm.trans h2
    · intro hv
      have h1 (t : ℝ) : Φ (t + 1) v = Φ t v := by
        have h2 := flow_add_intCast (hS.add_smul_id μ) h0 hΦ t 1 v
        rw [Int.cast_one] at h2
        exact h2.trans (congrArg (Φ t) hv)
      have h2 : ContDiff ℝ ∞ fun t => Φ t v := contDiff_of_hasDerivAt_clm
        (M := fun t => I • (S t + μ • ContinuousLinearMap.id ℝ ℂ))
        ((hS.add_smul_id μ).contDiff.const_smul I) fun t => (hd v t).congr_deriv (by simp [mul_add])
      refine ⟨⟨fun t => Φ t v, h2, h1⟩, mem_eigenspace_toPMap_iff.2 (Subtype.ext (funext fun t =>
        ?_)), by simp [ev, h0]⟩
      rw [loopOperator_apply, (hd v t).deriv, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul,
        add_sub_cancel_left]
      rfl
  rw [← LinearMap.finrank_range_of_inj hinj, LinearMap.range_domRestrict, key]

end Eigenvectors

/-- **The kernel** consists of the fixed vectors of the flow. -/
theorem finrank_ker_loopOperator (hS : IsSymmetricLoop S) {Φ : ℝ → ℂ →L[ℝ] ℂ}
    (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ) (hΦ : ∀ t, HasDerivAt Φ (I • (S t).comp (Φ t)) t) :
    finrank ℝ (LinearMap.ker (loopOperator hS)) =
      finrank ℝ (LinearMap.eqLocus (Φ 1 : ℂ →ₗ[ℝ] ℂ) LinearMap.id) := by
  have h : LinearMap.ker (loopOperator hS) = eigenspace ((loopOperator hS).toPMap ⊤) 0 := by
    ext f
    rw [mem_eigenspace_toPMap_iff, zero_smul, LinearMap.mem_ker]
  rw [h, finrank_eigenspace_loopOperator hS h0 fun t => (hΦ t).congr_deriv (by ext1; simp)]

/-- The numbers at which an increasing continuous function is an integer. -/
private theorem exists_finset_integral {f : ℝ → ℝ} (hf : StrictMono f) (hc : Continuous f) {x y : ℝ}
    (hxy : x ≤ y) : ∃ P : Finset ℝ, (∀ μ, μ ∈ P ↔ μ ∈ Icc x y ∧ ∃ k : ℤ, f μ = k) ∧
      (P.card : ℤ) = ⌊f y⌋ - ⌈f x⌉ + 1 := by
  have h (k : ℤ) (hk : k ∈ Finset.Icc ⌈f x⌉ ⌊f y⌋) : ∃ μ ∈ Icc x y, f μ = k :=
    intermediate_value_Icc hxy hc.continuousOn ⟨Int.ceil_le.1 (Finset.mem_Icc.1 hk).1,
      Int.le_floor.1 (Finset.mem_Icc.1 hk).2⟩
  choose! g hg hgk using h
  refine ⟨(Finset.Icc ⌈f x⌉ ⌊f y⌋).image g, fun μ => ⟨fun hμ => ?_, fun ⟨hμ, k, hk⟩ => ?_⟩, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hμ
    exact ⟨hg k hk, k, hgk k hk⟩
  · have hk' : k ∈ Finset.Icc ⌈f x⌉ ⌊f y⌋ := Finset.mem_Icc.2
      ⟨Int.ceil_le.2 (hk ▸ hf.monotone hμ.1), Int.le_floor.2 (hk ▸ hf.monotone hμ.2)⟩
    exact Finset.mem_image.2 ⟨k, hk', hf.injective ((hgk k hk').trans hk.symm)⟩
  · rw [Finset.card_image_of_injOn fun k hk l hl hkl => by
      rw [← Int.cast_inj (α := ℝ), ← hgk k hk, ← hgk l hl, hkl], Int.card_Icc, Int.toNat_of_nonneg]
    · ring
    · have h1 := (Int.ceil_lt_add_one (f x)).trans_le
        (add_le_add_left (hf.monotone hxy) 1)
      have h2 := h1.trans (add_lt_add_left (Int.lt_floor_add_one (f y)) 1)
      have h3 : ⌈f x⌉ < ⌊f y⌋ + 1 + 1 := by exact_mod_cast h2
      lia

private theorem surjective_of_abs_sub_le {f : ℝ → ℝ} (hf : Continuous f) {K : ℝ}
    (h : ∀ μ, |f μ - μ / (2 * Real.pi)| ≤ K) : Function.Surjective f := by
  refine hf.surjective (tendsto_atTop_mono (f := fun μ => μ / (2 * Real.pi) - K) (fun μ => ?_) ?_)
    (tendsto_atBot_mono (f := fun μ => μ / (2 * Real.pi) + K) (fun μ => ?_) ?_)
  · linarith [(abs_le.1 (h μ)).1]
  · exact tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_div_const Real.two_pi_pos)
  · linarith [(abs_le.1 (h μ)).2]
  · exact tendsto_atBot_add_const_right _ _ (tendsto_id.atBot_div_const Real.two_pi_pos)

section Parameter

variable {P : Type*} [TopologicalSpace P] [WeaklyLocallyCompactSpace P] {S : P → ℝ → ℂ →L[ℝ] ℂ}
  (hS : ∀ p, IsSymmetricLoop (S p)) (hc : Continuous fun q : P × ℝ => S q.1 q.2)
  {Φ : P → ℝ → ℂ →L[ℝ] ℂ} (h0 : ∀ p, Φ p 0 = ContinuousLinearMap.id ℝ ℂ)
  (hΦ : ∀ p t, HasDerivAt (Φ p) (I • (S p t).comp (Φ p t)) t)
include hS hc h0 hΦ

theorem continuous_minTurns : Continuous fun p => minTurns (Φ p) := by
  have h := isCompact_univ.continuous_sInf (f := fun p (v : Metric.sphere (0 : ℂ) 1) =>
    turns (Φ p) 1 v) (continuous_turns hS hc h0 hΦ)
  simp only [image_univ, ← image_eq_range] at h
  exact h

theorem continuous_maxTurns : Continuous fun p => maxTurns (Φ p) := by
  have h := isCompact_univ.continuous_sSup (f := fun p (v : Metric.sphere (0 : ℂ) 1) =>
    turns (Φ p) 1 v) (continuous_turns hS hc h0 hΦ)
  simp only [image_univ, ← image_eq_range] at h
  exact h

end Parameter

section Count

variable (hS : IsSymmetricLoop S) {Φ : ℝ → ℝ → ℂ →L[ℝ] ℂ}
  (h0 : ∀ μ, Φ μ 0 = ContinuousLinearMap.id ℝ ℂ)
  (hΦ : ∀ μ t, HasDerivAt (Φ μ) (I • (S t + μ • ContinuousLinearMap.id ℝ ℂ).comp (Φ μ t)) t)
include hS h0 hΦ

/-- The turns of a vector grow with the eigenvalue. -/
theorem turns_lt_turns {μ ν : ℝ} (h : μ < ν) {v : ℂ} (hv : v ≠ 0) :
    turns (Φ μ) 1 v < turns (Φ ν) 1 v := by
  have hd (μ t : ℝ) : HasDerivAt (fun t => Φ μ t v) (I * (S t (Φ μ t v) + μ * Φ μ t v)) t :=
    (hasDerivAt_flow_apply (hΦ μ) v t).congr_deriv (by simp)
  have hc (μ : ℝ) : ContinuousOn (Φ μ) (Icc 0 1) := fun t _ =>
    (hΦ μ t).continuousAt.continuousWithinAt
  have hne (μ t : ℝ) : Φ μ t v ≠ 0 := fun h =>
    hv (injective_flow (hS.add_smul_id μ) (h0 μ) (hΦ μ) t (h.trans (map_zero _).symm))
  obtain ⟨φ, hφ, hφ'⟩ := exists_argument zero_le_one (hc μ) fun t _ => hne μ t
  obtain ⟨ψ, hψ, hψ'⟩ := exists_argument zero_le_one (hc ν) fun t _ => hne ν t
  obtain ⟨r, hr, er⟩ := hφ' 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨s, hs, es⟩ := hψ' 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨n, hn⟩ := exists_int_of_mul_exp_eq (a := φ 0 / (2 * Real.pi)) hr hs (by
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', ← er, ← es, h0, h0])
  rw [mul_add, mul_div_cancel₀ _ Real.two_pi_pos.ne'] at hn
  have h1 := argument_lt hS h (hd μ) (hd ν) (φ := fun t => φ t + 2 * Real.pi * n)
    (hφ.add continuousOn_const) (fun t ht => ?_) hψ hψ' hn.le zero_lt_one
  · rw [turns_eq zero_le_one hφ hφ', turns_eq zero_le_one hψ hψ']
    exact (div_lt_div_iff_of_pos_right Real.two_pi_pos).2 (by linarith)
  · obtain ⟨r, hr, er⟩ := hφ' t ht
    refine ⟨r, hr, ?_⟩
    have h2 : ((φ t + 2 * Real.pi * n : ℝ) : ℂ) * I = φ t * I + n * (2 * Real.pi * I) := by
      push_cast
      ring
    rw [h2, exp_add, exp_int_mul_two_pi_mul_I, mul_one, er]

theorem strictMono_minTurns : StrictMono fun μ => minTurns (Φ μ) := fun μ ν h => by
  obtain ⟨v, hv, h1⟩ := exists_turns_eq_minTurns (hS.add_smul_id ν) (h0 ν) (hΦ ν)
  exact (turns_mem_Icc (hS.add_smul_id μ) (h0 μ) (hΦ μ) hv).1.trans_lt
    ((turns_lt_turns hS h0 hΦ h hv).trans_eq h1)

theorem strictMono_maxTurns : StrictMono fun μ => maxTurns (Φ μ) := fun μ ν h => by
  obtain ⟨v, hv, h1⟩ := exists_turns_eq_maxTurns (hS.add_smul_id μ) (h0 μ) (hΦ μ)
  exact (h1.symm.trans_lt (turns_lt_turns hS h0 hΦ h hv)).trans_le
    (turns_mem_Icc (hS.add_smul_id ν) (h0 ν) (hΦ ν) hv).2

/-- The turns grow like the eigenvalue. -/
private theorem exists_abs_turns_sub_le :
    ∃ K, ∀ (μ : ℝ) (v : ℂ), v ≠ 0 → |turns (Φ μ) 1 v - μ / (2 * Real.pi)| ≤ K := by
  obtain ⟨K, hK⟩ := exists_norm_le_of_periodic hS.contDiff.continuous hS.periodic
  refine ⟨K / (2 * Real.pi), fun μ v hv => ?_⟩
  have hne (t : ℝ) : Φ μ t v ≠ 0 := fun h =>
    hv (injective_flow (hS.add_smul_id μ) (h0 μ) (hΦ μ) t (h.trans (map_zero _).symm))
  have hc : Continuous fun t => Φ μ t v := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_flow_apply (hΦ μ) v t).continuousAt
  have hi : Continuous fun t => I * S t (Φ μ t v) / Φ μ t v :=
    (continuous_const.mul (hS.contDiff.continuous.clm_apply hc)).div hc hne
  have h1 (t : ℝ) : I * (S t + μ • ContinuousLinearMap.id ℝ ℂ) (Φ μ t v) / Φ μ t v =
      I * S t (Φ μ t v) / Φ μ t v + I * μ := by
    field_simp [hne t]
    simp
    ring
  rw [turns_eq_integral (hS.add_smul_id μ) (h0 μ) (hΦ μ) hv zero_le_one]
  simp only [h1]
  rw [intervalIntegral.integral_add (hi.intervalIntegrable 0 1) intervalIntegrable_const,
    intervalIntegral.integral_const, ← sub_div, abs_div, abs_of_pos Real.two_pi_pos]
  gcongr
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := K)
    (f := fun t => I * S t (Φ μ t v) / Φ μ t v) fun t _ => by
      rw [norm_div, norm_mul, norm_I, one_mul, div_le_iff₀ (norm_pos_iff.2 (hne t))]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hK t) (norm_nonneg _))
  refine le_trans (le_of_eq_of_le ?_ (abs_im_le_norm _)) (h2.trans (by simp))
  simp

/-- Every number is the least number of turns for one eigenvalue. -/
theorem surjective_minTurns : Function.Surjective fun μ => minTurns (Φ μ) := by
  obtain ⟨K, hK⟩ := exists_abs_turns_sub_le hS h0 hΦ
  refine surjective_of_abs_sub_le (continuous_minTurns (fun μ => hS.add_smul_id μ)
    (continuous_add_smul_id hS) h0 hΦ) (K := K) fun μ => ?_
  obtain ⟨v, hv, h⟩ := exists_turns_eq_minTurns (hS.add_smul_id μ) (h0 μ) (hΦ μ)
  exact h ▸ hK μ v hv

/-- Every number is the greatest number of turns for one eigenvalue. -/
theorem surjective_maxTurns : Function.Surjective fun μ => maxTurns (Φ μ) := by
  obtain ⟨K, hK⟩ := exists_abs_turns_sub_le hS h0 hΦ
  refine surjective_of_abs_sub_le (continuous_maxTurns (fun μ => hS.add_smul_id μ)
    (continuous_add_smul_id hS) h0 hΦ) (K := K) fun μ => ?_
  obtain ⟨v, hv, h⟩ := exists_turns_eq_maxTurns (hS.add_smul_id μ) (h0 μ) (hΦ μ)
  exact h ▸ hK μ v hv

/-- **The number of eigenvalues** in an interval. -/
theorem eigenCount_loopOperator {x y : ℝ} (hxy : x ≤ y) :
    (eigenCount ((loopOperator hS).toPMap ⊤) (Icc x y) : ℤ) =
      (⌊minTurns (Φ y)⌋ - ⌈minTurns (Φ x)⌉ + 1) + (⌊maxTurns (Φ y)⌋ - ⌈maxTurns (Φ x)⌉ + 1) := by
  classical
  obtain ⟨P, hP, hP'⟩ := exists_finset_integral (strictMono_minTurns hS h0 hΦ)
    (continuous_minTurns (fun μ => hS.add_smul_id μ) (continuous_add_smul_id hS) h0 hΦ) hxy
  obtain ⟨Q, hQ, hQ'⟩ := exists_finset_integral (strictMono_maxTurns hS h0 hΦ)
    (continuous_maxTurns (fun μ => hS.add_smul_id μ) (continuous_add_smul_id hS) h0 hΦ) hxy
  have hfin (μ : ℝ) := (finrank_eigenspace_loopOperator hS (h0 μ) (hΦ μ)).trans
    (finrank_fixed (hS.add_smul_id μ) (h0 μ) (hΦ μ))
  have hreg := (regularOperator_loopOperator hS).finiteDimensional_spectralSubspace x y
  have hsub : ↑(P ∪ Q) ⊆ Icc x y := fun μ hμ =>
    (Finset.mem_union.1 hμ).elim (fun h => ((hP μ).1 h).1) fun h => ((hQ μ).1 h).1
  have hcount : spectralSubspace ((loopOperator hS).toPMap ⊤) (Icc x y) =
      spectralSubspace ((loopOperator hS).toPMap ⊤) ↑(P ∪ Q) := by
    refine spectralSubspace_eq_of_subset _ hsub fun μ hμ hμ' => ?_
    have h1 : FiniteDimensional ℝ (eigenspace ((loopOperator hS).toPMap ⊤) μ) :=
      Submodule.finiteDimensional_of_le (eigenspace_le_spectralSubspace _ hμ)
    rw [← Submodule.finrank_eq_zero (R := ℝ), hfin,
      if_neg fun h => hμ' (Finset.mem_union_left _ ((hP μ).2 ⟨hμ, h⟩)),
      if_neg fun h => hμ' (Finset.mem_union_right _ ((hQ μ).2 ⟨hμ, h⟩))]
  have hPf : (P ∪ Q).filter (fun μ => ∃ k : ℤ, minTurns (Φ μ) = k) = P := by
    ext μ
    rw [Finset.mem_filter]
    exact ⟨fun h => (hP μ).2 ⟨hsub h.1, h.2⟩, fun h => ⟨Finset.mem_union_left _ h, ((hP μ).1 h).2⟩⟩
  have hQf : (P ∪ Q).filter (fun μ => ∃ k : ℤ, maxTurns (Φ μ) = k) = Q := by
    ext μ
    rw [Finset.mem_filter]
    exact ⟨fun h => (hQ μ).2 ⟨hsub h.1, h.2⟩, fun h => ⟨Finset.mem_union_right _ h, ((hQ μ).1 h).2⟩⟩
  rw [← hP', ← hQ', eigenCount, hcount, ← eigenCount, eigenCount_coe_finset _ _ (hcount ▸ hreg),
    Finset.sum_congr rfl fun μ _ => hfin μ, Finset.sum_add_distrib, ← Finset.card_filter,
    ← Finset.card_filter, hPf, hQf, Nat.cast_add]

end Count

/-- The Conley–Zehnder index of a nondegenerate flow. -/
private theorem ceil_add_ceil_eq (hS : IsSymmetricLoop S) {Φ : ℝ → ℂ →L[ℝ] ℂ}
    (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ) (hΦ : ∀ t, HasDerivAt Φ (I • (S t).comp (Φ t)) t)
    (hn : ∀ v, Φ 1 v = v → v = 0) :
    ⌈minTurns Φ⌉ + ⌈maxTurns Φ⌉ = conleyZehnderIndex Φ 1 + 1 := by
  classical
  have h1 := finrank_fixed hS h0 hΦ
  have h2 : LinearMap.eqLocus (Φ 1 : ℂ →ₗ[ℝ] ℂ) LinearMap.id = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun v hv => hn v hv
  rw [h2, finrank_bot] at h1
  have h3 : (⌊minTurns Φ⌋ : ℝ) ≠ minTurns Φ := fun h => by
    rw [if_pos ⟨_, h.symm⟩] at h1
    lia
  have h4 : ⌈minTurns Φ⌉ = ⌊minTurns Φ⌋ + 1 := Int.ceil_eq_iff.2
    ⟨by push_cast; linarith [(Int.floor_le (minTurns Φ)).lt_of_ne h3],
      by push_cast; exact (Int.lt_floor_add_one _).le⟩
  rw [h4, add_right_comm]
  rfl

/-- **The spectral flow of the operators of closed orbits** is the difference of the Conley–Zehnder
indices. -/
theorem isSpectralFlow_loopOperator {S : ℝ → ℝ → ℂ →L[ℝ] ℂ}
    (hS : ∀ u, IsSymmetricLoop (S u)) (hc : Continuous fun p : ℝ × ℝ => S p.1 p.2)
    {Φ Φ' : ℝ → ℂ →L[ℝ] ℂ} (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ : ∀ t, HasDerivAt Φ (I • (S 0 t).comp (Φ t)) t) (hn : ∀ v, Φ 1 v = v → v = 0)
    (h0' : Φ' 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ' : ∀ t, HasDerivAt Φ' (I • (S 1 t).comp (Φ' t)) t) (hn' : ∀ v, Φ' 1 v = v → v = 0) :
    IsSpectralFlow (fun u => (loopOperator (hS u)).toPMap ⊤) 0 1
      (conleyZehnderIndex Φ 1 - conleyZehnderIndex Φ' 1) := by
  classical
  -- the flows of the loops shifted by constants
  have hSμ (p : ℝ × ℝ) := (hS p.1).add_smul_id p.2
  choose Ψ hΨ0 hΨ using fun p : ℝ × ℝ => exists_linearFlow (hSμ p).contDiff.continuous
  have hSc : Continuous fun q : (ℝ × ℝ) × ℝ => S q.1.1 q.2 + q.1.2 • ContinuousLinearMap.id ℝ ℂ :=
    (hc.comp (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2)) (by fun_prop)).add
      ((continuous_snd.comp continuous_fst).smul continuous_const)
  have hmin := continuous_minTurns hSμ hSc hΨ0 hΨ
  have hmax := continuous_maxTurns hSμ hSc hΨ0 hΨ
  -- the flow exists
  obtain ⟨n, hsf⟩ := exists_isSpectralFlow_of_regularOperator zero_le_one LinearMap.id
    Function.injective_id (D := fun u => (loopOperator (hS u)).toPMap ⊤)
    (T := fun u => loopOperator (hS u)) (fun _ _ _ => (Submodule.map_id _).symm)
    (fun u _ => regularOperator_loopOperator (hS u)) fun u _ ε hε => by
      have h1 := isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := u) (K := Icc (0 : ℝ) 1)
        (P := fun s t => ‖S u t - S s t‖ < ε) fun t _ => ContinuousAt.eventually_lt
          (f := fun q : ℝ × ℝ => ‖S u q.2 - S q.1 q.2‖) (Continuous.continuousAt (by fun_prop))
          continuousAt_const (by simpa using hε)
      filter_upwards [nhdsWithin_le_nhds h1] with s hs f
      refine (norm_le_mul_norm (g := f) hε.le fun t => ?_).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hε.le)
      obtain ⟨r, hr, h2⟩ := (((hS u).periodic.sub (hS s).periodic)).exists_mem_Ico₀ one_pos t
      have h3 : ((loopOperator (hS s) f - loopOperator (hS u) f : loops) : ℝ → ℂ) t =
          (S u t - S s t) ((f : ℝ → ℂ) t) := by
        change (loopOperator (hS s) f : ℝ → ℂ) t - (loopOperator (hS u) f : ℝ → ℂ) t = _
        rw [loopOperator_apply, loopOperator_apply, sub_sub_sub_cancel_left]
        rfl
      rw [h3]
      refine ((S u t - S s t).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact (congrArg norm h2).trans_le (hs r (Ico_subset_Icc_self hr)).le
  suffices h : conleyZehnderIndex Φ 1 - conleyZehnderIndex Φ' 1 = n from h ▸ hsf
  obtain ⟨k, t, a, ht0, htk, ht, rfl⟩ := hsf.isPartitionCount
  let J (u : ℝ) : ℤ := ⌈minTurns (Ψ (u, 0))⌉ + ⌈maxTurns (Ψ (u, 0))⌉
  have hJ (i : ℕ) (hi : i ∈ Finset.range k) :
      (eigenCount ((loopOperator (hS (t (i + 1)))).toPMap ⊤) (Icc 0 (a i)) : ℤ) -
          eigenCount ((loopOperator (hS (t i))).toPMap ⊤) (Icc 0 (a i)) =
        J (t i) - J (t (i + 1)) := by
    obtain ⟨h1, h2, h3⟩ := ht i (Finset.mem_range.1 hi)
    have h4 (u : ℝ) (hu : u ∈ Icc (t i) (t (i + 1))) :
        (¬∃ k : ℤ, minTurns (Ψ (u, a i)) = k) ∧ ¬∃ k : ℤ, maxTurns (Ψ (u, a i)) = k := by
      have h5 := (finrank_eigenspace_loopOperator (hS u) (hΨ0 (u, a i)) (hΨ (u, a i))).trans
        (finrank_fixed (hSμ (u, a i)) (hΨ0 (u, a i)) (hΨ (u, a i)))
      rw [(h3 u hu).1, finrank_bot] at h5
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [if_pos h] at h5 <;> lia
    have h5 := AxisCrossings.floor_eq_of_forall_ne_intCast (f := fun u => minTurns (Ψ (u, a i))) h1
      (hmin.comp (by fun_prop)).continuousOn fun u hu k hk => (h4 u hu).1 ⟨k, hk⟩
    have h6 := AxisCrossings.floor_eq_of_forall_ne_intCast (f := fun u => maxTurns (Ψ (u, a i))) h1
      (hmax.comp (by fun_prop)).continuousOn fun u hu k hk => (h4 u hu).2 ⟨k, hk⟩
    have h7 (u : ℝ) := eigenCount_loopOperator (hS u) (Φ := fun μ => Ψ (u, μ)) (fun μ => hΨ0 (u, μ))
      (fun μ => hΨ (u, μ)) h2.le
    rw [h7, h7, h5, h6]
    dsimp only [J]
    ring
  have h1 : Φ = Ψ (0, 0) := linearFlow_unique (hS 0) (h0.trans (hΨ0 _).symm) hΦ fun t =>
    (hΨ (0, 0) t).congr_deriv (by ext1 v; simp)
  have h2 : Φ' = Ψ (1, 0) := linearFlow_unique (hS 1) (h0'.trans (hΨ0 _).symm) hΦ' fun t =>
    (hΨ (1, 0) t).congr_deriv (by ext1 v; simp)
  rw [Finset.sum_congr rfl hJ, Finset.sum_range_sub', ht0, htk]
  dsimp only [J]
  rw [← h1, ← h2, ceil_add_ceil_eq (hS 0) h0 hΦ hn, ceil_add_ceil_eq (hS 1) h0' hΦ' hn']
  ring

end EmbeddedContact.Ends
