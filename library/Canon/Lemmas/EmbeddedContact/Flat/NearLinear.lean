/-
Small periodic solutions near a path of linear fields.
-/
import Canon.Lemmas.Analysis.LinearEquationLine
import Canon.Lemmas.EmbeddedContact.Flat.Framed
import Mathlib.Analysis.ODE.ExistUnique
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Small periodic solutions near linear fields

Let the linear fields of a path of loops of symmetric maps have no periodic solutions.  Then fields
near them have none either, for a given number of periods.

## Main results

* `EmbeddedContact.Flat.IsNondegenerateLoop.exists_pos_forall_eq_zero`: one linear field.
* `EmbeddedContact.Flat.exists_pos_forall_eq_zero`: a path of linear fields.
-/

open Complex Set Topology
open scoped ContDiff NNReal

namespace EmbeddedContact.Flat

/-- The linear fields of a loop have a common Lipschitz constant. -/
private theorem IsNondegenerateLoop.exists_lipschitzWith {T : ℝ} (hT : 0 < T) {B : ℝ → ℂ →L[ℝ] ℂ}
    (hB : IsNondegenerateLoop T B) : ∃ K : ℝ≥0, 1 ≤ K ∧ (∀ t, ‖B t‖ ≤ K) ∧
      ∀ t, LipschitzWith K fun z => I * B t z := by
  obtain ⟨R, hR⟩ := (hB.periodic.isBounded_of_continuous hT.ne'
    hB.contDiff.continuous).exists_norm_le
  have h1 (t : ℝ) : ‖B t‖ ≤ max 1 R.toNNReal := by
    rw [NNReal.coe_max]
    exact le_max_of_le_right ((hR _ (mem_range_self t)).trans (Real.le_coe_toNNReal R))
  refine ⟨max 1 R.toNNReal, le_max_left _ _, h1, fun t => .of_dist_le_mul fun z w => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, norm_I, one_mul, ← map_sub]
  exact (B t).le_of_opNorm_le (h1 t) _

/-- Solutions that return after some periods are zero. -/
theorem IsNondegenerateLoop.eq_zero_of_apply_eq {T : ℝ} (hT : 0 < T) {B : ℝ → ℂ →L[ℝ] ℂ}
    (hB : IsNondegenerateLoop T B) {w : ℝ → ℂ} (hw : ∀ t, HasDerivAt w (I * B t (w t)) t) {k : ℕ}
    (hk : 0 < k) (h : w (k * T) = w 0) : w 0 = 0 := by
  obtain ⟨K, -, -, hK⟩ := hB.exists_lipschitzWith hT
  have h1 : (fun t => w (t + k * T)) = w := ODE_solution_unique_univ (t₀ := 0) (s := fun _ => univ)
    (fun t => (hK t).lipschitzOnWith) (fun t => ⟨by
      have h2 := (hw (t + k * T)).comp_add_const t (k * T)
      rwa [(hB.periodic.nat_mul k) t] at h2, mem_univ _⟩) (fun t => ⟨hw t, mem_univ _⟩)
    (by simpa using h)
  exact congrFun (hB.eq_zero k hk w hw fun t => congrFun h1 t) 0

/-- **No small periodic solutions** near a linear field. -/
theorem IsNondegenerateLoop.exists_pos_forall_eq_zero {T : ℝ} (hT : 0 < T) {B : ℝ → ℂ →L[ℝ] ℂ}
    (hB : IsNondegenerateLoop T B) (N : ℕ) : ∃ η > 0, ∀ z z' : ℝ → ℂ,
      (∀ t ∈ Icc 0 (N * T), HasDerivWithinAt z (z' t) (Icc 0 (N * T)) t ∧
        ‖z' t - I * B t (z t)‖ ≤ η * ‖z t‖) →
      ∀ k : ℕ, 0 < k → k ≤ N → z (k * T) = z 0 → z 0 = 0 := by
  obtain ⟨K, hK1, hKB, hK⟩ := hB.exists_lipschitzWith hT
  obtain ⟨Φ, hΦ0, hΦ⟩ := LinearEquationLine.exists_solution
    (hB.contDiff.continuous.const_smul I)
  have hΦ' (v : ℂ) (t : ℝ) : HasDerivAt (fun t => Φ t v) (I * B t (Φ t v)) t := by
    simpa using (hΦ t).clm_apply (hasDerivAt_const t v)
  -- the solutions that are not periodic
  obtain ⟨c, hc', hc⟩ : ∃ c, (∀ k ∈ Finset.Icc 1 N, ∀ v, c * ‖v‖ ≤ ‖Φ (k * T) v - v‖) ∧ 0 < c := by
    refine (((Filter.eventually_all_finset (l := 𝓝[>] (0 : ℝ)) (Finset.Icc 1 N)).2
      fun k hk => ?_).and self_mem_nhdsWithin).exists
    obtain ⟨M, hM, hM'⟩ := LinearMap.exists_antilipschitzWith
      (Φ (k * T) - ContinuousLinearMap.id ℝ ℂ).toLinearMap (LinearMap.ker_eq_bot'.2 fun v hv => by
        have h1 := hB.eq_zero_of_apply_eq hT (hΦ' v) (Finset.mem_Icc.1 hk).1 (by
          simpa [hΦ0] using sub_eq_zero.1 hv)
        simpa [hΦ0] using h1)
    filter_upwards [Ioc_mem_nhdsGT (inv_pos.2 (NNReal.coe_pos.2 hM))] with c hc v
    have h1 : ‖v‖ ≤ M * ‖Φ (k * T) v - v‖ := by simpa using hM'.le_mul_dist v 0
    calc c * ‖v‖ ≤ (M : ℝ)⁻¹ * (M * ‖Φ (k * T) v - v‖) := by gcongr; exact hc.2
      _ = ‖Φ (k * T) v - v‖ := inv_mul_cancel_left₀ (NNReal.coe_ne_zero.2 hM.ne') _
  let E := Real.exp ((K + 1) * (N * T))
  refine ⟨min 1 (c / (2 * E ^ 2)), by positivity, fun z z' hz k hk hkN hzk => ?_⟩
  set η := min 1 (c / (2 * E ^ 2))
  have hη0 : 0 ≤ η := by positivity
  have hzc : ContinuousOn z (Icc 0 (N * T)) := fun t ht => (hz t ht).1.continuousWithinAt
  have hz' : ∀ t ∈ Ico 0 (N * T), HasDerivWithinAt z (z' t) (Ici t) t := fun t ht =>
    (hz t ⟨ht.1, ht.2.le⟩).1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have h1 : ∀ t ∈ Icc 0 (N * T), ‖z t‖ ≤ ‖z 0‖ * E := fun t ht => by
    have h2 := norm_le_gronwallBound_of_norm_deriv_right_le (K := K + 1) (ε := 0) hzc hz' le_rfl
      (fun t ht => ?_) t ht
    · rw [gronwallBound_ε0, sub_zero] at h2
      refine h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _))
      exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
    · have h3 := (hz t ⟨ht.1, ht.2.le⟩).2
      have h4 : ‖I * B t (z t)‖ ≤ K * ‖z t‖ := by
        rw [norm_mul, norm_I, one_mul]
        exact (B t).le_of_opNorm_le (hKB t) _
      have h5 : η * ‖z t‖ ≤ 1 * ‖z t‖ := by
        gcongr
        exact min_le_left _ _
      have h6 := norm_sub_norm_le (z' t) (I * B t (z t))
      linarith
  have hkT : (k * T : ℝ) ∈ Icc 0 (N * T) := ⟨by positivity, by gcongr⟩
  have hK0 : (1 : ℝ) ≤ K := NNReal.one_le_coe.2 hK1
  have h2 := dist_le_of_approx_trajectories_ODE (δ := 0) (εf := η * (‖z 0‖ * E)) (εg := 0) hK hzc
    hz' (fun t ht => ?_) (fun t _ => (hΦ' (z 0) t).continuousAt.continuousWithinAt)
    (fun t _ => (hΦ' (z 0) t).hasDerivWithinAt) (fun t _ => (dist_self _).le)
    (by simp [hΦ0]) _ hkT
  · rw [gronwallBound_of_K_ne_0 (by positivity), hzk, dist_comm, dist_eq_norm] at h2
    have h3 := hc' k (Finset.mem_Icc.2 ⟨hk, hkN⟩) (z 0)
    have h4 : Real.exp (K * (k * T)) - 1 ≤ E := by
      have h5 : Real.exp (K * (k * T)) ≤ E := Real.exp_le_exp.2
        (mul_le_mul (le_add_of_nonneg_right zero_le_one) hkT.2 hkT.1 (by positivity))
      exact sub_le_iff_le_add.2 (le_add_of_le_of_nonneg h5 zero_le_one)
    have h5 : (η * (‖z 0‖ * E) + 0) / K * (Real.exp (K * (k * T - 0)) - 1) ≤ c / 2 * ‖z 0‖ := by
      rw [add_zero, sub_zero]
      calc _ ≤ η * (‖z 0‖ * E) * E := mul_le_mul (div_le_self (by positivity) hK0) h4
            (sub_nonneg.2 (Real.one_le_exp (by positivity))) (by positivity)
        _ ≤ c / (2 * E ^ 2) * (‖z 0‖ * E) * E := by
          gcongr
          exact min_le_right _ _
        _ = c / 2 * ‖z 0‖ := by
          have : E ≠ 0 := (Real.exp_pos _).ne'
          field_simp
    rw [← norm_le_zero_iff]
    by_contra! h6
    have h7 := mul_pos hc h6
    simp only [zero_mul, zero_add] at h2
    linarith
  · rw [dist_eq_norm]
    refine (hz t ⟨ht.1, ht.2.le⟩).2.trans ?_
    gcongr
    exact h1 t ⟨ht.1, ht.2.le⟩

/-- **No small periodic solutions**, for all fields near a path of linear fields. -/
theorem exists_pos_forall_eq_zero {T : ℝ} (hT : 0 < T) {C : ℝ × ℝ → ℂ →L[ℝ] ℂ} (hC : ContDiff ℝ ∞ C)
    (h : ∀ τ, IsNondegenerateLoop T fun t => C (τ, t)) (N : ℕ) : ∃ η > 0, ∀ τ ∈ Icc (0 : ℝ) 1,
      ∀ z z' : ℝ → ℂ, (∀ t ∈ Icc 0 (N * T), HasDerivWithinAt z (z' t) (Icc 0 (N * T)) t ∧
        ‖z' t - I * C (τ, t) (z t)‖ ≤ η * ‖z t‖) →
      ∀ k : ℕ, 0 < k → k ≤ N → z (k * T) = z 0 → z 0 = 0 := by
  refine isCompact_Icc.induction_on (p := fun s => ∃ η > 0, ∀ τ ∈ s,
    ∀ z z' : ℝ → ℂ, (∀ t ∈ Icc 0 (N * T), HasDerivWithinAt z (z' t) (Icc 0 (N * T)) t ∧
        ‖z' t - I * C (τ, t) (z t)‖ ≤ η * ‖z t‖) →
      ∀ k : ℕ, 0 < k → k ≤ N → z (k * T) = z 0 → z 0 = 0) ⟨1, one_pos, by simp⟩ ?_ ?_
    fun τ₀ _ => ?_
  · exact fun s t hst ⟨η, hη, h⟩ => ⟨η, hη, fun τ hτ => h τ (hst hτ)⟩
  · rintro s t ⟨η, hη, h⟩ ⟨η', hη', h'⟩
    refine ⟨min η η', lt_min hη hη', fun τ hτ z z' hz => ?_⟩
    obtain hτ | hτ := hτ
    · exact h τ hτ z z' fun t ht =>
        ⟨(hz t ht).1, (hz t ht).2.trans (by gcongr; exact min_le_left _ _)⟩
    · exact h' τ hτ z z' fun t ht =>
        ⟨(hz t ht).1, (hz t ht).2.trans (by gcongr; exact min_le_right _ _)⟩
  · obtain ⟨η, hη, h1⟩ := (h τ₀).exists_pos_forall_eq_zero hT N
    have h2 : ∀ᶠ τ in 𝓝 τ₀, ∀ t ∈ Icc 0 (N * T), ‖C (τ, t) - C (τ₀, t)‖ < η / 2 := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
      have h3 : Continuous fun q : ℝ × ℝ => ‖C q - C (τ₀, q.2)‖ := by
        have := hC.continuous
        fun_prop
      exact h3.continuousAt.eventually_lt_const (by simpa using half_pos hη)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds h2, η / 2, half_pos hη, fun τ hτ z z' hz => ?_⟩
    refine h1 z z' fun t ht => ⟨(hz t ht).1, ?_⟩
    have h3 : ‖I * C (τ, t) (z t) - I * C (τ₀, t) (z t)‖ ≤ η / 2 * ‖z t‖ := by
      rw [← mul_sub, norm_mul, norm_I, one_mul, ← sub_apply]
      exact (C (τ, t) - C (τ₀, t)).le_of_opNorm_le (hτ t ht).le _
    have h4 := norm_sub_le_norm_sub_add_norm_sub (z' t) (I * C (τ, t) (z t)) (I * C (τ₀, t) (z t))
    linarith [(hz t ht).2]

end EmbeddedContact.Flat
