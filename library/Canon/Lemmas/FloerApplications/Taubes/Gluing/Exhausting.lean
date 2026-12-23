/-
Places of cuts that move away, in spaces with a supremum norm.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Exhausting

/-!
# Cuts that move away

On functions with a supremum norm, a bounded linear form cannot see humps that move away: the sum
of many humps with disjoint supports has the norm of one of them.  So the places where functions are
cut move away as soon as they leave every bounded region.

## Main results

* `FarFloer.Taubes.tendsto_comp_of_humps`: moving humps on a linear form.
* `FarFloer.Taubes.isExhausting_of_humps`: the places of the cuts move away.
-/

open Filter Set Topology
open FurtherProofs.InstantonKnot (IsExhausting Pieces)

noncomputable section

namespace FarFloer.Taubes

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter ι} {C : ℝ}

/-- A large operator takes a large value on a unit vector in a dense subspace. -/
private theorem exists_mem_le {φ : V →L[ℝ] ℝ} {𝒯 : Submodule ℝ V} (h𝒯 : Dense (𝒯 : Set V)) {ε : ℝ}
    (hε : 0 < ε) (h : ε ≤ ‖φ‖) : ∃ v ∈ 𝒯, ‖v‖ ≤ 1 ∧ ε / 2 ≤ φ v := by
  by_contra! h1
  refine (half_lt_self hε).not_ge (h.trans (φ.opNorm_le_bound (half_pos hε).le fun v => ?_))
  refine h𝒯.induction (P := fun v => ‖φ v‖ ≤ ε / 2 * ‖v‖) (fun v hv => ?_)
    (isClosed_le (by fun_prop) (by fun_prop)) v
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  have h2 : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have h3 (c : ℝ) (hc : |c| = ‖v‖⁻¹) : c * φ v < ε / 2 := by
    have h4 := h1 (c • v) (𝒯.smul_mem c hv) (by
      rw [norm_smul, Real.norm_eq_abs, hc, inv_mul_cancel₀ h2.ne'])
    rwa [map_smul] at h4
  have h4 := h3 ‖v‖⁻¹ (abs_of_pos (inv_pos.2 h2))
  have h5 := h3 (-‖v‖⁻¹) (by rw [abs_neg, abs_of_pos (inv_pos.2 h2)])
  rw [← div_eq_inv_mul, div_lt_iff₀ h2] at h4
  rw [neg_mul, ← mul_neg, ← div_eq_inv_mul, div_lt_iff₀ h2] at h5
  exact abs_le.2 ⟨by linarith, h4.le⟩

/-- **Moving humps**: bounded operators whose values do not meet a given vector in the end tend to
zero on every linear form. -/
theorem tendsto_comp_of_humps {K : ι → V →L[ℝ] V} {𝒯 : Submodule ℝ V} (h𝒯 : Dense (𝒯 : Set V))
    (hC : ∀ᶠ i in l, ∀ v, ‖K i v‖ ≤ C * ‖v‖)
    (hK : ∀ w ∈ 𝒯, ∀ᶠ i in l, ∀ v ∈ 𝒯, K i v ∈ 𝒯 ∧ ‖w + K i v‖ ≤ max ‖w‖ ‖K i v‖)
    (φ : V →L[ℝ] ℝ) : Tendsto (fun i => φ ∘L K i) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  by_contra h
  have h1 (k : ℕ) : ∃ w ∈ 𝒯, ‖w‖ ≤ |C| ∧ k * (ε / 2) ≤ φ w := by
    induction k with
    | zero => exact ⟨0, 𝒯.zero_mem, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨w, hw, hwC, hk⟩ := ih
      obtain ⟨i, hi, h2, h3⟩ := ((not_eventually.1 h).and_eventually (hC.and (hK w hw))).exists
      rw [dist_zero_right, not_lt] at hi
      obtain ⟨v, hv, hv1, h4⟩ := exists_mem_le h𝒯 hε hi
      refine ⟨w + K i v, 𝒯.add_mem hw (h3 v hv).1, (h3 v hv).2.trans (max_le hwC ?_), ?_⟩
      · exact (h2 v).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg v)).trans
          (mul_le_of_le_one_right (abs_nonneg C) hv1))
      · rw [map_add, Nat.cast_succ, add_mul, one_mul]
        exact add_le_add hk h4
  obtain ⟨k, hk⟩ := exists_nat_gt (‖φ‖ * |C| / (ε / 2))
  obtain ⟨w, -, hwC, h2⟩ := h1 k
  rw [div_lt_iff₀ (half_pos hε)] at hk
  exact (hk.trans_le h2).not_ge ((le_abs_self _).trans ((φ.le_opNorm w).trans
    (mul_le_mul_of_nonneg_left hwC (norm_nonneg φ))))

variable {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F']

/-- **The places of the cuts move away** if in the end cutting and gluing keeps given functions and
changes all functions far from them only. -/
theorem isExhausting_of_humps {P : ι → Pieces E F E' F'} (hP : ∀ᶠ i in l, (P i).IsBoundedBy C)
    {𝒯 : Submodule ℝ E'} (h𝒯 : Dense (𝒯 : Set E')) {𝒮 : Set F'} (h𝒮 : Dense 𝒮)
    (hF : ∀ w ∈ 𝒮, Tendsto (fun i => (P i).cutF ((P i).glueF w)) l (𝓝 w))
    (h : ∀ w ∈ 𝒯, ∀ᶠ i in l, ∀ v ∈ 𝒯, (P i).cut ((P i).glue v) ∈ 𝒯 ∧
      ‖w + (v - (P i).cut ((P i).glue v))‖ ≤ max ‖w‖ ‖v - (P i).cut ((P i).glue v)‖) :
    IsExhausting l P where
  exists_isBoundedBy := ⟨C, hP⟩
  tendsto_glueF w := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨w', hw', hww'⟩ := Metric.dense_iff.1 h𝒮 w (ε / (2 * (|C| * |C| + 1))) (by positivity)
    filter_upwards [hP, Metric.tendsto_nhds.1 (hF _ hww') (ε / 2) (half_pos hε)] with i h1 h2
    have h3 : ‖(P i).cutF ((P i).glueF (w - w'))‖ ≤ |C| * |C| * ‖w - w'‖ := by
      refine (h1.norm_cutF _).trans ((mul_le_mul (le_abs_self C) ((h1.norm_glueF _).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))) (norm_nonneg _)
          (abs_nonneg C)).trans_eq (mul_assoc _ _ _).symm)
    have h4 : (P i).cutF ((P i).glueF w) - w = (P i).cutF ((P i).glueF (w - w')) +
        ((P i).cutF ((P i).glueF w') - w') - (w - w') := by
      rw [map_sub, map_sub]
      abel
    rw [dist_eq_norm] at h2 ⊢
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, lt_div_iff₀ (by positivity)] at hw'
    rw [h4]
    have h5 := norm_sub_le ((P i).cutF ((P i).glueF (w - w')) +
      ((P i).cutF ((P i).glueF w') - w')) (w - w')
    have h6 := norm_add_le ((P i).cutF ((P i).glueF (w - w'))) ((P i).cutF ((P i).glueF w') - w')
    nlinarith [norm_nonneg (w - w')]
  tendsto_comp φ := by
    have h1 := tendsto_comp_of_humps (K := fun i => .id ℝ E' - (P i).cut ∘L (P i).glue)
      (C := 1 + |C| * |C|) h𝒯 (hP.mono fun i hi v => ?_) (fun w hw => (h w hw).mono fun i hi v hv =>
        ⟨𝒯.sub_mem hv (hi v hv).1, (hi v hv).2⟩) φ
    · have h2 := (tendsto_const_nhds (x := φ)).sub h1
      rw [sub_zero] at h2
      exact h2.congr fun i => ContinuousLinearMap.ext fun v => by simp
    · refine (norm_sub_le _ _).trans ?_
      rw [add_mul, one_mul]
      refine add_le_add le_rfl ((hi.norm_cut _).trans ((mul_le_mul (le_abs_self C)
        ((hi.norm_glue _).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)))
          (norm_nonneg _) (abs_nonneg C)).trans_eq (mul_assoc _ _ _).symm))

end FarFloer.Taubes
