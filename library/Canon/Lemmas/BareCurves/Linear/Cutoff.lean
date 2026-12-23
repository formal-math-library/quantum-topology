/-
Antilinear forms cut off near the boundary of a surface.
-/
import Canon.Lemmas.BareCurves.Linear.Spaces
import Canon.Lemmas.FloerAnalysis.LP.Reflection

/-!
# Forms that vanish near the boundary

In the Banach space of antilinear forms with integrable fourth power, the forms that vanish near the
boundary are dense.

## Main results

* `BareCurves.exists_form_cutoff`: a form is near its product with a cut-off function.
-/

open Filter MeasureTheory Set SkeinCount Topology
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {n : ℕ}

/-- The parts of the charts near the boundary are small. -/
theorem tendsto_measure_strip (x : S) : Tendsto (fun k : ℕ =>
    (volume.restrict (piece x)) {q : ℝ × ℝ | q.1 ≤ 1 / ((k : ℝ) + 1)}) atTop (𝓝 0) := by
  have h1 : (volume.restrict (piece x)) (⋂ k : ℕ, {q : ℝ × ℝ | q.1 ≤ 1 / ((k : ℝ) + 1)}) = 0 := by
    rw [Measure.restrict_apply' (isCompact_piece x).measurableSet]
    refine measure_mono_null (fun q hq => ?_) (ae_iff.1 FloerAnalysis.LP.ae_fst_ne_zero)
    have h2 : q.1 ≤ 0 := ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun k =>
      mem_iInter.1 hq.1 k
    exact not_not.2 (le_antisymm h2 (region_subset x (piece_subset x hq.2)))
  rw [← h1]
  refine tendsto_measure_iInter_atTop (fun k => ?_) (fun j k hjk q hq => ?_) ⟨0, measure_ne_top _ _⟩
  · exact (measurableSet_le measurable_fst measurable_const).nullMeasurableSet
  · have h2 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) := by gcongr
    exact (show q.1 ≤ 1 / ((k : ℝ) + 1) from hq).trans h2

variable [CompactSpace S]

/-- **Forms that vanish near the boundary are dense.** -/
theorem exists_form_cutoff (f : antilinearForms S n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (χ : S → ℝ) (g : antilinearForms S n), (∀ p, g.1 p = χ p • f.1 p) ∧
      (∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), g.1 p = 0) ∧ ‖ofForm S n g - ofForm S n f‖ < ε := by
  have hcut : ∀ k : ℕ, ∃ χ : C^∞⟮𝓡∂ 2, S; 𝓘(ℝ), ℝ⟯, (∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), χ p = 0) ∧
      (∀ x : Centre S, ∀ q ∈ piece x.1, 1 / ((k : ℝ) + 1) < q.1 → χ (param x.1 q) = 1) ∧
        ∀ p, χ p ∈ Icc (0 : ℝ) 1 := fun k => by
    have ht : IsCompact (⋃ x : Centre S,
        param x.1 '' (piece x.1 ∩ {q | 1 / ((k : ℝ) + 1) ≤ q.1})) :=
      isCompact_iUnion fun x => ((isCompact_piece x.1).inter_right
        (isClosed_le continuous_const continuous_fst)).image_of_continuousOn
          ((continuousOn_param x.1).mono (inter_subset_left.trans (piece_subset x.1)))
    obtain ⟨χ, h0, h1, h2⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡∂ 2) (n := ⊤)
      ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)) ht.isClosed (disjoint_left.2 fun p hp hp' => by
        obtain ⟨x, q, ⟨hq, hq'⟩, rfl⟩ := mem_iUnion.1 hp'
        have := (param_mem_boundary_iff (piece_subset x.1 hq)).1 hp
        rw [mem_ofPred_eq, this] at hq'
        exact absurd hq' (not_le.2 (by positivity)))
    exact ⟨χ, h0, fun x q hq hqk => h1.self_of_nhdsSet _
      (mem_iUnion.2 ⟨x, q, ⟨hq, hqk.le⟩, rfl⟩), h2⟩
  choose χ h0 h1 h2 using hcut
  let g : ℕ → antilinearForms S n := fun k => ⟨fun p => χ k p • f.1 p,
    smul_mem_forms (χ k).contMDiff f.2⟩
  have hx : ∀ x : Centre S, Tendsto (fun k => ‖chartForm x (ofForm S n (g k) - ofForm S n f)‖)
      atTop (𝓝 0) := fun x => by
    have h3 : ∀ k, ‖chartForm x (ofForm S n (g k) - ofForm S n f)‖ₑ ≤ ‖component x.1 f‖ₑ *
        (volume.restrict (piece x.1)) {q : ℝ × ℝ | q.1 ≤ 1 / ((k : ℝ) + 1)} ^ (1 / 4 : ℝ) :=
      fun k => by
        have h4 : ∀ p, component x.1 (g k - f) p = (χ k p - 1) • component x.1 f p := fun p => by
          have h5 : component x.1 (g k - f) p =
            bump x.1 p • (χ k p • f.1 p (inward x.1 p) - f.1 p (inward x.1 p)) := rfl
          have h6 : component x.1 f p = bump x.1 p • f.1 p (inward x.1 p) := rfl
          rw [h5, h6, smul_comm (χ k p - 1), sub_smul, one_smul]
        have hm : MeasurableSet {q : ℝ × ℝ | q.1 ≤ 1 / ((k : ℝ) + 1)} :=
          measurableSet_le measurable_fst measurable_const
        rw [← map_sub, chartForm_ofForm, enorm_pull]
        refine (eLpNorm_mono_ae (g := {q : ℝ × ℝ | q.1 ≤ 1 / ((k : ℝ) + 1)}.indicator
          fun _ => ‖component x.1 f‖) ?_).trans_eq ?_
        · filter_upwards [ae_restrict_mem (isCompact_piece x.1).measurableSet] with q hq
          rw [Function.comp_apply, h4]
          by_cases h : q.1 ≤ 1 / ((k : ℝ) + 1)
          · rw [indicator_of_mem (by exact h), norm_norm, norm_smul]
            refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
              ((component x.1 f).norm_coe_le_norm _)
            rw [Real.norm_eq_abs, abs_le]
            constructor <;> linarith [(h2 k (param x.1 q)).1, (h2 k (param x.1 q)).2]
          · rw [h1 k x q hq (not_le.1 h), sub_self, zero_smul, norm_zero]
            positivity
        · rw [eLpNorm_indicator_const hm (by norm_num) (by simp), enorm_norm]
          simp
    have h7 : Tendsto (fun k => ‖chartForm x (ofForm S n (g k) - ofForm S n f)‖ₑ) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun k => zero_le) h3
      have h8 := ((ENNReal.continuous_rpow_const (y := 1 / 4)).tendsto 0).comp
        (tendsto_measure_strip x.1)
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h8
      simpa using ENNReal.Tendsto.const_mul h8 (Or.inr enorm_ne_top)
    simpa only [ENNReal.toReal_zero, Function.comp_def, toReal_enorm] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h7
  have hg : Tendsto (fun k => ‖ofForm S n (g k) - ofForm S n f‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => norm_form_le
      (Finset.sum_nonneg fun x _ => norm_nonneg _) fun x => Finset.single_le_sum
        (f := fun x => ‖chartForm x (ofForm S n (g k) - ofForm S n f)‖) (fun x _ => norm_nonneg _)
          (Finset.mem_univ x)) ?_
    simpa using tendsto_finsetSum Finset.univ fun x _ => hx x
  obtain ⟨k, hk⟩ := (hg.eventually_lt_const hε).exists
  exact ⟨χ k, g k, fun p => rfl, (h0 k).mono fun p hp => by
    show χ k p • f.1 p = 0
    rw [hp]
    exact zero_smul ℝ (f.1 p), hk⟩

end BareCurves

end
