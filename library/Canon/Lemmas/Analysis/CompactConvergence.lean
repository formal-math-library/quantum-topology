/-
Strong convergence becomes convergence in norm behind a compact operator.
-/
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Convergence behind a compact operator

## Main results

* `IsCompactOperator.tendsto_norm_sub_comp`: if bounded operators converge on a dense set, their
  composites with a compact operator converge in norm
-/

open Filter Metric Topology

variable {ι E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H] {l : Filter ι}

/-- Bounded operators that converge on a dense set converge in norm behind a compact operator. -/
theorem IsCompactOperator.tendsto_norm_sub_comp {G : E →L[ℝ] F} (hG : IsCompactOperator G)
    {T : ι → F →L[ℝ] H} {T₀ : F →L[ℝ] H} {C : ℝ} (hT : ∀ᶠ i in l, ‖T i‖ ≤ C) {s : Set F}
    (hs : Dense s) (h : ∀ v ∈ s, Tendsto (fun i => T i v) l (𝓝 (T₀ v))) :
    Tendsto (fun i => ‖(T i - T₀) ∘L G‖) l (𝓝 0) := by
  obtain ⟨K, hK, hGK⟩ := hG.image_closedBall_subset_compact 1
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set δ : ℝ := ε / 4 / (|C| + ‖T₀‖ + 1) with hδ
  have hC : 0 < |C| + ‖T₀‖ + 1 := by positivity
  have hδ0 : 0 < δ := by positivity
  obtain ⟨t, hts, htf, htK⟩ := hK.elim_finite_subcover_image (b := s) (c := fun v => ball v δ)
    (fun _ _ => isOpen_ball) fun x _ => by
      obtain ⟨v, hv, hxv⟩ := hs.exists_dist_lt x hδ0
      exact Set.mem_iUnion₂.2 ⟨v, hv, hxv⟩
  filter_upwards [hT, (htf.eventually_all).2 fun v hv =>
    Metric.tendsto_nhds.1 (h v (hts hv)) (ε / 4) (by positivity)] with i hi hit
  rw [dist_zero_right, norm_norm]
  refine (ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity : (0 : ℝ) ≤ ε / 2)
    fun x hx => ?_).trans_lt (half_lt_self hε)
  obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.1 (htK (hGK ⟨x, by simp [hx], rfl⟩))
  have h1 : ‖(T i - T₀) (G x - v)‖ ≤ ε / 4 := by
    refine ((T i - T₀).le_opNorm _).trans ?_
    have h2 : ‖T i - T₀‖ ≤ |C| + ‖T₀‖ + 1 :=
      (norm_sub_le _ _).trans (by linarith [hi.trans (le_abs_self C)])
    have h3 : ‖G x - v‖ ≤ δ := by
      rw [← dist_eq_norm]
      exact (mem_ball.1 hxv).le
    refine (mul_le_mul h2 h3 (norm_nonneg _) hC.le).trans (le_of_eq ?_)
    rw [hδ, mul_div_cancel₀ _ hC.ne']
  have h2 := hit v hv
  rw [dist_eq_norm, ← sub_apply] at h2
  calc ‖((T i - T₀) ∘L G) x‖ = ‖(T i - T₀) (G x - v) + (T i - T₀) v‖ := by
        rw [map_sub, sub_add_cancel]; rfl
    _ ≤ ε / 4 + ε / 4 := (norm_add_le _ _).trans (add_le_add h1 h2.le)
    _ = ε / 2 := by ring
