/-
Small changes of the coordinates of a Riemann surface.
-/
import Canon.Lemmas.BareCurves.Domains.CoordinateChange
import Canon.Lemmas.MeasurableRiemannMapping.Rescaled
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Perturbation.Basic

/-!
# Small changes of coordinates

Normalised quasiconformal maps of small dilatation are near the identity on discs.  So when the
dilatations of changes of coordinates tend to zero the changed charts tend to the given ones.

## Main definitions

* `BareCurves.CoordinateChange.small`: the filter of the changes of small dilatation.

## Main results

* `BareCurves.exists_forall_isNormalisedQC`: maps of small dilatation are near the identity.
* `BareCurves.CoordinateChange.isCoordinateLimit`: the changed charts tend to the given ones.
-/

open Filter MeasurableRiemann Metric Set StableMappingClass.Moduli Topology
open scoped ContDiff Manifold

noncomputable section

namespace BareCurves

private theorem exists_forall_symm (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k > 0, k ≤ 1 / 2 ∧ ∀ F : ℂ ≃ₜ ℂ, IsNormalisedQC k F → ∀ z, ‖z‖ ≤ R → ‖F.symm z - z‖ ≤ ε := by
  by_contra! h
  have h1 (n : ℕ) : (0 : ℝ) < 1 / (n + 2) ∧ (1 : ℝ) / (n + 2) ≤ 1 / 2 :=
    ⟨by positivity, one_div_le_one_div_of_le two_pos (by linarith [n.cast_nonneg (α := ℝ)])⟩
  choose F hF z hz hFz using fun n : ℕ => h _ (h1 n).1 (h1 n).2
  choose μ p hμ hb hp using fun n => (hF n).exists_coefficient
  have hlim : ∀ᵐ w, Tendsto (fun n => μ n w) atTop (𝓝 0) := by
    filter_upwards [MeasureTheory.ae_all_iff.2 hb] with w hw
    refine squeeze_zero_norm hw ?_
    have h2 := (tendsto_add_atTop_iff_nat (f := fun n : ℕ => (1 : ℝ) / n) 2).2
      tendsto_one_div_atTop_nhds_zero_nat
    simpa using h2
  have h3 := tendsto_id_of_coefficients (k := 1 / 2) (by norm_num) (by norm_num) hμ
    (fun n => (hb n).mono fun w hw => hw.trans (h1 n).2) hlim (fun n => (hF n).map_zero)
    (fun n => (hF n).map_one) hp
  obtain ⟨a, ha, φ, hφ, hφa⟩ := (isCompact_closedBall (0 : ℂ) R).tendsto_subseq
    fun n => mem_closedBall_zero_iff.2 (hz n)
  obtain ⟨δ, hδ, hδF⟩ := Kleinian.Teichmueller.exists_forall_norm_sub_le_of_isNormalisedQC
    (k := 1 / 2) (by norm_num) (by norm_num) R (ε := ε / 3) (by positivity)
  obtain ⟨n, hn1, hn2⟩ := ((Metric.tendsto_nhds.1 hφa _ (lt_min hδ (show 0 < ε / 3 by positivity))
    ).and (Metric.tendsto_nhds.1 ((h3 a).comp hφ.tendsto_atTop) (ε / 3) (by positivity))).exists
  have h4 := hδF _ (((hF (φ n)).mono (h1 (φ n)).2).symm (by norm_num) (by norm_num)) (z (φ n)) a
    (hz _) ((dist_eq_norm _ _).symm.trans_le (hn1.le.trans (min_le_left _ _)))
  have h5 := hn1.trans_le (min_le_right _ _)
  simp only [Function.comp_apply, dist_eq_norm] at hn2 h5
  have h6 := hFz (φ n)
  have h7 : (F (φ n)).symm (z (φ n)) - z (φ n) = ((F (φ n)).symm (z (φ n)) - (F (φ n)).symm a) +
    ((F (φ n)).symm a - a) - (z (φ n) - a) := by ring
  rw [h7] at h6
  linarith [norm_sub_le ((F (φ n)).symm (z (φ n)) - (F (φ n)).symm a + ((F (φ n)).symm a - a))
    (z (φ n) - a), norm_add_le ((F (φ n)).symm (z (φ n)) - (F (φ n)).symm a)
    ((F (φ n)).symm a - a)]

/-- **Normalised quasiconformal maps of small dilatation are near the identity**, with their
inverses, on a disc. -/
theorem exists_forall_isNormalisedQC (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k > 0, ∀ F : ℂ ≃ₜ ℂ, IsNormalisedQC k F → ∀ z, ‖z‖ ≤ R →
      ‖F z - z‖ ≤ ε ∧ ‖F.symm z - z‖ ≤ ε := by
  obtain ⟨k, hk, hk2, h⟩ := exists_forall_symm R hε
  exact ⟨k, hk, fun F hF z hz => ⟨h _ (hF.symm hk.le (by linarith)) z hz, h F hF z hz⟩⟩

namespace CoordinateChange

variable (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The changes of coordinates of **small dilatation**. -/
def small : Filter (CoordinateChange X) :=
  ⨅ k ∈ Ioi (0 : ℝ), 𝓟 {c | ∀ x, IsNormalisedQC k (c.map x)}

variable {X}

theorem eventually_small_iff {p : CoordinateChange X → Prop} :
    (∀ᶠ c in small X, p c) ↔ ∃ k > 0, ∀ c : CoordinateChange X,
      (∀ x, IsNormalisedQC k (c.map x)) → p c := by
  refine (mem_biInf_of_directed ?_ ⟨1, one_pos⟩).trans ?_
  · exact fun a ha b hb => ⟨min a b, mem_Ioi.2 (lt_min ha hb), principal_mono.2 fun c hc x =>
      (hc x).mono (min_le_left _ _), principal_mono.2 fun c hc x => (hc x).mono (min_le_right _ _)⟩
  · simp only [mem_principal]
    rfl

/-- The homeomorphisms of a small change are near the identity on a disc. -/
theorem eventually_norm_sub_le (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in small X, ∀ x z, ‖z‖ ≤ R → ‖c.map x z - z‖ ≤ ε ∧ ‖(c.map x).symm z - z‖ ≤ ε := by
  obtain ⟨k, hk, h⟩ := exists_forall_isNormalisedQC R hε
  exact eventually_small_iff.2 ⟨k, hk, fun c hc x => h _ (hc x)⟩

/-- **The changed charts tend to the given ones.** -/
theorem isCoordinateLimit [IsManifold 𝓘(ℂ) ω X] [T2Space X] (x : X) {r : ℝ} (hr : 0 < r)
    (h : closedBall (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target) :
    IsCoordinateLimit (small X) (fun c => c.toSurface) (chartAt ℂ x) (chartAt ℂ x x) r
      fun c => c.chart x where
  mem_atlas := IsManifold.chart_mem_maximalAtlas x
  pos := hr
  subset_target := h
  eventually_chart := by
    filter_upwards [eventually_norm_sub_le (‖chartAt ℂ x x‖ + r) (show 0 < r / 4 by positivity)]
      with c hc
    have h1 (w : ℂ) (hw : w ∈ ball (chartAt ℂ x x) (r / 2)) :
        (c.map x).symm w ∈ ball (chartAt ℂ x x) r := by
      rw [mem_ball_iff_norm] at hw ⊢
      have h2 := (hc x w (by linarith [norm_le_norm_add_norm_sub' w (chartAt ℂ x x)])).2
      linarith [norm_sub_le_norm_sub_add_norm_sub ((c.map x).symm w) w (chartAt ℂ x x)]
    refine ⟨IsManifold.subset_maximalAtlas (mem_range_self x), fun w hw =>
      (chartAt ℂ x).map_target (h (ball_subset_closedBall hw)), fun w hw =>
      h (ball_subset_closedBall (h1 w hw)), ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, mem_image_of_mem _ (h1 w hw), rfl⟩
  tendsto := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [eventually_norm_sub_le (‖chartAt ℂ x x‖ + r) (half_pos hε)] with c hc w hw
    have h1 : w ∈ (chartAt ℂ x).target := h (ball_subset_closedBall hw)
    have h2 := mem_ball_iff_norm.1 hw
    rw [chart_apply, (chartAt ℂ x).right_inv h1, dist_comm, dist_eq_norm]
    exact ((hc x w (by linarith [norm_le_norm_add_norm_sub' w (chartAt ℂ x x)])).1).trans_lt
      (half_lt_self hε)

end CoordinateChange

end BareCurves

end
