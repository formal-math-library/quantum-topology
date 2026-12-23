/-
Closeness to a spliced pair in joined charts.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.ChartUniform
import Canon.Lemmas.FloerAnalysis.GLUA.Spliced
import Canon.Lemmas.FloerAnalysis.GLUB.GluedChart
import Canon.Lemmas.FloerAnalysis.GLUB.Neighbourhood

/-!
# Closeness to a spliced pair

In two joined chart families two pieces are sections `ξ₁`, `ξ₂` that tend to zero at the joined
end, and `preSection T` is their spliced section at the neck length `T`.  For large `T` the glued
family turns sections uniformly near it into maps uniformly near the splice of the pieces at the
times `-T` and `T`, and conversely a map near that splice lies in the target of the glued family
with chart values uniformly near it.  So existence and uniqueness of small zeros are existence
and uniqueness of trajectories near the broken pair.

## Main statements

* `FloerAnalysis.GLUA.exists_dist_glue_splice_le`: sections near the spliced one.
* `FloerAnalysis.GLUA.exists_dist_preSection_le`: maps near the splice.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter
open HeegaardFloer (strip realVectors)

noncomputable section

namespace FloerAnalysis.GLUA

open GLUB

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ : Set X}
  {x y z : X} {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}
  {ξ₁ ξ₂ : ℝ × ℝ → Fin d → ℂ} {f₁ f₂ : Icc (0 : ℝ) 1 → ℝ → X}

/-- The two sections moved apart by `T`, cut off and added. -/
def preSection {V : Type*} [AddCommGroup V] [Module ℝ V] (T : ℝ) (ξ₁ ξ₂ : ℝ × ℝ → V)
    (q : ℝ × ℝ) : V :=
  leftCutoff q.2 • ξ₁ (q + (0, T)) + rightCutoff q.2 • ξ₂ (q + (0, -T))

/-- Up to the time zero the spliced section is the first one, moved, up to its size in the last
two units of time; afterwards it is the second. -/
theorem norm_preSection_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ξ₁ ξ₂ : ℝ × ℝ → V} (T : ℝ) (q : ℝ × ℝ) :
    (q.2 ≤ 0 → ‖preSection T ξ₁ ξ₂ q‖ ≤ ‖ξ₁ (q + (0, T))‖ ∧
      ‖preSection T ξ₁ ξ₂ q - ξ₁ (q + (0, T))‖ ≤
        if q.2 ≤ -2 then 0 else ‖ξ₁ (q + (0, T))‖) ∧
    (0 ≤ q.2 → ‖preSection T ξ₁ ξ₂ q‖ ≤ ‖ξ₂ (q + (0, -T))‖ ∧
      ‖preSection T ξ₁ ξ₂ q - ξ₂ (q + (0, -T))‖ ≤
        if 2 ≤ q.2 then 0 else ‖ξ₂ (q + (0, -T))‖) := by
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · have h : preSection T ξ₁ ξ₂ q = leftCutoff q.2 • ξ₁ (q + (0, T)) := by
      rw [preSection, rightCutoff_eq_zero (hq.trans zero_le_one), zero_smul, add_zero]
    have hd : preSection T ξ₁ ξ₂ q - ξ₁ (q + (0, T)) =
        -(Real.smoothTransition (q.2 + 2) • ξ₁ (q + (0, T))) := by
      rw [h, leftCutoff]; module
    refine ⟨?_, ?_⟩
    · rw [h, norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (isCutoff_leftCutoff.abs_le_one _)
    · rw [hd, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.smoothTransition.nonneg _)]
      split_ifs with h2
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
      · exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  · have h : preSection T ξ₁ ξ₂ q = rightCutoff q.2 • ξ₂ (q + (0, -T)) := by
      rw [preSection, leftCutoff_eq_zero (by linarith), zero_smul, zero_add]
    have hd : preSection T ξ₁ ξ₂ q - ξ₂ (q + (0, -T)) =
        -((1 - rightCutoff q.2) • ξ₂ (q + (0, -T))) := by
      rw [h]; module
    have h0 : 0 ≤ 1 - rightCutoff q.2 := by
      linarith [Real.smoothTransition.le_one (q.2 - 1),
        show rightCutoff q.2 = Real.smoothTransition (q.2 - 1) from rfl]
    refine ⟨?_, ?_⟩
    · rw [h, norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (isCutoff_rightCutoff.abs_le_one _)
    · rw [hd, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
      split_ifs with h2
      · rw [rightCutoff, Real.smoothTransition.one_of_one_le (by linarith), sub_self, zero_mul]
      · refine mul_le_of_le_one_left (norm_nonneg _) ?_
        linarith [Real.smoothTransition.nonneg (q.2 - 1),
          show rightCutoff q.2 = Real.smoothTransition (q.2 - 1) from rfl]

/-- When two sections tend to zero at the joined end, for large `T` the spliced section is
uniformly close to the moved ones on their halves. -/
theorem exists_norm_preSection_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ξ₁ ξ₂ : ℝ × ℝ → V}
    (hs₁ : ∀ δ > 0, ∃ R', ∀ q ∈ strip, R' ≤ q.2 → ‖ξ₁ q‖ ≤ δ)
    (hs₂ : ∀ δ > 0, ∃ R', ∀ q ∈ strip, q.2 ≤ -R' → ‖ξ₂ q‖ ≤ δ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T₀, ∀ T > T₀, ∀ q ∈ strip,
      (q.2 ≤ 0 → ‖preSection T ξ₁ ξ₂ q - ξ₁ (q + (0, T))‖ ≤ δ) ∧
      (0 ≤ q.2 → ‖preSection T ξ₁ ξ₂ q - ξ₂ (q + (0, -T))‖ ≤ δ) := by
  obtain ⟨R₁, h₁⟩ := hs₁ δ hδ
  obtain ⟨R₂, h₂⟩ := hs₂ δ hδ
  refine ⟨|R₁| + |R₂| + 2, fun T hT q hq => ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine (((norm_preSection_sub_le T q).1 h).2).trans ?_
    split_ifs with h'
    · exact hδ.le
    · exact h₁ _ ⟨by simpa using hq.1, mem_univ _⟩
        (by simp only [Prod.snd_add]; linarith [le_abs_self R₁, abs_nonneg R₂, not_le.1 h'])
  · refine (((norm_preSection_sub_le T q).2 h).2).trans ?_
    split_ifs with h'
    · exact hδ.le
    · exact h₂ _ ⟨by simpa using hq.1, mem_univ _⟩
        (by simp only [Prod.snd_add]; linarith [le_abs_self R₂, abs_nonneg R₁, not_le.1 h'])

/-- Sections uniformly near the spliced one give maps uniformly near the splice of the pieces. -/
theorem exists_dist_glue_splice_le
    (hJ : IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
    (hb₁ : ∀ q ∈ strip, ‖ξ₁ q‖ ≤ r) (hb₂ : ∀ q ∈ strip, ‖ξ₂ q‖ ≤ r)
    (hs₁ : ∀ δ > 0, ∃ R', ∀ q ∈ strip, R' ≤ q.2 → ‖ξ₁ q‖ ≤ δ)
    (hs₂ : ∀ δ > 0, ∃ R', ∀ q ∈ strip, q.2 ≤ -R' → ‖ξ₂ q‖ ≤ δ)
    (hf₁ : ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), f₁ s t = Φ₁ (((s : ℝ), t), ξ₁ ((s : ℝ), t)))
    (hf₂ : ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), f₂ s t = Φ₂ (((s : ℝ), t), ξ₂ ((s : ℝ), t)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m > 0, ∃ T₀, ∀ T > T₀, ∀ η : ℝ × ℝ → Fin d → ℂ, (∀ q ∈ strip, ‖η q‖ ≤ m) →
      ∀ (s : Icc (0 : ℝ) 1) (t : ℝ),
        preSection T ξ₁ ξ₂ ((s : ℝ), t) + η ((s : ℝ), t) ∈ ball (0 : Fin d → ℂ) ρ ∧
        dist (glueTime T Φ₁ Φ₂ (((s : ℝ), t), preSection T ξ₁ ξ₂ ((s : ℝ), t) + η ((s : ℝ), t)))
          (splice f₁ f₂ (-T) T s t) ≤ ε := by
  obtain ⟨r', hr', hr'ρ⟩ := exists_between hr
  obtain ⟨δ₁, hδ₁, H₁⟩ := exists_dist_chart_le hJ.fst hr'ρ hε
  obtain ⟨δ₂, hδ₂, H₂⟩ := exists_dist_chart_le hJ.snd hr'ρ hε
  set m := min (min δ₁ δ₂ / 3) (r' - r)
  have hm : 0 < m := lt_min (by positivity) (sub_pos.2 hr')
  obtain ⟨T₀, hT₀⟩ := exists_norm_preSection_sub_le hs₁ hs₂ hm
  refine ⟨m, hm, T₀, fun T hT η hη s t => ?_⟩
  have hst : (((s : ℝ), t) : ℝ × ℝ) ∈ strip := ⟨s.2, mem_univ _⟩
  have hm1 : m ≤ min δ₁ δ₂ / 3 := min_le_left _ _
  have hm2 : m ≤ r' - r := min_le_right _ _
  have hη' := hη _ hst
  simp only [glueTime, GLUB.splice, neg_add_cancel, zero_div, sub_neg_eq_add]
  rcases le_or_gt t 0 with h0 | h0
  · have hp : (((s : ℝ), t) : ℝ × ℝ) + (0, T) = ((s : ℝ), t + T) := by simp
    have hq : (((s : ℝ), t + T) : ℝ × ℝ) ∈ strip := ⟨s.2, mem_univ _⟩
    have hd := ((hT₀ T hT _ hst).1 h0)
    have hn := ((norm_preSection_sub_le (ξ₁ := ξ₁) (ξ₂ := ξ₂) T ((s : ℝ), t)).1 h0).1
    rw [hp] at hd hn
    have hv : ‖preSection T ξ₁ ξ₂ ((s : ℝ), t) + η ((s : ℝ), t)‖ ≤ r' :=
      (norm_add_le _ _).trans (by linarith [hb₁ _ hq])
    refine ⟨mem_ball_zero_iff.2 (hv.trans_lt hr'ρ), ?_⟩
    rw [if_pos h0, if_pos h0, hp, hf₁]
    refine H₁ _ hq _ (mem_closedBall_zero_iff.2 hv) _
      (mem_closedBall_zero_iff.2 ((hb₁ _ hq).trans hr'.le)) ?_
    rw [dist_eq_norm, add_sub_right_comm]
    exact (norm_add_le _ _).trans_lt (by linarith [min_le_left δ₁ δ₂])
  · have hp : (((s : ℝ), t) : ℝ × ℝ) + (0, -T) = ((s : ℝ), t - T) := by simp [sub_eq_add_neg]
    have hq : (((s : ℝ), t - T) : ℝ × ℝ) ∈ strip := ⟨s.2, mem_univ _⟩
    have hd := ((hT₀ T hT _ hst).2 h0.le)
    have hn := ((norm_preSection_sub_le (ξ₁ := ξ₁) (ξ₂ := ξ₂) T ((s : ℝ), t)).2 h0.le).1
    rw [hp] at hd hn
    have hv : ‖preSection T ξ₁ ξ₂ ((s : ℝ), t) + η ((s : ℝ), t)‖ ≤ r' :=
      (norm_add_le _ _).trans (by linarith [hb₂ _ hq])
    refine ⟨mem_ball_zero_iff.2 (hv.trans_lt hr'ρ), ?_⟩
    rw [if_neg (not_le.2 h0), if_neg (not_le.2 h0), hp, hf₂]
    refine H₂ _ hq _ (mem_closedBall_zero_iff.2 hv) _
      (mem_closedBall_zero_iff.2 ((hb₂ _ hq).trans hr'.le)) ?_
    rw [dist_eq_norm, add_sub_right_comm]
    exact (norm_add_le _ _).trans_lt (by linarith [min_le_right δ₁ δ₂])

/-- Maps near the splice of the pieces have chart values uniformly near the spliced section. -/
theorem exists_dist_preSection_le
    (hJ : IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hr : r < ρ)
    (hb₁ : ∀ q ∈ strip, ‖ξ₁ q‖ ≤ r) (hb₂ : ∀ q ∈ strip, ‖ξ₂ q‖ ≤ r)
    (hs₁ : ∀ δ > 0, ∃ R', ∀ q ∈ strip, R' ≤ q.2 → ‖ξ₁ q‖ ≤ δ)
    (hs₂ : ∀ δ > 0, ∃ R', ∀ q ∈ strip, q.2 ≤ -R' → ‖ξ₂ q‖ ≤ δ)
    (hf₁ : ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), f₁ s t = Φ₁ (((s : ℝ), t), ξ₁ ((s : ℝ), t)))
    (hf₂ : ∀ (s : Icc (0 : ℝ) 1) (t : ℝ), f₂ s t = Φ₂ (((s : ℝ), t), ξ₂ ((s : ℝ), t)))
    {m : ℝ} (hm : 0 < m) :
    ∃ ε > 0, ∃ T₀, ∀ T > T₀, ∀ u : Icc (0 : ℝ) 1 → ℝ → X,
      (∀ s t, dist (u s t) (splice f₁ f₂ (-T) T s t) ≤ ε) → ∀ (s : Icc (0 : ℝ) 1) (t : ℝ),
        ((((s : ℝ), t) : ℝ × ℝ), u s t) ∈ glueSet T R W₁ W₂ ∧
        glueTime T Φ₁ Φ₂ (((s : ℝ), t), glueTime T Ψ₁ Ψ₂ (((s : ℝ), t), u s t)) = u s t ∧
        ‖glueTime T Ψ₁ Ψ₂ (((s : ℝ), t), u s t) - preSection T ξ₁ ξ₂ ((s : ℝ), t)‖ ≤ m := by
  obtain ⟨ε₁, hε₁, H₁⟩ := exists_dist_inverse_le hJ.fst hr (half_pos hm)
  obtain ⟨ε₂, hε₂, H₂⟩ := exists_dist_inverse_le hJ.snd hr (half_pos hm)
  obtain ⟨T₀, hT₀⟩ := exists_norm_preSection_sub_le hs₁ hs₂ (half_pos hm)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, max T₀ R, fun T hT u hu s t => ?_⟩
  obtain ⟨hT₀', hTR⟩ := max_lt_iff.1 hT
  have hst : (((s : ℝ), t) : ℝ × ℝ) ∈ strip := ⟨s.2, mem_univ _⟩
  have hd := hu s t
  simp only [glueTime, GLUB.splice, neg_add_cancel, zero_div, sub_neg_eq_add] at hd ⊢
  rcases le_or_gt t 0 with h0 | h0
  · have hp : (((s : ℝ), t) : ℝ × ℝ) + (0, T) = ((s : ℝ), t + T) := by simp
    have hq : (((s : ℝ), t + T) : ℝ × ℝ) ∈ strip := ⟨s.2, mem_univ _⟩
    rw [if_pos h0, hf₁] at hd
    obtain ⟨hW, hv⟩ := H₁ _ hq _ (mem_closedBall_zero_iff.2 (hb₁ _ hq)) _
      (hd.trans (min_le_left _ _))
    rw [if_pos h0, if_pos h0, hp]
    refine ⟨Or.inl ⟨by simp only; linarith, by rw [hp]; exact hW⟩, (hJ.fst.right_inv _ hW).2, ?_⟩
    have hpre := (hT₀ T hT₀' _ hst).1 h0
    rw [hp, norm_sub_rev] at hpre
    rw [dist_eq_norm] at hv
    exact (norm_sub_le_norm_sub_add_norm_sub _ (ξ₁ ((s : ℝ), t + T)) _).trans (by linarith)
  · have hp : (((s : ℝ), t) : ℝ × ℝ) + (0, -T) = ((s : ℝ), t - T) := by simp [sub_eq_add_neg]
    have hq : (((s : ℝ), t - T) : ℝ × ℝ) ∈ strip := ⟨s.2, mem_univ _⟩
    rw [if_neg (not_le.2 h0), hf₂] at hd
    obtain ⟨hW, hv⟩ := H₂ _ hq _ (mem_closedBall_zero_iff.2 (hb₂ _ hq)) _
      (hd.trans (min_le_right _ _))
    rw [if_neg (not_le.2 h0), if_neg (not_le.2 h0), hp]
    refine ⟨Or.inr ⟨by simp only; linarith, by rw [hp]; exact hW⟩, (hJ.snd.right_inv _ hW).2, ?_⟩
    have hpre := (hT₀ T hT₀' _ hst).2 h0.le
    rw [hp, norm_sub_rev] at hpre
    rw [dist_eq_norm] at hv
    exact (norm_sub_le_norm_sub_add_norm_sub _ (ξ₂ ((s : ℝ), t - T)) _).trans (by linarith)

end FloerAnalysis.GLUA
