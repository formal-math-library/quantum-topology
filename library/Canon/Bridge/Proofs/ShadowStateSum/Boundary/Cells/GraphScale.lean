/-
Scaling the weights of a set of vertices from one gauge to another.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Cells.StarCollapse

/-!
# Scaling weights between gauges

Multiplying the weights at the vertices of a finite set by the quotient of two gauges of them, and
the other weights by the factor which keeps the total, carries the points where one gauge is at
most one onto those of the other.  Supports are unchanged.

## Main results

* `Canon.ShadowRow.exists_graphScale`: the scaling.
-/

noncomputable section

open Set Metric Geometry Geometry.SimplicialComplex Canon Topology

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} {Γ : Finset E}

/-- The weights at the vertices of a finite set. -/
def graphWeights (T : SimplicialComplex ℝ E) (Γ : Finset E) (y : E) (u : Γ) : ℝ :=
  bary T u y

variable {ι : Type*} [Fintype ι]

/-- A gauge: continuous, positively homogeneous, comparable to the norm on weights, and bounding
their sum below one where it is at most one. -/
structure IsGauge (N : (ι → ℝ) → ℝ) : Prop where
  continuous : Continuous N
  smul : ∀ (r : ℝ) b, 0 ≤ r → N (r • b) = r * N b
  bound : ∃ C > 0, ∀ b, (∀ u, 0 ≤ b u) → ‖b‖ ≤ C * N b ∧ N b ≤ C * ‖b‖
  sum_lt : ∀ b, (∀ u, 0 ≤ b u) → N b ≤ 1 → ∑ u, b u < 1

/-- A gauge is positive off zero. -/
theorem IsGauge.pos {N : (ι → ℝ) → ℝ} (h : IsGauge N) {b : ι → ℝ} (hb : ∀ u, 0 ≤ b u)
    (h0 : b ≠ 0) : 0 < N b := by
  obtain ⟨C, hC, hCb⟩ := h.bound
  exact pos_of_mul_pos_right ((norm_pos_iff.2 h0).trans_le (hCb b hb).1) hC.le

/-- A gauge vanishes at zero. -/
theorem IsGauge.zero {N : (ι → ℝ) → ℝ} (h : IsGauge N) : N 0 = 0 := by
  simpa using h.smul 0 0 le_rfl

/-- The weights scaled by the quotient of two gauges. -/
def gaugeRatio (N N' : (ι → ℝ) → ℝ) (b : ι → ℝ) : ι → ℝ :=
  (N b / N' b) • b

/-- The scaled weights: continuous, with the second gauge the old first, and inverse to the
scaling the other way. -/
theorem gaugeRatio_spec {N N' : (ι → ℝ) → ℝ} (h : IsGauge N) (h' : IsGauge N') :
    ContinuousOn (gaugeRatio N N') {b | ∀ u, 0 ≤ b u} ∧ ∀ b : ι → ℝ, (∀ u, 0 ≤ b u) →
      (∀ u, 0 ≤ gaugeRatio N N' b u ∧ (gaugeRatio N N' b u = 0 ↔ b u = 0)) ∧
        N' (gaugeRatio N N' b) = N b ∧ gaugeRatio N' N (gaugeRatio N N' b) = b := by
  obtain ⟨C, hC, hCb⟩ := h.bound
  obtain ⟨C', hC', hCb'⟩ := h'.bound
  refine ⟨continuousOn_smul_self (r := fun b ↦ N b / N' b) (C := C * C') (fun b hb h0 ↦
    (h.continuous.continuousAt.div h'.continuous.continuousAt (h'.pos hb h0).ne').continuousWithinAt)
    fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · rcases eq_or_ne b 0 with rfl | h0
    · rw [h.zero, zero_div, abs_zero]
      positivity
    have hN' := h'.pos hb h0
    rw [abs_of_nonneg (div_nonneg (h.pos hb h0).le hN'.le), div_le_iff₀ hN', mul_assoc]
    exact (hCb b hb).2.trans (mul_le_mul_of_nonneg_left (hCb' b hb).1 hC.le)
  · rcases eq_or_ne b 0 with rfl | h0
    · simp [gaugeRatio, h.zero, h'.zero]
    have hN := h.pos hb h0
    have hN' := h'.pos hb h0
    have hr : 0 < N b / N' b := div_pos hN hN'
    refine ⟨fun u ↦ ⟨mul_nonneg hr.le (hb u), by simp [gaugeRatio, hN.ne', hN'.ne']⟩,
      by rw [gaugeRatio, h'.smul _ _ hr.le, div_mul_cancel₀ _ hN'.ne'], ?_⟩
    simp only [gaugeRatio, h.smul _ _ hr.le, h'.smul _ _ hr.le, smul_smul,
      div_mul_cancel₀ _ hN'.ne']
    rw [show _ * _ = (1 : ℝ) by field_simp, one_smul]

/-- The point with new weights at the vertices of the set, the others scaled. -/
def graphMove (T : SimplicialComplex ℝ E) (Γ : Finset E) (c : Γ → ℝ) (y : E) : E :=
  ∑ u : Γ, c u • (u : E) + ((1 - ∑ u, c u) / (1 - ∑ u, graphWeights T Γ y u)) •
    (y - ∑ u : Γ, graphWeights T Γ y u • (u : E))

/-- The weights of the moved point. -/
theorem graphMove_spec {y : E} (hy : y ∈ T.space) {c : Γ → ℝ} (hc : ∀ u, 0 ≤ c u)
    (hc0 : ∀ u, graphWeights T Γ y u = 0 → c u = 0) (hsum : ∑ u, c u < 1)
    (hlt : ∑ u, graphWeights T Γ y u < 1) :
    graphMove T Γ c y ∈ T.space ∧ graphWeights T Γ (graphMove T Γ c y) = c ∧
      ∀ w ∉ Γ, bary T w (graphMove T Γ c y) =
        (1 - ∑ u, c u) / (1 - ∑ u, graphWeights T Γ y u) * bary T w y := by
  let d : E → ℝ := fun u ↦ if hu : u ∈ Γ then c ⟨u, hu⟩ else 0
  have hd : ∀ u : Γ, d u = c u := fun u ↦ dif_pos u.2
  set k := (1 - ∑ u, c u) / (1 - ∑ u, graphWeights T Γ y u)
  have hW : ∑ u ∈ Γ, bary T u y = ∑ u, graphWeights T Γ y u := (Finset.sum_coe_sort Γ _).symm
  have hD : ∑ u ∈ Γ, d u = ∑ u, c u := by
    rw [← Finset.sum_coe_sort Γ d]
    simp only [hd]
  have he : graphMove T Γ c y =
      ∑ u ∈ Γ, d u • u + k • (y - ∑ u ∈ Γ, bary T u y • u) := by
    rw [← Finset.sum_coe_sort Γ fun u ↦ d u • u, ← Finset.sum_coe_sort Γ fun u ↦ bary T u y • u]
    simp only [hd]
    rfl
  obtain ⟨hm, hb⟩ := bary_reweight hy (σ := Γ) (c := d) (k := k) (fun u hu ↦ hd ⟨u, hu⟩ ▸ hc _)
    (fun u hu h0 ↦ hd ⟨u, hu⟩ ▸ hc0 ⟨u, hu⟩ h0) (div_nonneg (by linarith) (by linarith))
    (by rw [hW, hD, div_mul_cancel₀ _ (by linarith : (1 : ℝ) - _ ≠ 0)]; ring)
  rw [← he] at hm hb
  exact ⟨hm, funext fun u ↦ (hb u).trans ((if_pos u.2).trans (hd u)),
    fun w hw ↦ (hb w).trans (if_neg hw)⟩

/-- **Scaling between gauges.** -/
theorem exists_graphScale [FiniteDimensional ℝ E] (hT : T.faces.Finite) {N N' : (Γ → ℝ) → ℝ}
    (h : IsGauge N) (h' : IsGauge N') (P : Set E) :
    ∃ S : E → E, ContinuousOn S {y | y ∈ T.space ∧ N (graphWeights T Γ y) ≤ 1} ∧
      BijOn S {y | y ∈ T.space ∧ N (graphWeights T Γ y) ≤ 1}
        {y | y ∈ T.space ∧ N' (graphWeights T Γ y) ≤ 1} ∧
      ∀ y ∈ T.space, N (graphWeights T Γ y) ≤ 1 →
        (N' (graphWeights T Γ (S y)) = N (graphWeights T Γ y)) ∧
          (S y ∈ vertexPlane T P ↔ y ∈ vertexPlane T P) := by
  let move : ((Γ → ℝ) → ℝ) → ((Γ → ℝ) → ℝ) → E → E := fun N N' y ↦
    graphMove T Γ (gaugeRatio N N' (graphWeights T Γ y)) y
  have hnn : ∀ y ∈ T.space, ∀ u, 0 ≤ graphWeights T Γ y u := fun y hy u ↦ bary_nonneg hy _
  have spec : ∀ {N N' : (Γ → ℝ) → ℝ}, IsGauge N → IsGauge N' → ∀ y ∈ T.space,
      N (graphWeights T Γ y) ≤ 1 → move N N' y ∈ T.space ∧
        N' (graphWeights T Γ (move N N' y)) = N (graphWeights T Γ y) ∧
        move N' N (move N N' y) = y ∧ (move N N' y ∈ vertexPlane T P ↔ y ∈ vertexPlane T P) := by
    intro N N' h h' y hy hN
    obtain ⟨hc, hcN, hinv⟩ := (gaugeRatio_spec h h').2 _ (hnn y hy)
    set b := graphWeights T Γ y
    set c := gaugeRatio N N' b
    have hlt : ∑ u, b u < 1 := h.sum_lt b (hnn y hy) hN
    have hclt : ∑ u, c u < 1 := h'.sum_lt c (fun u ↦ (hc u).1) (hcN.trans_le hN)
    obtain ⟨hm, hmw, hmo⟩ :=
      graphMove_spec hy (c := c) (fun u ↦ (hc u).1) (fun u hu ↦ (hc u).2.2 hu) hclt hlt
    refine ⟨hm, (congrArg N' hmw).trans hcN, ?_, ⟨fun hR ↦ ⟨hy, fun w hw ↦ ?_⟩,
      fun hR ↦ ⟨hm, fun w hw ↦ ?_⟩⟩⟩
    · have he : move N N' y = graphMove T Γ c y := rfl
      show graphMove T Γ (gaugeRatio N' N (graphWeights T Γ (move N N' y))) (move N N' y) = y
      rw [he, hmw, hinv]
      have hzW : ∀ u, graphWeights T Γ (graphMove T Γ c y) u = c u := congrFun hmw
      rw [graphMove]
      simp only [hzW]
      simp only [graphMove, add_sub_cancel_left, smul_smul]
      have h1 : (1 - ∑ u, b u) / (1 - ∑ u, c u) * ((1 - ∑ u, c u) / (1 - ∑ u, b u)) = 1 := by
        rw [div_mul_div_cancel₀ (sub_pos.2 hclt).ne', div_self (sub_pos.2 hlt).ne']
      rw [h1, one_smul, add_sub_cancel]
    · have := hR.2 w hw
      by_cases hwΓ : w ∈ Γ
      · rw [show bary T w (move N N' y) = c ⟨w, hwΓ⟩ from congrFun hmw ⟨w, hwΓ⟩] at this
        exact (hc ⟨w, hwΓ⟩).2.1 this
      · rw [show bary T w (move N N' y) = _ from hmo w hwΓ] at this
        exact (mul_eq_zero.1 this).resolve_left (div_pos (sub_pos.2 hclt) (sub_pos.2 hlt)).ne'
    · by_cases hwΓ : w ∈ Γ
      · rw [show bary T w (move N N' y) = c ⟨w, hwΓ⟩ from congrFun hmw ⟨w, hwΓ⟩]
        exact (hc ⟨w, hwΓ⟩).2.2 (hR.2 w hw)
      · rw [show bary T w (move N N' y) = _ from hmo w hwΓ, hR.2 w hw, mul_zero]
  refine ⟨move N N', ?_, InvOn.bijOn (f' := move N' N)
    ⟨fun y hy ↦ (spec h h' y hy.1 hy.2).2.2.1, fun y hy ↦ (spec h' h y hy.1 hy.2).2.2.1⟩
    (fun y hy ↦ ⟨(spec h h' y hy.1 hy.2).1, (spec h h' y hy.1 hy.2).2.1.trans_le hy.2⟩)
    (fun y hy ↦ ⟨(spec h' h y hy.1 hy.2).1, (spec h' h y hy.1 hy.2).2.1.trans_le hy.2⟩),
    fun y hy hN ↦ ⟨(spec h h' y hy hN).2.1, (spec h h' y hy hN).2.2.2⟩⟩
  set A := {y | y ∈ T.space ∧ N (graphWeights T Γ y) ≤ 1}
  have hb : ContinuousOn (graphWeights T Γ) A :=
    continuousOn_pi.2 fun u ↦ (continuousOn_bary hT u).mono fun y hy ↦ hy.1
  have hc : ContinuousOn (fun y ↦ gaugeRatio N N' (graphWeights T Γ y)) A :=
    (gaugeRatio_spec h h').1.comp hb fun y hy ↦ hnn y hy.1
  have hsum : ∀ {f : E → Γ → ℝ}, ContinuousOn f A →
      ContinuousOn (fun y ↦ ∑ u : Γ, f y u • (u : E)) A ∧ ContinuousOn (fun y ↦ ∑ u, f y u) A :=
    fun hf ↦ ⟨continuousOn_finsetSum _ fun u _ ↦ ((continuousOn_pi.1 hf u).smul continuousOn_const),
      continuousOn_finsetSum _ fun u _ ↦ continuousOn_pi.1 hf u⟩
  exact (hsum hc).1.add (((continuousOn_const.sub (hsum hc).2).div
    (continuousOn_const.sub (hsum hb).2) fun y hy ↦
      (sub_pos.2 (h.sum_lt _ (hnn y hy.1) hy.2)).ne').smul (continuousOn_id.sub (hsum hb).1))

end Canon.ShadowRow

end
