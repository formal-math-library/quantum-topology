import Canon.Lemmas.Covering.EquivariantChart
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Radial homeomorphisms

An increasing bijection of the real line that fixes `0` stretches the rays of a normed space.  With
such homeomorphisms, an open embedding of a normed space in itself is corrected outside a ball so
that the image of a larger ball contains a given compact set.

## Main definitions

* `Disproofs.radialHomeomorph`: the homeomorphism of an increasing bijection.

## Main results

* `Disproofs.exists_homeomorph_eqOn_closedBall`: the correction of an open embedding.
-/

open Set Metric Filter Topology

namespace Disproofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The stretch of the rays by an increasing bijection `G` of the real line. -/
noncomputable def radialMap (G : ℝ ≃o ℝ) (x : E) : E := (G ‖x‖ / ‖x‖) • x

variable {G : ℝ ≃o ℝ}

/-- The norm of the image of a point under a stretch of the rays. -/
theorem norm_radialMap (hG : G 0 = 0) (x : E) : ‖radialMap G x‖ = G ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [radialMap, hG]
  · have h : 0 ≤ G ‖x‖ := by
      rw [← hG]
      exact G.monotone (norm_nonneg x)
    rw [radialMap, norm_smul, norm_div, norm_norm, Real.norm_of_nonneg h,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx)]

/-- The stretch by an increasing bijection undoes the one by its inverse. -/
theorem radialMap_radialMap_symm (hG : G 0 = 0) (x : E) :
    radialMap G (radialMap G.symm x) = x := by
  have hG' : G.symm 0 = 0 := by rw [OrderIso.symm_apply_eq, hG]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [radialMap]
  · have h : G.symm ‖x‖ ≠ 0 := by
      rw [← hG', Ne, EmbeddingLike.apply_eq_iff_eq]
      exact norm_ne_zero_iff.2 hx
    rw [radialMap, norm_radialMap hG', OrderIso.apply_symm_apply, radialMap, smul_smul,
      div_mul_div_cancel₀ h, div_self (norm_ne_zero_iff.2 hx), one_smul]

/-- A stretch of the rays is continuous. -/
theorem continuous_radialMap (hG : G 0 = 0) : Continuous (radialMap G : E → E) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [ContinuousAt, show radialMap G (0 : E) = 0 by simp [radialMap],
      tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_radialMap hG]
    have h : ContinuousAt (fun x : E => G ‖x‖) 0 := (G.continuous.comp continuous_norm).continuousAt
    simpa [ContinuousAt, hG] using h
  · exact ((G.continuous.comp continuous_norm).continuousAt.div continuous_norm.continuousAt
      (norm_ne_zero_iff.2 hx)).smul continuousAt_id

/-- The homeomorphism that stretches the rays by an increasing bijection of the real line. -/
noncomputable def radialHomeomorph (G : ℝ ≃o ℝ) (hG : G 0 = 0) : E ≃ₜ E where
  toFun := radialMap G
  invFun := radialMap G.symm
  left_inv := radialMap_radialMap_symm (G := G.symm) (by rw [OrderIso.symm_apply_eq, hG])
  right_inv := radialMap_radialMap_symm hG
  continuous_toFun := continuous_radialMap hG
  continuous_invFun := continuous_radialMap (by rw [OrderIso.symm_apply_eq, hG])

/-- An increasing bijection that shrinks an interval into a small one and is the identity from a
larger interval on. -/
theorem exists_orderIso_shrink {η r r' : ℝ} (hη : 0 < η) (hr : 0 < r) (hrr' : r < r') :
    ∃ G : ℝ ≃o ℝ, G 0 = 0 ∧ G r ≤ η ∧ ∀ t, r' ≤ t → G t = t := by
  have hd : 0 < r' - r := sub_pos.2 hrr'
  have ha : 0 < η / r := div_pos hη hr
  have hb : 1 ≤ r' / (r' - r) := (one_le_div hd).2 (by linarith)
  let f : ℝ → ℝ := fun t => min (max (η / r * t) (r' - r' / (r' - r) * (r' - t))) t
  have hf : ∀ t, r' ≤ t → f t = t := fun t ht =>
    min_eq_right (le_max_of_le_right (by nlinarith))
  have hm : StrictMono f := fun s t h => min_lt_min (max_lt_max
    (mul_lt_mul_of_pos_left h ha) (by nlinarith)) h
  have hc : Continuous f := by fun_prop
  have hs : Function.Surjective f := hc.surjective
    (tendsto_id.congr' ((eventually_ge_atTop r').mono fun t ht => (hf t ht).symm))
    (tendsto_atBot_mono (fun t => min_le_right _ _) tendsto_id)
  refine ⟨hm.orderIsoOfSurjective f hs, ?_, ?_, hf⟩
  · change min (max (η / r * 0) (r' - r' / (r' - r) * (r' - 0))) 0 = 0
    rw [mul_zero, max_eq_left (by nlinarith), min_self]
  · refine (min_le_left _ _).trans (max_le (div_mul_cancel₀ _ hr.ne').le ?_)
    rw [div_mul_cancel₀ _ hd.ne', sub_self]
    exact hη.le

/-- An increasing bijection that is the identity up to `δ` and moves `ε` beyond `R`. -/
theorem exists_orderIso_stretch {δ ε : ℝ} (hδε : δ < ε) (R : ℝ) :
    ∃ G : ℝ ≃o ℝ, (∀ t, t ≤ δ → G t = t) ∧ R ≤ G ε := by
  have hd : 0 < ε - δ := sub_pos.2 hδε
  let κ : ℝ := max 1 ((R - δ) / (ε - δ))
  have hκ : 1 ≤ κ := le_max_left _ _
  let f : ℝ → ℝ := fun t => max t (δ + κ * (t - δ))
  have hf : ∀ t, t ≤ δ → f t = t := fun t ht => max_eq_left (by nlinarith)
  have hm : StrictMono f := fun s t h => max_lt_max h (by nlinarith)
  have hc : Continuous f := by fun_prop
  have hs : Function.Surjective f := hc.surjective
    (tendsto_atTop_mono (fun t => le_max_left _ _) tendsto_id)
    (tendsto_id.congr' ((eventually_le_atBot δ).mono fun t ht => (hf t ht).symm))
  refine ⟨hm.orderIsoOfSurjective f hs, hf, le_max_of_le_right ?_⟩
  have := mul_le_mul_of_nonneg_right (le_max_right 1 ((R - δ) / (ε - δ))) hd.le
  rw [div_mul_cancel₀ _ hd.ne'] at this
  linarith

/-- A stretch of the rays fixes the points whose norm it fixes. -/
theorem radialMap_eq_self {x : E} (h : G ‖x‖ = ‖x‖) : radialMap G x = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [radialMap]
  · rw [radialMap, h, div_self (norm_ne_zero_iff.2 hx), one_smul]

/-- An open embedding of a normed space in itself can be corrected outside a ball, by a
homeomorphism, so that the image of a larger ball contains a given compact set. -/
theorem exists_homeomorph_eqOn_closedBall [ProperSpace E] {j : E → E} (hj : IsOpenEmbedding j)
    {r r' : ℝ} (hr : 0 < r) (hrr' : r < r') {C : Set E} (hC : IsCompact C) :
    ∃ ψ : E ≃ₜ E, (∀ x ∈ closedBall 0 r, ψ (j x) = j x) ∧ C ⊆ (ψ ∘ j) '' ball 0 r' := by
  obtain ⟨ε, hε, hεr⟩ := Metric.isOpen_iff.1 (hj.isOpenMap _ isOpen_ball) (j 0)
    ⟨0, mem_ball_self (hr.trans hrr'), rfl⟩
  obtain ⟨η, hη, hηε⟩ := Metric.continuousAt_iff.1 (hj.continuous.continuousAt (x := (0 : E)))
    (ε / 2) (half_pos hε)
  obtain ⟨G, hG, hGr, hGr'⟩ := exists_orderIso_shrink (half_pos hη) hr hrr'
  let c : range j ≃ₜ E := hj.isEmbedding.toHomeomorph.symm
  let σ : E ≃ₜ E := radialHomeomorph G hG
  let s : E ≃ₜ E := Homeomorph.chartExtendHomeomorph hj.isOpen_range c
    (isCompact_closedBall (0 : E) r') σ fun x hx => radialMap_eq_self (hGr' _ (by
      simpa using (not_le.1 fun h => hx (by simpa using h)).le))
  have hs (x : E) : s (j x) = j (σ x) :=
    (Homeomorph.chartExtend_coe c σ ⟨j x, x, rfl⟩).trans
      (congrArg (fun y => j (σ y)) (hj.isEmbedding.toHomeomorph.symm_apply_apply x))
  obtain ⟨R, hR⟩ := (hC.image s.continuous).isBounded.subset_closedBall (j 0)
  obtain ⟨G', hG', hG'R⟩ := exists_orderIso_stretch (half_lt_self hε) (R + 1)
  have hG'0 : G' 0 = 0 := hG' 0 (half_pos hε).le
  let φ : E ≃ₜ E := ((Homeomorph.addRight (-(j 0))).trans (radialHomeomorph G' hG'0)).trans
    (Homeomorph.addRight (j 0))
  refine ⟨(s.trans φ).trans s.symm, fun x hx => ?_, fun y hy => ?_⟩
  · have h1 : ‖σ x‖ < η := by
      have := (norm_radialMap hG x).trans_le (G.monotone (mem_closedBall_zero_iff.1 hx))
      exact this.trans_lt (by linarith)
    have h2 : ‖j (σ x) + -j 0‖ ≤ ε / 2 := by
      rw [← sub_eq_add_neg, ← dist_eq_norm]
      exact (hηε (by rwa [dist_zero_right])).le
    have h3 : φ (s (j x)) = s (j x) := by
      rw [hs]
      change radialMap G' (j (σ x) + -j 0) + j 0 = j (σ x)
      rw [radialMap_eq_self (hG' _ h2), neg_add_cancel_right]
    exact (congrArg s.symm h3).trans (s.symm_apply_apply _)
  · have h1 : φ.symm (s y) ∈ ball (j 0) ε := by
      have h2 : ‖s y + -j 0‖ ≤ R := by
        rw [← sub_eq_add_neg, ← dist_eq_norm]
        exact hR ⟨y, hy, rfl⟩
      have h3 : φ.symm (s y) - j 0 = radialMap G'.symm (s y + -j 0) := by
        change radialMap G'.symm (s y + -j 0) + - -j 0 - j 0 = _
        rw [neg_neg, add_sub_cancel_right]
      rw [mem_ball, dist_eq_norm, h3, norm_radialMap (by rw [OrderIso.symm_apply_eq, hG'0]),
        ← G'.lt_iff_lt, OrderIso.apply_symm_apply]
      linarith
    obtain ⟨x', hx', hx'y⟩ := hεr h1
    refine ⟨σ.symm x', ?_, ?_⟩
    · rw [mem_ball_zero_iff]
      change ‖radialMap G.symm x'‖ < r'
      rw [norm_radialMap (by rw [OrderIso.symm_apply_eq, hG]), ← G.lt_iff_lt,
        OrderIso.apply_symm_apply, hGr' r' le_rfl]
      exact mem_ball_zero_iff.1 hx'
    · change s.symm (φ (s (j (σ.symm x')))) = y
      rw [hs, σ.apply_symm_apply, hx'y, φ.apply_symm_apply, s.symm_apply_apply]

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
