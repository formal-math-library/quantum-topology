/-
The gradient of holomorphic curves near a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Basic
import Canon.Lemmas.EmbeddedContact.Regularity.SmallImage

/-!
# The gradient of holomorphic curves near a closed orbit

Let a holomorphic curve on a disc of radius `r` stay close to a closed orbit, with a small variation
of the angle.  Then its gradient at the centre is at most a multiple of `1 / r`, whatever its energy
is.  By Hofer's lemma a larger gradient gives a holomorphic map of the disc of radius one whose
gradient is `1` at the centre and at most `2` elsewhere.  Its second derivatives are bounded, so the
derivative of the part normal to the height is small, and by the equation the whole derivative is.

## Main result

* `EmbeddedContact.Ends.exists_norm_fderiv_le`: the bound.
-/

open Complex Set Metric FloerAnalysis
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} (hK : IsTubeStructure K)
include hK

namespace IsTubeStructure

/-- The structure is periodic in the angle. -/
theorem sub_int (n : ℤ) (θ : ℝ) (w : ℂ) : K (θ - n, w) = K (θ, w) := by
  have h : Function.Periodic (fun θ => K (θ, w)) 1 := fun θ => hK.periodic θ w
  simpa using h.sub_int_mul_eq n (x := θ)

/-- **Near the orbit** the structure is close to that of the cylinder. -/
theorem exists_norm_sub_le {η : ℝ} (hη : 0 < η) : ∃ ε > 0, ∀ p : ℝ × ℂ, ‖p.2‖ ≤ ε →
    ‖K p - K (p.1, 0)‖ ≤ η := by
  have h : UniformContinuousOn K (Icc 0 1 ×ˢ closedBall 0 1) :=
    (isCompact_Icc.prod (isCompact_closedBall 0 1)).uniformContinuousOn_of_continuous
      hK.contDiff.continuous.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 h η hη
  refine ⟨min (δ / 2) 1, lt_min (half_pos hδ) one_pos, fun p hp => ?_⟩
  have h1 := h (p.1 - ⌊p.1⌋, p.2) ⟨⟨Int.fract_nonneg p.1, (Int.fract_lt_one p.1).le⟩,
    mem_closedBall_zero_iff.2 (hp.trans (min_le_right _ _))⟩ (p.1 - ⌊p.1⌋, 0)
    ⟨⟨Int.fract_nonneg p.1, (Int.fract_lt_one p.1).le⟩, mem_closedBall_self zero_le_one⟩ (by
      rw [Prod.dist_eq, dist_self, dist_zero_right]
      exact max_lt hδ ((hp.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)))
  rw [hK.sub_int, hK.sub_int, dist_eq_norm] at h1
  exact h1.le

/-- The structure over the orbit. -/
theorem apply_zero (θ : ℝ) (v : ℝ × ℝ × ℂ) : K (θ, 0) v = (-v.2.1, v.1, I * v.2.2) := by
  have h1 : K (θ, 0) (0, 1, 0) = (-1, 0, 0) := by
    rw [← hK.apply_height, hK.apply_apply]
    simp
  have h2 : v = v.1 • ((1, 0, 0) : ℝ × ℝ × ℂ) + v.2.1 • ((0, 1, 0) : ℝ × ℝ × ℂ) +
      ((0, 0, v.2.2) : ℝ × ℝ × ℂ) := by
    ext <;> simp
  conv_lhs => rw [h2]
  rw [map_add, map_add, map_smul, map_smul, h1, hK.apply_height, hK.apply_normal]
  simp

theorem apply_fst (θ : ℝ) (v : ℝ × ℝ × ℂ) : (K (θ, 0) v).1 = -v.2.1 := by rw [hK.apply_zero]

end IsTubeStructure

/-- **The second derivatives** of holomorphic maps of the disc with bounded gradient. -/
private theorem exists_norm_fderiv_fderiv_le : ∃ C, ∀ v : ℝ × ℝ → ℝ × ℝ × ℂ,
    ContDiffOn ℝ ∞ v (ball 0 1) →
    (∀ z ∈ ball (0 : ℝ × ℝ) 1, fderiv ℝ v z (1, 0) + K (v z).2 (fderiv ℝ v z (0, 1)) = 0) →
    (∀ z ∈ ball (0 : ℝ × ℝ) 1, ‖fderiv ℝ v z‖ ≤ 2) → ‖(v 0).2.2‖ ≤ 1 →
    ∀ z ∈ ball (0 : ℝ × ℝ) (1 / 2), ‖fderiv ℝ (fderiv ℝ v) z‖ ≤ C := by
  let ι : Type := {v : ℝ × ℝ → ℝ × ℝ × ℂ // ContDiffOn ℝ ∞ v (ball 0 1) ∧
    (∀ z ∈ ball (0 : ℝ × ℝ) 1, fderiv ℝ v z (1, 0) + K (v z).2 (fderiv ℝ v z (0, 1)) = 0) ∧
    (∀ z ∈ ball (0 : ℝ × ℝ) 1, ‖fderiv ℝ v z‖ ≤ 2) ∧ MapsTo v (ball 0 1) (ball 0 4)}
  have h : HasUniformDerivBounds ⊤ (fun v : ι => v.1) (closedBall 0 (1 / 2)) :=
    hasUniformDerivBounds_interior (A := fun _ x => K x.2.2) (B := fun _ _ => 0) isOpen_ball
      (convex_ball 0 4) isBounded_ball one_half_pos one_half_lt_one
      (.of_contDiffOn_isCompact (t := univ) (K := closedBall 0 1 ×ˢ closedBall 0 4)
        (hK.contDiff.comp (contDiff_snd.comp contDiff_snd)).contDiffOn uniqueDiffOn_univ
        ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 4)) (subset_univ _)
        (prod_mono ball_subset_closedBall ball_subset_closedBall)
        (isOpen_ball.prod isOpen_ball).uniqueDiffOn)
      (.of_const (C := 0) fun _ => by simp) (fun _ _ _ => hK.apply_apply _) (fun v => v.2.1)
      (fun v => v.2.2.2.2) (fun v => v.2.2.2.1) fun v => v.2.2.1
  obtain ⟨C, hC⟩ := h.2 2 le_top
  refine ⟨C, fun v hv he hd hw z hz => ?_⟩
  let c : ℝ × ℝ × ℂ := ((v 0).1, ⌊(v 0).2.1⌋, 0)
  have h1 : fderiv ℝ (fun z => v z - c) = fderiv ℝ v := funext fun z => fderiv_sub_const c
  have h2 (z : ℝ × ℝ) : K (v z - c).2 = K (v z).2 := by
    rw [← hK.sub_int ⌊(v 0).2.1⌋ (v z).2.1]
    exact congrArg K (Prod.ext rfl (sub_zero _))
  have h3 : ‖v 0 - c‖ ≤ 1 := by
    simp only [c, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, sub_zero]
    exact max_le zero_le_one (max_le ((Real.norm_of_nonneg (Int.fract_nonneg _)).trans_le
      (Int.fract_lt_one _).le) hw)
  have h4 : MapsTo (fun z => v z - c) (ball 0 1) (ball 0 4) := fun z hz => by
    have h4 := (convex_ball (0 : ℝ × ℝ) 1).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z hz => (hv.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)) hd
      (mem_ball_self one_pos) hz
    rw [mem_ball_zero_iff] at hz ⊢
    have h5 := norm_add_le (v z - v 0) (v 0 - c)
    rw [sub_add_sub_cancel] at h5
    rw [sub_zero] at h4
    linarith
  have h5 := hC ⟨fun z => v z - c, hv.sub contDiffOn_const, by simpa only [h1, h2] using he,
    by simpa only [h1] using hd, h4⟩ z (ball_subset_closedBall hz)
  have h6 : ContDiffAt ℝ 2 (fun z => v z - c) z := ((hv.sub contDiffOn_const).contDiffAt
    (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hz))).of_le
      (WithTop.coe_le_coe.2 le_top)
  rwa [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_convex (convex_closedBall _ _)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self one_half_pos)⟩) h6
      (ball_subset_closedBall hz), ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, h1] at h5

/-- **Small normal parts.**  A holomorphic map of the disc with gradient at most `2` whose angle and
distance from the orbit vary little has a small gradient at the centre. -/
private theorem exists_norm_fderiv_zero_lt : ∃ ε > 0, ∀ v : ℝ × ℝ → ℝ × ℝ × ℂ,
    ContDiffOn ℝ ∞ v (ball 0 1) →
    (∀ z ∈ ball (0 : ℝ × ℝ) 1, fderiv ℝ v z (1, 0) + K (v z).2 (fderiv ℝ v z (0, 1)) = 0) →
    (∀ z ∈ ball (0 : ℝ × ℝ) 1, ‖fderiv ℝ v z‖ ≤ 2) →
    (∀ z ∈ ball (0 : ℝ × ℝ) 1, |(v z).2.1 - (v 0).2.1| ≤ 2 * ε ∧ ‖(v z).2.2‖ ≤ ε) →
    ‖fderiv ℝ v 0‖ < 1 := by
  obtain ⟨C, hC⟩ := exists_norm_fderiv_fderiv_le hK
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_norm_sub_le (η := 1 / 32) (by norm_num)
  -- a step so small that the second derivatives do not matter
  obtain ⟨t, ht, ht1, htC⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 / 2 ∧ C * t ≤ 1 / 32 := by
    refine ⟨1 / (32 * (|C| + 1)), by positivity, ?_, ?_⟩
    · rw [div_lt_div_iff₀ (by positivity) two_pos]
      linarith [abs_nonneg C]
    · rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [le_abs_self C]
  refine ⟨min δ (min 1 (t / 64)), by positivity, fun v hv he hd hε => ?_⟩
  have h0 : (0 : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) 1 := mem_ball_self one_pos
  have hw := (hε 0 h0).2
  -- the derivative of the normal part
  have h1 {e : ℝ × ℝ} (hee : ‖e‖ = 1) : ‖(fderiv ℝ v 0 e).2‖ ≤ 1 / 16 := by
    have hv1 (z) (hz : z ∈ ball (0 : ℝ × ℝ) (1 / 2)) : ContDiffAt ℝ ∞ v z :=
      hv.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hz))
    have h2 (z) (hz : z ∈ closedBall (0 : ℝ × ℝ) t) :
        ‖fderiv ℝ (fun z => v z - fderiv ℝ v 0 z) z‖ ≤ 1 / 32 := by
      have hz' := closedBall_subset_ball ht1 hz
      have h2 := (convex_ball (0 : ℝ × ℝ) (1 / 2)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun z hz => ((hv1 z hz).fderiv_right (m := ∞) le_rfl).differentiableAt (by simp))
        (hC v hv he hd (hw.trans (by simp))) (mem_ball_self one_half_pos) hz'
      rw [fderiv_fun_sub ((hv1 z hz').differentiableAt (by simp))
        (fderiv ℝ v 0).differentiableAt, (fderiv ℝ v 0).fderiv]
      refine h2.trans (le_trans ?_ htC)
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz)
        ((norm_nonneg (fderiv ℝ (fderiv ℝ v) z)).trans (hC v hv he hd (hw.trans (by simp)) z hz'))
    have h3 := (convex_closedBall (0 : ℝ × ℝ) t).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z hz => ((hv1 z (closedBall_subset_ball ht1 hz)).differentiableAt (by simp)).sub
        (fderiv ℝ v 0).differentiableAt) h2 (mem_closedBall_self ht.le) (y := t • e) (by
          rw [mem_closedBall_zero_iff, norm_smul, hee, mul_one, Real.norm_of_nonneg ht.le])
    have h4 : t • e ∈ ball (0 : ℝ × ℝ) 1 := by
      rw [mem_ball_zero_iff, norm_smul, hee, mul_one, Real.norm_of_nonneg ht.le]
      linarith
    have h5 : ‖(v (t • e) - v 0).2‖ ≤ t / 32 := by
      have h5 : min δ (min 1 (t / 64)) ≤ t / 64 := (min_le_right _ _).trans (min_le_right _ _)
      refine max_le ((hε _ h4).1.trans (by linarith)) ((norm_sub_le _ _).trans ?_)
      linarith [(hε _ h4).2]
    have h6 := norm_sub_norm_le (t • (fderiv ℝ v 0 e).2) (v (t • e) - v 0).2
    have h7 := (norm_snd_le _).trans h3
    simp only [Pi.sub_apply, map_zero, sub_zero, map_smul, norm_smul, hee, mul_one,
      Real.norm_of_nonneg ht.le] at h6 h7
    rw [sub_right_comm, Prod.snd_sub, Prod.smul_snd, norm_sub_rev] at h7
    have h8 : t * ‖(fderiv ℝ v 0 e).2‖ ≤ t * (1 / 16) := by linarith
    exact le_of_mul_le_mul_left h8 ht
  have h2 := he 0 h0
  have h3 := hd 0 h0
  have h4 := hδK (v 0).2 (hw.trans (min_le_left _ _))
  set D := fderiv ℝ v 0
  have h5 {e : ℝ × ℝ} (he : ‖e‖ = 1) : ‖D e‖ ≤ 2 :=
    (D.le_of_opNorm_le h3 e).trans_eq (by rw [he, mul_one])
  have h6 {p q : ℝ × ℝ × ℂ} (hpq : p + K (v 0).2 q = 0 ∨ p - K (v 0).2 q = 0) (hq : ‖q‖ ≤ 2)
      (hp' : ‖p.2‖ ≤ 1 / 16) (hq' : ‖q.2‖ ≤ 1 / 16) : ‖p‖ ≤ 1 / 8 := by
    refine max_le ?_ (hp'.trans (by norm_num))
    have h6 : ‖p.1‖ = ‖(K (v 0).2 q).1‖ := by
      rcases hpq with h | h
      · rw [eq_neg_of_add_eq_zero_left h, Prod.fst_neg, norm_neg]
      · rw [sub_eq_zero.1 h]
    have h7 := (norm_fst_le _).trans (((K (v 0).2 - K ((v 0).2.1, 0)).le_opNorm q).trans
      (mul_le_mul h4 hq (norm_nonneg q) (by norm_num)))
    have h8 := norm_sub_norm_le (K (v 0).2 q).1 (K ((v 0).2.1, 0) q).1
    rw [← Prod.fst_sub, ← sub_apply, hK.apply_fst, norm_neg] at h8
    linarith [(norm_fst_le q.2).trans hq']
  have h7 : D (0, 1) - K (v 0).2 (D (1, 0)) = 0 := by
    rw [eq_neg_of_add_eq_zero_left h2, map_neg, hK.apply_apply, neg_neg, sub_self]
  have h8 : ‖((1, 0) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
  have h9 : ‖((0, 1) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
  refine (norm_fderiv_le_dirDeriv v 0).trans_lt ((add_le_add (h6 (.inl h2) (h5 h9) (h1 h8) (h1 h9))
    (h6 (.inr h7) (h5 h8) (h1 h9) (h1 h8))).trans_lt (by norm_num))

/-- **The gradient bound.** -/
theorem exists_norm_fderiv_le : ∃ ε > 0, ∃ C, ∀ (r : ℝ) (z₀ : ℝ × ℝ) (u : ℝ × ℝ → ℝ × ℝ × ℂ),
    0 < r → r ≤ 1 → ContDiffOn ℝ ∞ u (ball z₀ r) →
    (∀ z ∈ ball z₀ r, fderiv ℝ u z (1, 0) + K (u z).2 (fderiv ℝ u z (0, 1)) = 0) →
    (∀ z ∈ ball z₀ r, |(u z).2.1 - (u z₀).2.1| ≤ ε ∧ ‖(u z).2.2‖ ≤ ε) →
    ‖fderiv ℝ u z₀‖ ≤ C / r := by
  obtain ⟨ε, hε, h⟩ := exists_norm_fderiv_zero_lt hK
  refine ⟨ε, hε, 8, fun r z₀ u hr _ hu he hw => ?_⟩
  by_contra! hbig
  obtain ⟨z, hM0, h1⟩ := HolomorphicCurve.exists_rescaling hr hu hbig
  set M := ‖fderiv ℝ u z‖
  have h2 {y : ℝ × ℝ} (hy : y ∈ ball (0 : ℝ × ℝ) 1) :
      fderiv ℝ (fun y => u (z + M⁻¹ • y)) y = M⁻¹ • fderiv ℝ u (z + M⁻¹ • y) := by
    have h2 := ((hu.contDiffAt (isOpen_ball.mem_nhds (h1 y hy).1)).differentiableAt
      (by simp)).hasFDerivAt.comp y (((hasFDerivAt_id y).const_smul M⁻¹).const_add z)
    refine h2.fderiv.trans ?_
    ext <;> simp
  have h3 := h (fun y => u (z + M⁻¹ • y)) ?_ (fun y hy => ?_) (fun y hy => ?_) fun y hy => ?_
  · rw [h2 (mem_ball_self one_pos), smul_zero, add_zero, norm_smul, norm_inv,
      Real.norm_of_nonneg hM0.le, inv_mul_cancel₀ hM0.ne'] at h3
    exact h3.false
  · exact hu.comp (contDiff_const.add (contDiff_id.const_smul M⁻¹)).contDiffOn
      fun y hy => (h1 y hy).1
  · rw [h2 hy, smul_apply, smul_apply, map_smul, ← smul_add, he _ (h1 y hy).1, smul_zero]
  · rw [h2 hy, norm_smul, norm_inv, Real.norm_of_nonneg hM0.le, inv_mul_le_iff₀ hM0, mul_comm]
    exact (h1 y hy).2
  · have h4 := hw _ (h1 y hy).1
    have h5 := hw _ (h1 0 (mem_ball_self one_pos)).1
    refine ⟨?_, h4.2⟩
    have h6 := abs_sub_le (u (z + M⁻¹ • y)).2.1 (u z₀).2.1 (u (z + M⁻¹ • (0 : ℝ × ℝ))).2.1
    rw [abs_sub_comm (u z₀).2.1] at h6
    linarith [h4.1, h5.1]

end EmbeddedContact.Ends
