/-
Bounds for the derivatives of holomorphic curves with small images.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Ambient
import Canon.Lemmas.FloerAnalysis.REG.InteriorBootstrap
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.Basic
import Mathlib.Analysis.Hofer

/-!
# Holomorphic curves with small images

Let `J` be an almost complex structure near the point `c` of a vector space. Holomorphic maps of a
disc to a small neighbourhood of `c` have bounded derivatives near its centre. By Hofer's lemma a
large gradient gives a holomorphic map of the disc of radius one whose gradient is `1` at the centre
and at most `2` elsewhere. Its second derivatives are bounded, so its image is not small.

## Main results

* `HolomorphicCurve.exists_rescaling`: a map with a large gradient, rescaled.
* `HolomorphicCurve.norm_fderiv_zero_le`: maps that vary little have small derivatives.
* `HolomorphicCurve.exists_norm_fderiv_le`: the gradient of maps with small images.
* `HolomorphicCurve.exists_hasUniformDerivBounds`: their derivatives.
-/

open FloerAnalysis Metric Set
open scoped ContDiff

noncomputable section

namespace HolomorphicCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Hofer's rescaling.** Near a large value of the gradient there is a value that is at least half
of those nearby, on its own scale. -/
theorem exists_rescaling {u : ℝ × ℝ → E} {z₀ : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hu : ContDiffOn ℝ ∞ u (ball z₀ r)) (h : 8 / r < ‖fderiv ℝ u z₀‖) :
    ∃ z, 0 < ‖fderiv ℝ u z‖ ∧ ∀ y ∈ ball (0 : ℝ × ℝ) 1,
      z + ‖fderiv ℝ u z‖⁻¹ • y ∈ ball z₀ r ∧
        ‖fderiv ℝ u (z + ‖fderiv ℝ u z‖⁻¹ • y)‖ ≤ 2 * ‖fderiv ℝ u z‖ := by
  have hfc : ContinuousOn (fun z => ‖fderiv ℝ u z‖) (ball z₀ r) :=
    (hu.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).norm
  have hsub : closedBall z₀ (r / 2) ⊆ ball z₀ r := closedBall_subset_ball (half_lt_self hr)
  have : CompleteSpace (closedBall z₀ (r / 2)) := isClosed_closedBall.isComplete.completeSpace_coe
  obtain ⟨ε, hε, ⟨z, hz⟩, hle, hdist, hprod, hmax⟩ :=
    hofer (X := closedBall z₀ (r / 2)) ⟨z₀, mem_closedBall_self (by positivity)⟩ (r / 8)
      (by positivity) (ϕ := fun w => ‖fderiv ℝ u w‖) (hfc.mono hsub).domRestrict
      fun w => norm_nonneg _
  simp only [Subtype.dist_eq] at hdist hprod hmax
  have hεM : 1 < ε * ‖fderiv ℝ u z‖ := by
    refine lt_of_lt_of_le ?_ hprod
    rw [div_lt_iff₀ hr] at h
    linarith
  have hM : 0 < ‖fderiv ℝ u z‖ := pos_of_mul_pos_right (one_pos.trans hεM) hε.le
  refine ⟨z, hM, fun y hy => ?_⟩
  have h1 : dist z (z + ‖fderiv ℝ u z‖⁻¹ • y) ≤ ε := by
    rw [dist_self_add_right, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hM]
    linarith [mem_ball_zero_iff.1 hy]
  have h2 : z + ‖fderiv ℝ u z‖⁻¹ • y ∈ closedBall z₀ (r / 2) := by
    rw [mem_closedBall]
    linarith [dist_triangle (z + ‖fderiv ℝ u z‖⁻¹ • y) z z₀,
      dist_comm z (z + ‖fderiv ℝ u z‖⁻¹ • y)]
  exact ⟨hsub h2, hmax ⟨_, h2⟩ h1⟩

/-- The derivative of a map that varies little and has nearly constant derivatives is small. -/
theorem norm_fderiv_zero_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {u : X → E}
    {t δ η : ℝ} (ht : 0 < t) (hu : ∀ x ∈ closedBall (0 : X) t, DifferentiableAt ℝ u x)
    (hη : ∀ x ∈ closedBall (0 : X) t, ‖fderiv ℝ u x - fderiv ℝ u 0‖ ≤ η)
    (hδ : ∀ x ∈ closedBall (0 : X) t, ‖u x - u 0‖ ≤ δ) : ‖fderiv ℝ u 0‖ ≤ δ / t + η := by
  have h0 := mem_closedBall_self (x := (0 : X)) ht.le
  have hδ0 := (norm_nonneg _).trans (hδ 0 h0)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm
    (add_nonneg (by positivity) ((norm_nonneg _).trans (hη 0 h0))) fun e he => ?_
  have h1 : t • e ∈ closedBall (0 : X) t := by
    rw [mem_closedBall_zero_iff, norm_smul, he, mul_one, Real.norm_of_nonneg ht.le]
  have h2 := (convex_closedBall (0 : X) t).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) hu hη h0 h1
  have h3 := norm_sub_norm_le (fderiv ℝ u 0 (t • e)) (u (t • e) - u 0)
  rw [sub_zero, norm_smul, he, mul_one, Real.norm_of_nonneg ht.le, norm_sub_rev] at h2
  rw [map_smul, norm_smul, Real.norm_of_nonneg ht.le, ← map_smul] at h3
  rw [← mul_le_mul_iff_right₀ ht, mul_add, mul_div_cancel₀ δ ht.ne']
  linarith [hδ _ h1]

variable [FiniteDimensional ℝ E] {J : E → E →L[ℝ] E} {O : Set E} {c : E} (hO : IsOpen O)
  (hJ : ContDiffOn ℝ ∞ J O) (hJ2 : ∀ x ∈ O, ∀ v, J x (J x v) = -v) (hc : c ∈ O)

include hO hJ in
/-- The structure has bounded derivatives on compact balls. -/
private theorem hasUniformDerivBounds_structure {ι : Type*} {r R : ℝ} (hR : closedBall c R ⊆ O) :
    HasUniformDerivBounds ⊤ (fun (_ : ι) (x : (ℝ × ℝ) × E) => J x.2) (ball 0 r ×ˢ ball c R) :=
  have := FiniteDimensional.proper_real E
  .of_contDiffOn_isCompact (hJ.comp contDiffOn_snd fun _ hx => hx.2)
    (isOpen_univ.prod hO).uniqueDiffOn ((isCompact_closedBall 0 r).prod (isCompact_closedBall c R))
    (prod_mono (subset_univ _) hR) (prod_mono ball_subset_closedBall ball_subset_closedBall)
    (isOpen_ball.prod isOpen_ball).uniqueDiffOn

include hO hJ hJ2 hc

/-- A holomorphic map of the disc with gradient at most `2` and with a small image has a small
gradient at the centre. -/
private theorem exists_norm_fderiv_zero_lt : ∃ ε > 0, ∀ v : ℝ × ℝ → E,
    ContDiffOn ℝ ∞ v (ball 0 1) →
    (∀ z ∈ ball (0 : ℝ × ℝ) 1, fderiv ℝ v z (1, 0) + J (v z) (fderiv ℝ v z (0, 1)) = 0) →
    (∀ z ∈ ball (0 : ℝ × ℝ) 1, ‖fderiv ℝ v z‖ ≤ 2) → MapsTo v (ball 0 1) (ball c ε) →
    ‖fderiv ℝ v 0‖ < 1 := by
  obtain ⟨R, hR, hRO⟩ := nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hc)
  let ι : Type _ := {v : ℝ × ℝ → E // ContDiffOn ℝ ∞ v (ball 0 1) ∧
    (∀ z ∈ ball (0 : ℝ × ℝ) 1, fderiv ℝ v z (1, 0) + J (v z) (fderiv ℝ v z (0, 1)) = 0) ∧
    (∀ z ∈ ball (0 : ℝ × ℝ) 1, ‖fderiv ℝ v z‖ ≤ 2) ∧ MapsTo v (ball 0 1) (ball c R)}
  have h : HasUniformDerivBounds ⊤ (fun v : ι => v.1) (closedBall 0 (1 / 2)) :=
    hasUniformDerivBounds_interior (A := fun _ x => J x.2) (B := fun _ _ => 0) isOpen_ball
      (convex_ball c R) isBounded_ball one_half_pos one_half_lt_one
      (hasUniformDerivBounds_structure hO hJ hRO) (.of_const (C := 0) fun _ => by simp)
      (fun _ _ hx => hJ2 _ (hRO (ball_subset_closedBall hx.2))) (fun v => v.2.1)
      (fun v => v.2.2.2.2) (fun v => v.2.2.2.1) fun v => v.2.2.1
  have hs : UniqueDiffOn ℝ (closedBall (0 : ℝ × ℝ) (1 / 2)) := uniqueDiffOn_convex
    (convex_closedBall _ _) ⟨0, ball_subset_interior_closedBall (mem_ball_self one_half_pos)⟩
  obtain ⟨C, hC0, hC⟩ := (h.fderivWithin hs le_top).exists_lipschitz hs (convex_closedBall _ _)
  -- a step so small that the second derivatives do not matter
  obtain ⟨t, ht, ht1, htC⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 / 2 ∧ C * t ≤ 1 / 4 := by
    refine ⟨1 / (4 * (C + 1)), by positivity, ?_, ?_⟩
    · rw [div_lt_div_iff₀ (by positivity) two_pos]
      linarith
    · rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
  refine ⟨min R (t / 8), by positivity, fun v hv he hd hε => ?_⟩
  have h0 := mem_closedBall_self (x := (0 : ℝ × ℝ)) ht.le
  have h1 (z : ℝ × ℝ) (hz : z ∈ closedBall (0 : ℝ × ℝ) t) : DifferentiableAt ℝ v z ∧
      fderivWithin ℝ v (closedBall 0 (1 / 2)) z = fderiv ℝ v z := by
    have hz' := closedBall_subset_ball ht1 hz
    exact ⟨(hv.contDiffAt (isOpen_ball.mem_nhds
      (ball_subset_ball (by norm_num) hz'))).differentiableAt (by simp),
      fderivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_ball.mem_nhds hz')
        ball_subset_closedBall)⟩
  refine (norm_fderiv_zero_le (δ := t / 4) (η := 1 / 4) ht (fun z hz => (h1 z hz).1)
    (fun z hz => ?_) fun z hz => ?_).trans_lt ?_
  · have h2 := hC ⟨v, hv, he, hd, fun z hz => ball_subset_ball (min_le_left _ _) (hε hz)⟩ z
      (closedBall_subset_closedBall ht1.le hz) 0 (mem_closedBall_self one_half_pos.le)
    rw [(h1 z hz).2, (h1 0 h0).2, sub_zero] at h2
    exact h2.trans ((mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz) hC0).trans htC)
  · have h2 := mem_ball.1 (hε (closedBall_subset_ball (ht1.trans one_half_lt_one) hz))
    have h3 := mem_ball.1 (hε (mem_ball_self one_pos))
    rw [← dist_eq_norm]
    linarith [dist_triangle_right (v z) (v 0) c, min_le_right R (t / 8)]
  · rw [div_right_comm, div_self ht.ne']
    norm_num

/-- **The gradient** of holomorphic maps with small images. -/
theorem exists_norm_fderiv_le : ∃ ε > 0, ∀ (r : ℝ) (z₀ : ℝ × ℝ) (u : ℝ × ℝ → E), 0 < r →
    ContDiffOn ℝ ∞ u (ball z₀ r) →
    (∀ z ∈ ball z₀ r, fderiv ℝ u z (1, 0) + J (u z) (fderiv ℝ u z (0, 1)) = 0) →
    MapsTo u (ball z₀ r) (ball c ε) → ‖fderiv ℝ u z₀‖ ≤ 8 / r := by
  obtain ⟨ε, hε, h⟩ := exists_norm_fderiv_zero_lt hO hJ hJ2 hc
  refine ⟨ε, hε, fun r z₀ u hr hu he hw => ?_⟩
  by_contra! hbig
  obtain ⟨z, hz, h1⟩ := exists_rescaling hr hu hbig
  set M := ‖fderiv ℝ u z‖ with hM
  have h2 {y : ℝ × ℝ} (hy : y ∈ ball (0 : ℝ × ℝ) 1) :
      fderiv ℝ (fun y => u (z + M⁻¹ • y)) y = M⁻¹ • fderiv ℝ u (z + M⁻¹ • y) := by
    have h2 := ((hu.contDiffAt (isOpen_ball.mem_nhds (h1 y hy).1)).differentiableAt
      (by simp)).hasFDerivAt.comp y (((hasFDerivAt_id y).const_smul M⁻¹).const_add z)
    refine h2.fderiv.trans ?_
    ext <;> simp
  have h3 := h (fun y => u (z + M⁻¹ • y)) ?_ (fun y hy => ?_) (fun y hy => ?_)
    fun y hy => hw (h1 y hy).1
  · rw [h2 (mem_ball_self one_pos), smul_zero, add_zero, norm_smul, norm_inv,
      Real.norm_of_nonneg hz.le, inv_mul_cancel₀ hz.ne'] at h3
    exact h3.false
  · exact hu.comp (contDiff_const.add (contDiff_id.const_smul M⁻¹)).contDiffOn
      fun y hy => (h1 y hy).1
  · rw [h2 hy, smul_apply, smul_apply, map_smul, ← smul_add, he _ (h1 y hy).1, smul_zero]
  · rw [h2 hy, norm_smul, norm_inv, Real.norm_of_nonneg hz.le, inv_mul_le_iff₀ hz, mul_comm]
    exact (h1 y hy).2

/-- **The derivatives** of holomorphic maps with small images. -/
theorem exists_hasUniformDerivBounds : ∃ ε > 0, ∀ r > 0, ∃ r' > 0, HasUniformDerivBounds ⊤
    (fun f : {f : ℂ → E // IsHolomorphicOn J f (ball 0 r) ∧ MapsTo f (ball 0 r) (ball c ε)} => f.1)
    (ball 0 r') := by
  obtain ⟨R, hR, hRO⟩ := nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hc)
  obtain ⟨ε, hε, h⟩ := exists_norm_fderiv_le hO hJ hJ2 hc
  refine ⟨min R ε, lt_min hR hε, fun r hr => ⟨r / 8, by positivity, ?_⟩⟩
  let L := Complex.equivRealProdCLM
  have hL (z : ℝ × ℝ) (hz : z ∈ ball (0 : ℝ × ℝ) (r / 2)) : L.symm z ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff] at hz ⊢
    have h1 : |(L.symm z).re| ≤ ‖z‖ := norm_fst_le z
    have h2 : |(L.symm z).im| ≤ ‖z‖ := norm_snd_le z
    linarith [(L.symm z).norm_le_abs_re_add_abs_im]
  let ι : Type _ := {f : ℂ → E // IsHolomorphicOn J f (ball 0 r) ∧
    MapsTo f (ball 0 r) (ball c (min R ε))}
  have hd (f : ι) (z : ℝ × ℝ) (hz : z ∈ ball (0 : ℝ × ℝ) (r / 2)) :
      fderiv ℝ (fun z => f.1 (L.symm z)) z =
        (fderiv ℝ f.1 (L.symm z)).comp (L.symm : ℝ × ℝ →L[ℝ] ℂ) :=
    (((f.2.1.1.contDiffAt (isOpen_ball.mem_nhds (hL z hz))).differentiableAt
      (by simp)).hasFDerivAt.comp z L.symm.hasFDerivAt).fderiv
  have hs (f : ι) : ContDiffOn ℝ ∞ (fun z => f.1 (L.symm z)) (ball 0 (r / 2)) :=
    f.2.1.1.comp L.symm.contDiff.contDiffOn hL
  have he (f : ι) (z : ℝ × ℝ) (hz : z ∈ ball (0 : ℝ × ℝ) (r / 2)) :
      fderiv ℝ (fun z => f.1 (L.symm z)) z (1, 0) +
        J (f.1 (L.symm z)) (fderiv ℝ (fun z => f.1 (L.symm z)) z (0, 1)) = 0 := by
    have h1 : L.symm (1, 0) = 1 := rfl
    have h2 : L.symm (0, 1) = Complex.I := rfl
    have h3 := f.2.1.2 _ (hL z hz)
    rw [← h1, ← h2] at h3
    rw [hd f z hz]
    exact h3
  have h1 : HasUniformDerivBounds ⊤ (fun (f : ι) z => f.1 (L.symm z)) (closedBall 0 (r / 8)) := by
    have hr4 : ball (0 : ℝ × ℝ) (r / 4) ⊆ ball 0 (r / 2) := ball_subset_ball (by linarith)
    refine hasUniformDerivBounds_interior (r := r / 4) (L := 8 / (r / 4)) (A := fun _ x => J x.2)
      (B := fun _ _ => 0) isOpen_ball (convex_ball c R) isBounded_ball (by positivity) (by linarith)
      (hasUniformDerivBounds_structure hO hJ hRO) (.of_const (C := 0) fun _ => by simp)
      (fun _ _ hx => hJ2 _ (hRO (ball_subset_closedBall hx.2))) (fun f => (hs f).mono hr4)
      (fun f z hz => ball_subset_ball (min_le_left _ _) (f.2.2 (hL z (hr4 hz)))) (fun f z hz => ?_)
      fun f z hz => he f z (hr4 hz)
    have hz' : ball z (r / 4) ⊆ ball 0 (r / 2) := ball_subset_ball' (by
      linarith [mem_ball.1 hz])
    exact h _ z _ (by positivity) ((hs f).mono hz') (fun w hw => he f w (hz' hw))
      fun w hw => ball_subset_ball (min_le_right _ _) (f.2.2 (hL w (hz' hw)))
  have hu : UniqueDiffOn ℝ (closedBall (0 : ℝ × ℝ) (r / 8)) := uniqueDiffOn_convex
    (convex_closedBall _ _) ⟨0, ball_subset_interior_closedBall (mem_ball_self (by positivity))⟩
  refine (h1.comp_affine hu isOpen_ball.uniqueDiffOn (fun _ => (L : ℂ →L[ℝ] ℝ × ℝ)) (fun _ => 0)
    (fun _ => le_rfl) fun f z hz => ?_).congr fun f z _ => by simp
  beta_reduce
  rw [zero_add, mem_closedBall_zero_iff]
  exact max_le ((Complex.abs_re_le_norm z).trans (mem_ball_zero_iff.1 hz).le)
    ((Complex.abs_im_le_norm z).trans (mem_ball_zero_iff.1 hz).le)

end HolomorphicCurve
