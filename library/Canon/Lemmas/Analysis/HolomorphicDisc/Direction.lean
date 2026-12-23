/-
Holomorphic discs with a given point and direction.
-/
import Canon.Lemmas.Analysis.HolomorphicDisc.Nearby
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Holomorphic discs with a given point and direction

For an almost complex structure on a ball of `ℂ²` that is near the standard one, with its first
derivative, there is a nearly affine holomorphic disc with a given point and a given direction.

## Main results

* `EmbeddedContact.exists_forall_exists_disc`: this statement.
-/

open Metric ContinuousLinearMap Complex
open scoped NNReal ContDiff Topology

noncomputable section

namespace EmbeddedContact

/-- A cut-off makes a smooth map on a ball smooth everywhere. -/
theorem contDiff_bump_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] [NormedAddCommGroup F] [NormedSpace ℝ F] {c : E} (χ : ContDiffBump c)
    {f : E → F} {R : ℝ} (hR : χ.rOut < R) (hf : ContDiffOn ℝ ∞ f (ball c R)) :
    ContDiff ℝ ∞ fun x => χ x • f x := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ ball c R
  · exact χ.contDiff.contDiffAt.smul (hf.contDiffAt (isOpen_ball.mem_nhds hx))
  · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    have h : x ∈ (closedBall c χ.rOut)ᶜ := fun h => hx (closedBall_subset_ball hR h)
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h] with y hy
    rw [χ.zero_of_le_dist (not_le.1 fun h => hy (mem_closedBall.2 h)).le, zero_smul]

set_option maxSynthPendingDepth 3 in
/-- **Holomorphic discs** with a given point and direction, for structures near the standard one. -/
theorem exists_forall_exists_disc {η : ℝ} (hη : 0 < η) : ∃ ε > 0,
    ∀ J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ, ContDiffOn ℝ ∞ J (ball 0 2) →
      (∀ p ∈ ball (0 : ℂ × ℂ) 2, (∀ w, J p (J p w) = -w ∧ ‖J p w - I • w‖ ≤ ε * ‖w‖) ∧
        ‖fderiv ℝ J p‖ ≤ ε) → ∀ p ∈ ball (0 : ℂ × ℂ) 1, ∀ e : ℂ × ℂ, ‖e‖ = 1 → ∃ D : ℂ → ℂ × ℂ,
          ContDiff ℝ ∞ D ∧ D 0 = p ∧ fderiv ℝ D 0 1 = e ∧ ∀ z, ‖z‖ < 1 / 2 →
            fderiv ℝ D z I = J (D z) (fderiv ℝ D z 1) ∧
              ∀ h, ‖fderiv ℝ D z h - h • e‖ ≤ η * ‖h‖ := by
  let χ : ContDiffBump (0 : ℂ × ℂ) := ⟨7 / 4, 15 / 8, by norm_num, by norm_num⟩
  let χ' : ContDiffBump (0 : ℂ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (n := 1)
    χ.hasCompactSupport χ.contDiff one_ne_zero
  have hη' : 0 < min η (1 / 2) / 4 := div_pos (lt_min hη (by norm_num)) (by norm_num)
  obtain ⟨ε₁, hε₁, h⟩ := HolomorphicDisc.exists_nearly_affine (ℂ × ℂ) hη'
  set ε : ℝ≥0 := ε₁ / (4 * (1 + K)) with hε
  have hε0 : 0 < ε := by positivity
  have hεε : 4 * ((1 + K) * ε) = ε₁ := by
    rw [hε]
    field_simp
  refine ⟨ε, hε0, fun J hJ hJε p hp e he => ?_⟩
  let i : ℂ × ℂ →L[ℝ] ℂ × ℂ := lsmul ℝ ℂ I
  have hJi : ∀ w ∈ ball (0 : ℂ × ℂ) 2, ‖J w - i‖ ≤ ε := fun w hw =>
    opNorm_le_bound _ ε.2 fun a => ((hJε w hw).1 a).2
  let J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ := fun w => i + χ w • (J w - i)
  have hJ's : ContDiff ℝ ∞ J' := contDiff_const.add
    (contDiff_bump_smul χ (by norm_num : (15 / 8 : ℝ) < 2) (hJ.sub contDiffOn_const))
  have hχ0 : ∀ w ∉ ball (0 : ℂ × ℂ) 2, χ w = 0 := fun w hw => χ.zero_of_le_dist
    ((by norm_num : (15 / 8 : ℝ) ≤ 2).trans (not_lt.1 fun h => hw (mem_ball.2 h)))
  have hJ'1 : ∀ w, ‖ContinuousLinearMap.id ℝ (ℂ × ℂ) + lsmul ℝ ℂ I ∘L J' w‖ ≤ ε := fun w => by
    have h1 : ContinuousLinearMap.id ℝ (ℂ × ℂ) + lsmul ℝ ℂ I ∘L J' w = χ w • i ∘L (J w - i) := by
      refine ContinuousLinearMap.ext fun a => ?_
      have h2 : I • I • a = -a := by rw [smul_smul, I_mul_I, neg_one_smul]
      simp only [J', i, add_apply, comp_apply, smul_apply, sub_apply, lsmul_apply, smul_add, h2,
        ContinuousLinearMap.id_apply, smul_comm I (χ w)]
      abel
    rw [h1, norm_smul, Real.norm_of_nonneg χ.nonneg]
    by_cases hw : w ∈ ball (0 : ℂ × ℂ) 2
    · refine (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans ((opNorm_comp_le _ _).trans
        (le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) (hJi w hw)))
      exact (opNorm_lsmul_apply_le I).trans_eq norm_I
    · rw [hχ0 w hw, zero_mul]
      exact ε.2
  have hJ'2 : LipschitzWith ((1 + K) * ε) J' := by
    refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (hJ's.differentiable (by simp)) fun w => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    push_cast
    by_cases hw : w ∈ ball (0 : ℂ × ℂ) 2
    · have h1 : HasFDerivAt J' _ w := ((χ.contDiff (n := 1)).differentiable one_ne_zero
        w).hasFDerivAt.smul (((hJ.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt
          (by simp)).hasFDerivAt.sub_const i) |>.const_add i
      rw [h1.fderiv]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg χ.nonneg, norm_smulRight_apply]
      have h2 : χ w * ‖fderiv ℝ J w‖ ≤ ε :=
        (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans (hJε w hw).2
      have h3 := mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hK (x₀ := w)) (hJi w hw) (norm_nonneg _)
        K.2
      linarith
    · have h1 : (15 / 8 : ℝ) < ‖w‖ := lt_of_lt_of_le (by norm_num)
        (not_lt.1 fun h => hw (mem_ball_zero_iff.2 h))
      have h2 : J' =ᶠ[𝓝 w] fun _ => i := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h1] with y hy
        have h3 : χ y = 0 := χ.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hy)
        show i + χ y • (J y - i) = i
        rw [h3, zero_smul, add_zero]
      rw [h2.fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero]
      positivity
  have hJ4 : LipschitzWith ε₁ fun w => J' ((4 : ℝ) • w) := by
    refine LipschitzWith.of_dist_le_mul fun w w' => (hJ'2.dist_le_mul _ _).trans_eq ?_
    rw [dist_smul₀, Real.norm_ofNat, ← hεε]
    push_cast
    ring
  have hεε₁ : (ε : ℝ) ≤ ε₁ := by
    rw [← hεε]
    push_cast
    nlinarith [ε.2, K.2, mul_nonneg K.2 ε.2]
  have hq : ∀ {a : ℂ × ℂ}, ‖a‖ ≤ 1 → ‖(1 / 4 : ℝ) • a‖ ≤ 1 / 4 := fun ha => by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_of_le_one_right (by norm_num) ha
  have h4 : ∀ a : ℂ × ℂ, (4 : ℝ) • (1 / 4 : ℝ) • a = a := fun a => by
    rw [smul_smul, mul_one_div_cancel four_ne_zero, one_smul]
  obtain ⟨U, hU, hU0, hU1, hUe⟩ := h _ (hJ's.comp (contDiff_const_smul 4))
    (fun w => (hJ'1 _).trans hεε₁) hJ4 ((1 / 4 : ℝ) • p) ((1 / 4 : ℝ) • e)
    (hq (mem_ball_zero_iff.1 hp).le) (hq he.le)
  let D : ℂ → ℂ × ℂ := fun z => (4 : ℝ) • U z
  have hDs : ContDiffOn ℝ ∞ D (ball 0 1) := hU.const_smul 4
  have hmem : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) (1 / 2) → ball (0 : ℂ) 1 ∈ 𝓝 z := fun hz =>
    isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hz)
  have hD : ∀ z ∈ ball (0 : ℂ) (1 / 2), ∀ a, fderiv ℝ D z a = (4 : ℝ) • fderiv ℝ U z a :=
    fun z hz a => DFunLike.congr_fun (fderiv_fun_const_smul
      ((hU.contDiffAt (hmem hz)).differentiableAt (by simp)) (4 : ℝ)) a
  have hDe : ∀ z ∈ ball (0 : ℂ) (1 / 2), ∀ a, ‖fderiv ℝ D z a - a • e‖ ≤ min η (1 / 2) * ‖a‖ := by
    intro z hz a
    have h1 : fderiv ℝ D z a - a • e = (4 : ℝ) • (fderiv ℝ U z a - a • (1 / 4 : ℝ) • e) := by
      rw [hD z hz, smul_sub, smul_comm a, h4]
    rw [h1, norm_smul, Real.norm_ofNat]
    linarith [(hUe z hz).1 a]
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 2) := mem_ball_self (by norm_num)
  have hD0 : D 0 = p := (congrArg ((4 : ℝ) • ·) hU0).trans (h4 p)
  have hDn : ∀ z ∈ ball (0 : ℂ) (1 / 2), ‖D z‖ ≤ 7 / 4 := fun z hz => by
    have h1 := (convex_ball (0 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := D)
      (C := 3 / 2) (fun z hz => (hDs.contDiffAt (hmem hz)).differentiableAt (by simp))
      (fun z hz => opNorm_le_bound _ (by norm_num) fun a => by
        have h2 := hDe z hz a
        have h3 : ‖a • e‖ = ‖a‖ := by rw [norm_smul, he, mul_one]
        have h5 := mul_le_mul_of_nonneg_right (min_le_right η (1 / 2)) (norm_nonneg a)
        linarith [norm_le_norm_add_norm_sub' (fderiv ℝ D z a) (a • e)]) h0 hz
    rw [hD0, sub_zero] at h1
    linarith [norm_le_norm_add_norm_sub' (D z) p, mem_ball_zero_iff.1 hz, mem_ball_zero_iff.1 hp]
  have hDχ : ∀ z ∈ ball (0 : ℂ) (1 / 2), (fun z => χ' z • D z) =ᶠ[𝓝 z] D := fun z hz => by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    rw [χ'.one_of_mem_closedBall (ball_subset_closedBall hy), one_smul]
  refine ⟨fun z => χ' z • D z, contDiff_bump_smul χ' (by norm_num : (3 / 4 : ℝ) < 1) hDs,
    (hDχ 0 h0).self_of_nhds.trans hD0, ?_, fun z hz => ?_⟩
  · rw [(hDχ 0 h0).fderiv_eq, hD 0 h0, hU1, h4]
  · have hz' := mem_ball_zero_iff.2 hz
    rw [(hDχ z hz').fderiv_eq, (hDχ z hz').self_of_nhds]
    refine ⟨?_, fun a => (hDe z hz' a).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg a))⟩
    have h1 : J' (D z) = J (D z) := by
      show i + χ (D z) • (J (D z) - i) = J (D z)
      rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (hDn z hz')), one_smul, add_sub_cancel]
    rw [hD z hz', hD z hz', (hUe z hz').2, map_smul, ← h1]
    rfl

end EmbeddedContact
