/-
Thick curves near a holomorphic disc are flat at all scales.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Affine
import Canon.Lemmas.EmbeddedContact.ThickCurve.Discs
import Canon.Lemmas.EmbeddedContact.ThickCurve.FlatStep
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Flatness at all scales

A thick curve near the disc `z = 0` that meets the fibres `w = const` once is contained, over each
disc of radius `t` in the plane of `w`, in a strip of height `η t`, as long as `t` is large against
the width of the curve.  This goes down from large to small scales: in affine coordinates round a
point of the support the curve is in a cone, by flatness at the larger scales, and one step makes it
flatter.

## Main results

* `EmbeddedContact.IsThickCurve.integral_affine`: the integral over a fibre in affine coordinates.
* `EmbeddedContact.exists_flat_of_larger`: from the larger scales to the given one.
* `EmbeddedContact.exists_flat`: flatness at all scales.
-/

open Complex MeasureTheory Metric Set Topology
open scoped ContDiff

namespace EmbeddedContact

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K ε m : ℝ} {Z : Set (ℂ × ℂ)}
  {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {a : ℂ × ℂ} {T : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ)}

/-- The integral over the fibre in affine coordinates. -/
theorem IsThickCurve.integral_affine (h : IsThickCurve J K ε (ball 0 2) Z τ) {δ ρ : ℝ}
    (hZ : ∀ p ∈ Z ∩ ball 0 2, ‖p.2‖ ≤ δ) (hm : 4 ≤ m) (hT : ∀ y, ‖m • T y - y‖ ≤ ‖y‖ / 2)
    (ha : ‖a‖ ≤ 1) (ha2 : ‖a.2‖ ≤ δ) (hρ : 8 * m * δ < ρ) (hρ1 : ρ ≤ 1) :
    ∫ z in ball 0 (ρ / 2), (τ (a + T (0, z))).compContinuousLinearMap T.toContinuousLinearMap
      ![(0, 1), (0, I)] = ∫ z in ball 0 1, τ (0, z) ![(0, 1), (0, I)] := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans ha2
  have hm0 : 0 < m := by linarith
  have hρ0 : 0 < ρ := lt_of_le_of_lt (by positivity) hρ
  let L₀ : ℂ →L[ℝ] ℂ × ℂ := .inr ℝ ℂ ℂ
  let L₁ : ℂ →L[ℝ] ℂ × ℂ := (ρ / 2) • T.toContinuousLinearMap.comp L₀
  have hL₁ (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖L₁ z‖ ≤ 1 / 4 := by
    have h1 := T.toContinuousLinearMap.le_of_opNorm_le (norm_le_div hm0 hT) (0, z)
    have h2 : ‖((0 : ℂ), z)‖ ≤ 1 := by simpa using hz
    change ‖(ρ / 2) • T (0, z)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h3 : ‖T (0, z)‖ ≤ 2 / 4 * 1 := h1.trans (by gcongr)
    nlinarith [norm_nonneg (T (0, z))]
  have hball (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (z : ℂ) (hz : ‖z‖ ≤ 1) :
      s • a + ((1 - s) • L₀ + s • L₁) z ∈ ball (0 : ℂ × ℂ) 2 := by
    have h1 : ‖L₀ z‖ ≤ 1 := by simpa [L₀] using hz
    have h2 := hL₁ z hz
    have h3 : ‖s • a‖ ≤ s * 1 := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact mul_le_mul_of_nonneg_left ha hs.1
    have h4 : ‖(1 - s) • L₀ z‖ ≤ (1 - s) * 1 := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hs.2)]
      exact mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hs.2)
    have h5 : ‖s • L₁ z‖ ≤ s * (1 / 4) := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact mul_le_mul_of_nonneg_left h2 hs.1
    rw [mem_ball_zero_iff]
    refine (norm_add_le _ _).trans_lt ?_
    have h6 := norm_add_le ((1 - s) • L₀ z) (s • L₁ z)
    change _ + ‖(1 - s) • L₀ z + s • L₁ z‖ < 2
    linarith [hs.2]
  have key := h.integral_eq_integral (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
    (p := fun s => s • a) (L := fun s => (1 - s) • L₀ + s • L₁) (by fun_prop) (by fun_prop)
    hball (fun s hs z hz hmem => ?_) (right_mem_Icc.2 zero_le_one)
    (left_mem_Icc.2 zero_le_one)
  · have e (z : ℂ) : (τ (a + T (0, z))).compContinuousLinearMap T.toContinuousLinearMap
        ![(0, 1), (0, I)] = τ (a + T (0, z)) ![T (0, 1), T (0, I)] := comp_apply_pair _ _ _ _
    have h1 (z : ℂ) : τ ((1 : ℝ) • a + ((1 - (1 : ℝ)) • L₀ + (1 : ℝ) • L₁) z)
        ![((1 - (1 : ℝ)) • L₀ + (1 : ℝ) • L₁) 1, ((1 - (1 : ℝ)) • L₀ + (1 : ℝ) • L₁) I] =
        (ρ / 2) ^ 2 * τ (a + T (0, (ρ / 2) • z)) ![T (0, 1), T (0, I)] := by
      have e1 (z : ℂ) : ((1 - (1 : ℝ)) • L₀ + (1 : ℝ) • L₁) z = (ρ / 2) • T (0, z) := by
        change (1 - (1 : ℝ)) • L₀ z + (1 : ℝ) • L₁ z = _
        rw [sub_self, zero_smul, one_smul, zero_add]
        rfl
      have e2 : T (0, (ρ / 2) • z) = (ρ / 2) • T (0, z) := by
        rw [← map_smul, Prod.smul_mk, smul_zero]
      rw [e1, e1, e1, one_smul, e2, apply_smul_pair]
    have h0 (z : ℂ) : τ ((0 : ℝ) • a + ((1 - (0 : ℝ)) • L₀ + (0 : ℝ) • L₁) z)
        ![((1 - (0 : ℝ)) • L₀ + (0 : ℝ) • L₁) 1, ((1 - (0 : ℝ)) • L₀ + (0 : ℝ) • L₁) I] =
        τ (0, z) ![(0, 1), (0, I)] := by
      simp [L₀]
    simp only [e, h1, h0] at key ⊢
    rw [← key, integral_const_mul, Measure.setIntegral_comp_smul_of_pos volume
      (fun z => τ (a + T (0, z)) ![T (0, 1), T (0, I)]) _ (by positivity : 0 < ρ / 2),
      smul_unitBall_of_pos (by positivity), finrank_real_complex, smul_eq_mul,
      mul_inv_cancel_left₀ (by positivity)]
  · have h1 := hZ _ ⟨hmem, hball s hs z hz.le⟩
    have h2 := (norm_snd_le _).trans (hT (0, z))
    have h3 : ‖((0 : ℂ), z)‖ = 1 := by simpa using hz
    set w := (m • T (0, z) - (0, z)).2 with hw
    have e : (s • a + ((1 - s) • L₀ + s • L₁) z).2 =
        (1 - s + s * (ρ / (2 * m))) • z + (s • a.2 + (s * (ρ / (2 * m))) • w) := by
      change s • a.2 + ((1 - s) • z + s • ((ρ / 2) • (T (0, z)).2)) =
        _ + (_ + _ • (m • (T (0, z)).2 - z))
      have e1 : s * (ρ / (2 * m)) * m = s * (ρ / 2) := by field_simp
      rw [smul_sub, smul_smul _ m, e1, smul_smul, add_smul]
      abel
    have hs0 := hs.1
    have hs1 := sub_nonneg.2 hs.2
    have h4 : ‖(1 - s + s * (ρ / (2 * m))) • z‖ = 1 - s + s * (ρ / (2 * m)) := by
      rw [norm_smul, hz, mul_one, Real.norm_of_nonneg (by positivity)]
    have h5 : ‖s • a.2 + (s * (ρ / (2 * m))) • w‖ ≤ s * δ + s * (ρ / (2 * m)) * (1 / 2) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs0, Real.norm_of_nonneg (by positivity)]
      gcongr
      exact h2.trans_eq (by rw [h3])
    have h6 := norm_sub_le ((1 - s + s * (ρ / (2 * m))) • z + (s • a.2 + (s * (ρ / (2 * m))) • w))
      (s • a.2 + (s * (ρ / (2 * m))) • w)
    rw [add_sub_cancel_right, h4, ← e] at h6
    have h7 : 4 * δ < ρ / (2 * m) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have h8 : δ < 1 := by nlinarith
    have h9 := h6.trans (add_le_add h1 h5)
    rcases hs0.eq_or_lt with h0 | h0
    · rw [← h0] at h9
      linarith
    · nlinarith [mul_lt_mul_of_pos_left h7 h0, mul_nonneg hs1 (sub_nonneg.2 h8.le)]

theorem le_of_cone {η θ t Y₁ Y₂ N M U V : ℝ} (hη : 0 < η) (hη5 : η ≤ 1 / 5) (hθ0 : 0 ≤ θ)
    (hθ : 50 * θ ≤ η) (hm : 0 < m) (hN : N = max Y₁ Y₂) (h1 : m * U ≤ Y₁ + θ * N)
    (h2 : Y₂ ≤ m * V + θ * N) (h3 : V ≤ 4 * η * max t U) (hM : 0 < M) (hMt : m * t ≤ M)
    (hMY : Y₁ ≤ M) (hY : 0 ≤ Y₁) : Y₂ ≤ 5 * η * M := by
  have hN0 : 0 ≤ N := hN ▸ hY.trans (le_max_left _ _)
  have h4 : m * max t U ≤ M + θ * N := by
    rw [mul_max_of_nonneg _ _ hm.le]
    exact max_le (by nlinarith [mul_nonneg hθ0 hN0]) (by linarith)
  have h5 : Y₂ ≤ 4 * η * (M + θ * N) + θ * N := by nlinarith [mul_le_mul_of_nonneg_left h3 hm.le]
  have h6 : 4 * η * (θ * N) ≤ θ * N := by nlinarith [mul_nonneg hθ0 hN0]
  rcases le_or_gt Y₂ M with h | h
  · have h7 : θ * N ≤ θ * M := mul_le_mul_of_nonneg_left (hN ▸ max_le hMY h) hθ0
    nlinarith
  · have h7 : θ * N ≤ θ * Y₂ := mul_le_mul_of_nonneg_left (hN ▸ max_le (hMY.trans h.le) le_rfl) hθ0
    nlinarith

/-- One scale: a thick curve that is flat at all larger scales is flat at the given one. -/
theorem exists_flat_of_larger (K : ℝ) {η : ℝ} (hη : 0 < η) (hη5 : η ≤ 1 / 5) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 < L ∧ ∀ J ε Z τ, 0 < ε → ε ≤ δ → IsNearlyStandard J K (ball 0 2) →
      (∀ w, ‖w‖ < 2 → ∀ x, J (w, 0) x = I • x) → IsThickCurve J K ε (ball 0 2) Z τ →
      ∫ p in ball 0 2, ‖τ p‖ ≤ K → ∫ z in ball 0 1, τ (0, z) ![(0, 1), (0, I)] = 1 →
      (∀ p ∈ Z ∩ ball 0 2, ‖p.2‖ ≤ δ) → ∀ w, ‖w‖ ≤ 1 → ∀ t, L * ε ≤ t →
      (∀ s, 2 * t ≤ s → ∃ c, ∀ p ∈ Z ∩ ball 0 2, ‖p.1 - w‖ ≤ s → ‖p.2 - c‖ ≤ η * s) →
        ∃ c, ∀ p ∈ Z ∩ ball 0 2, ‖p.1 - w‖ ≤ t → ‖p.2 - c‖ ≤ η * t := by
  set m := max 4 (64 * K)
  have hm4 : 4 ≤ m := le_max_left _ _
  have hmK : 64 * K ≤ m := le_max_right _ _
  have hm0 : 0 < m := by linarith
  obtain ⟨ρ, δ, L, hρ, hδ, hL, hρ1, hstep⟩ := exists_flat_step (64 * m ^ 2 * K)
    (show 0 < 5 * η by positivity) (show (0 : ℝ) < 1 / 20 by norm_num)
  obtain ⟨d, hd, hd1, hd2, hd3, hd4⟩ : ∃ d > 0, 4 * m * d ≤ δ ∧ 16 * m * d ≤ η * ρ ∧
      25 * (|K| * d) ≤ η ∧ |K| * d ≤ δ := by
    refine ⟨min (min (δ / (4 * m)) (η * ρ / (16 * m)))
      (min (η / (25 * (|K| + 1))) (δ / (|K| + 1))), by positivity, ?_, ?_, ?_, ?_⟩
    · rw [← le_div_iff₀' (by positivity)]
      exact (min_le_left _ _).trans (min_le_left _ _)
    · rw [← le_div_iff₀' (by positivity)]
      exact (min_le_left _ _).trans (min_le_right _ _)
    · have h1 : min (min (δ / (4 * m)) (η * ρ / (16 * m)))
          (min (η / (25 * (|K| + 1))) (δ / (|K| + 1))) ≤ η / (25 * (|K| + 1)) :=
        (min_le_right _ _).trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith [abs_nonneg K]
    · have h1 : min (min (δ / (4 * m)) (η * ρ / (16 * m)))
          (min (η / (25 * (|K| + 1))) (δ / (|K| + 1))) ≤ δ / (|K| + 1) :=
        (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith [abs_nonneg K]
  refine ⟨d, L, hd, hL, fun J ε Z τ hε hεd hJ hJ0 h hmass hone hZ w hw t ht hs => ?_⟩
  have hK : 0 ≤ K := by
    have h1 := (norm_nonneg _).trans (h.norm_le 0 (by simp))
    exact nonneg_of_mul_nonneg_left (by rwa [div_eq_mul_inv] at h1) (by positivity)
  rw [abs_of_nonneg hK] at hd3 hd4
  have ht0 : 0 < t := (mul_pos hL hε).trans_le ht
  by_cases hp : ∃ p₀ ∈ Z ∩ ball 0 2, ‖p₀.1 - w‖ ≤ t
  swap
  · exact ⟨0, fun p hp' h' => absurd ⟨p, hp', h'⟩ hp⟩
  obtain ⟨p₀, hp₀, hp₀w⟩ := hp
  rcases le_or_gt (ρ / (4 * m)) t with ht₀ | ht₀
  · refine ⟨0, fun p hp _ => ?_⟩
    rw [sub_zero]
    rw [div_le_iff₀ (by positivity)] at ht₀
    refine (hZ p hp).trans (le_of_mul_le_mul_left ?_ (by positivity : 0 < 16 * m))
    nlinarith
  rw [lt_div_iff₀ (by positivity)] at ht₀
  have hmd : 1 * d ≤ 1 / 4 := by nlinarith
  have hcone (q) (hq : q ∈ Z ∩ ball 0 2) : ‖q.2 - p₀.2‖ ≤ 4 * η * max t ‖q.1 - w‖ := by
    obtain ⟨c, hc⟩ := hs (max (2 * t) ‖q.1 - w‖) (le_max_left _ _)
    have h1 := hc q hq (le_max_right _ _)
    have h2 := hc p₀ hp₀ (hp₀w.trans ((by linarith : t ≤ 2 * t).trans (le_max_left _ _)))
    have h3 : max (2 * t) ‖q.1 - w‖ ≤ 2 * max t ‖q.1 - w‖ := max_le
      (by linarith [le_max_left t ‖q.1 - w‖])
      (by linarith [le_max_right t ‖q.1 - w‖, norm_nonneg (q.1 - w)])
    have h4 := norm_sub_le (q.2 - c) (p₀.2 - c)
    rw [sub_sub_sub_cancel_right] at h4
    nlinarith
  have ha2 : ‖p₀.2‖ ≤ d := hZ p₀ hp₀
  have ha1 : ‖(w, p₀.2)‖ ≤ 1 := norm_prod_le_iff.2 ⟨hw, ha2.trans (by linarith)⟩
  have ha : (w, p₀.2) ∈ ball (0 : ℂ × ℂ) 2 := mem_ball_zero_iff.2 (by linarith)
  have hJa (x : ℂ × ℂ) : ‖J (w, p₀.2) x - I • x‖ ≤ 2 * (K * d / 2) * ‖x‖ := by
    have h1 := hJ.norm_sub_le _ (w, 0) ha (mem_ball_zero_iff.2 (norm_prod_le_iff.2 ⟨hw, by simp⟩
      |>.trans_lt one_lt_two))
    rw [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_mk, norm_zero,
      max_eq_right (norm_nonneg _)] at h1
    rw [← hJ0 w (by linarith) x, ← sub_apply]
    refine ContinuousLinearMap.le_of_opNorm_le _ (h1.trans ?_) x
    nlinarith
  obtain ⟨T, hT0, hT⟩ := exists_equiv_apply_smul (hJ.apply_apply _ ha) (by linarith) hJa hm0
  have hT2 (y : ℂ × ℂ) : ‖m • T y - y‖ ≤ ‖y‖ / 2 := (hT y).trans (by nlinarith [norm_nonneg y])
  have hV : MapsTo (fun y => (w, p₀.2) + T y) (ball 0 ρ) (ball 0 2) := fun y hy => by
    have h1 := T.toContinuousLinearMap.le_of_opNorm_le (norm_le_div hm0 hT2) y
    have h2 : 2 / m * ‖y‖ ≤ 2 / 4 * 1 := by
      gcongr
      exact (mem_ball_zero_iff.1 hy).le.trans hρ1
    exact mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt
      ((add_le_add ha1 (h1.trans h2)).trans_lt (by norm_num)))
  have rel (y : ℂ × ℂ) : ‖m • (((w, p₀.2) + T y).1 - w) - y.1‖ ≤ K * d / 2 * ‖y‖ ∧
      ‖m • (((w, p₀.2) + T y).2 - p₀.2) - y.2‖ ≤ K * d / 2 * ‖y‖ := by
    rw [Prod.fst_add, Prod.snd_add, add_sub_cancel_left, add_sub_cancel_left]
    exact ⟨(norm_fst_le _).trans (hT y), (norm_snd_le _).trans (hT y)⟩
  have hcone' (y : ℂ × ℂ) (hy : (w, p₀.2) + T y ∈ Z ∩ ball 0 2) :
      ‖y.2‖ ≤ 5 * η * max (2 * m * t) ‖y.1‖ := by
    obtain ⟨h1, h2⟩ := rel y
    have h3 := norm_le_norm_sub_add (m • (((w, p₀.2) + T y).1 - w)) y.1
    have h4 := norm_le_norm_sub_add y.2 (m • (((w, p₀.2) + T y).2 - p₀.2))
    rw [norm_smul, Real.norm_of_nonneg hm0.le] at h3 h4
    rw [norm_sub_rev] at h4
    exact le_of_cone hη hη5 (θ := K * d / 2) (N := ‖y‖) (by positivity) (by linarith) hm0 rfl
      (by linarith) (by linarith) (hcone _ hy) (lt_max_of_lt_left (by positivity))
      (le_max_of_le_left (by nlinarith)) (le_max_right _ _) (norm_nonneg _)
  have hm2 : 64 * K ≤ 64 * m ^ 2 * K := by
    have := mul_le_mul_of_nonneg_right (one_le_pow₀ (by linarith : 1 ≤ m) (n := 2)) hK
    linarith
  refine (hstep _ (m * ε) _ _ (2 * m * t) (by positivity) (by nlinarith)
    (hJ.affine hK (by linarith) hmK hT2 hT0 hρ1 hV (by linarith)) (fun x => ?_)
    (h.affine hε isOpen_ball (by linarith) hT2 hV hm2) ?_
    ((h.integral_affine hZ hm4 hT2 ha1 ha2 (by nlinarith) hρ1).trans hone) (by nlinarith)
    (fun y hy => ?_) fun y hy => hcone' y ⟨hy.1, hV hy.2⟩).elim fun c hc =>
      ⟨p₀.2 + m⁻¹ • c, fun q hq hqt => ?_⟩
  · change T.symm (J ((w, p₀.2) + T 0) (T x)) = I • x
    rw [map_zero, add_zero, hT0, T.symm_apply_apply]
  · have hi : (fun y => (w, p₀.2) + T y) '' ball 0 ρ ⊆ ball 0 2 := hV.image_subset
    have h1 := h.integrableOn
    refine (integral_norm_comp_le hm0 hT2 measurableSet_ball (h1.mono_set hi)).trans
      (mul_le_mul_of_nonneg_left (le_trans ?_ hmass) (by positivity))
    exact setIntegral_mono_set h1.norm (ae_of_all _ fun _ => norm_nonneg _) hi.eventuallyLE
  · obtain ⟨-, h2⟩ := rel y
    have h4 := norm_le_norm_sub_add y.2 (m • (((w, p₀.2) + T y).2 - p₀.2))
    rw [norm_smul, Real.norm_of_nonneg hm0.le] at h4
    rw [norm_sub_rev] at h4
    have h5 := (norm_sub_le _ _).trans (add_le_add (hZ _ ⟨hy.1, hV hy.2⟩) ha2)
    have h6 : K * d / 2 * ‖y‖ ≤ δ / 2 * 1 := by
      gcongr
      exact (mem_ball_zero_iff.1 hy.2).le.trans hρ1
    linarith [mul_le_mul_of_nonneg_left h5 hm0.le]
  · set y := T.symm (q - (w, p₀.2)) with hy
    have hq' : (w, p₀.2) + T y = q := by rw [hy, T.apply_symm_apply, add_sub_cancel]
    have h1 : ‖q - (w, p₀.2)‖ ≤ t := by
      refine norm_prod_le_iff.2 ⟨hqt, (hcone q hq).trans ?_⟩
      rw [max_eq_left hqt]
      nlinarith
    have h2 := hT2 y
    have h3 := norm_le_norm_sub_add y (m • T y)
    rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg hm0.le, ← add_sub_cancel_left (w, p₀.2) (T y),
      hq'] at h3
    rw [← add_sub_cancel_left (w, p₀.2) (T y), hq'] at h2
    have h4 : ‖y‖ ≤ 2 * m * t := by linarith [mul_le_mul_of_nonneg_left h1 hm0.le]
    have h5 := hc y ⟨by rw [mem_preimage, hq']; exact hq.1, mem_ball_zero_iff.2 (by linarith)⟩
      ((norm_fst_le y).trans h4)
    have h6 := (rel y).2
    rw [hq'] at h6
    have h7 : K * d / 2 * ‖y‖ ≤ η / 50 * (2 * m * t) :=
      mul_le_mul (by linarith) h4 (norm_nonneg _) (by positivity)
    have h8 := norm_add_le (m • (q.2 - p₀.2) - y.2) (y.2 - c)
    rw [sub_add_sub_cancel] at h8
    have e : q.2 - (p₀.2 + m⁻¹ • c) = m⁻¹ • (m • (q.2 - p₀.2) - c) := by
      rw [smul_sub, inv_smul_smul₀ hm0.ne', sub_sub]
    rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hm0.le, inv_mul_le_iff₀ hm0]
    linarith [mul_pos (mul_pos hη hm0) ht0]

/-- **Flatness**: a thick curve near a simple holomorphic disc is flat at all scales that are large
against its width. -/
theorem exists_flat (K : ℝ) {η : ℝ} (hη : 0 < η) : ∃ δ L : ℝ, 0 < δ ∧ 0 < L ∧ ∀ J ε Z τ, 0 < ε →
    ε ≤ δ → IsNearlyStandard J K (ball 0 2) → (∀ w, ‖w‖ < 2 → ∀ x, J (w, 0) x = I • x) →
      IsThickCurve J K ε (ball 0 2) Z τ → ∫ p in ball 0 2, ‖τ p‖ ≤ K →
      ∫ z in ball 0 1, τ (0, z) ![(0, 1), (0, I)] = 1 → (∀ p ∈ Z ∩ ball 0 2, ‖p.2‖ ≤ δ) →
        ∀ w, ‖w‖ ≤ 1 → ∀ t, L * ε ≤ t → ∃ c, ∀ p ∈ Z ∩ ball 0 2, ‖p.1 - w‖ ≤ t → ‖p.1‖ ≤ 1 →
          ‖p.2 - c‖ ≤ η * t := by
  obtain ⟨δ, L, hδ, hL, h⟩ := exists_flat_of_larger K (η := min η (1 / 5)) (by positivity)
    (min_le_right _ _)
  set e := min η (1 / 5)
  have he : 0 < e := by positivity
  refine ⟨δ, L, hδ, hL, fun J ε Z τ hε hεδ hJ hJ0 hτ hmass hone hZ w hw t ht => ?_⟩
  have ht0 : 0 < t := (mul_pos hL hε).trans_le ht
  have key (k : ℕ) : ∀ t, L * ε ≤ t → δ / e ≤ 2 ^ k * t →
      ∃ c, ∀ p ∈ Z ∩ ball 0 2, ‖p.1 - w‖ ≤ t → ‖p.2 - c‖ ≤ e * t := by
    induction k with
    | zero =>
      refine fun t _ ht => ⟨0, fun p hp _ => ?_⟩
      rw [pow_zero, one_mul, div_le_iff₀' he] at ht
      rw [sub_zero]
      exact (hZ p hp).trans ht
    | succ k ih =>
      refine fun t ht htk => h J ε Z τ hε hεδ hJ hJ0 hτ hmass hone hZ w hw t ht fun s hs =>
        ih s ?_ ?_
      · linarith [mul_pos hL hε]
      · rw [pow_succ, mul_assoc] at htk
        exact htk.trans (by gcongr)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (δ / e / t) one_lt_two
  obtain ⟨c, hc⟩ := key k t ht ((div_lt_iff₀ ht0).1 hk).le
  exact ⟨c, fun p hp hpt _ => (hc p hp hpt).trans (by gcongr; exact min_le_left _ _)⟩

end EmbeddedContact
