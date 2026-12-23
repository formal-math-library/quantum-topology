/-
Small complex graphs over a cylinder.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.Clamp
import Canon.Lemmas.EmbeddedContact.Nearby.DerivativeBound
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Basic

/-!
# Small complex graphs have small slopes

Let the graph of a function over a part of a cylinder be complex for a structure in a fibred tube.
If the function is small, so is its derivative.

If the derivative were not small, we could rescale the function about a point where the derivative
is large, such that it is one there and at most two nearby.  The rescaled function solves a nearly
holomorphic equation, so its derivative is Hölder continuous.  This is impossible for a very small
function.

## Main results

* `EmbeddedContact.exists_forall_norm_fderiv_le`: small complex graphs have small slopes.
-/

open Complex EmbeddedContact.Ends FloerAnalysis MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

namespace EmbeddedContact

/-- The equation of a complex graph in rescaled coordinates, for all values and all slopes. -/
private def slopeTerm (k : ℝ × ℂ → ℝ × ℝ × ℂ) (χ χ' : ℂ → ℂ) (r t : ℝ)
    (x : (ℝ × ℝ) × ℂ × ℂ × ℂ) : ℂ :=
  let κ := k (t + r * x.1.2, χ x.2.1)
  I * (r • κ.2.2 - κ.1 • χ' x.2.2.1 - κ.2.1 • χ' x.2.2.2)

/-- This equation is nearly holomorphic. -/
private theorem isSmallTerm_slopeTerm {k : ℝ × ℂ → ℝ × ℝ × ℂ} {χ χ' : ℂ → ℂ} {A B C r t δ : ℝ}
    (hk : ContDiff ℝ ∞ k) (hB : 0 ≤ B)
    (hkB : ∀ p : ℝ × ℂ, ‖p.2‖ < 1 → ‖k p‖ ≤ B * ‖p.2‖ ∧ ‖fderiv ℝ k p‖ ≤ B) (hr : 0 ≤ r)
    (hrA : r ≤ A) (hC : 0 ≤ C) (hχ : ContDiff ℝ ∞ χ) (hχC : ∀ w, ‖fderiv ℝ χ w‖ ≤ C)
    (hδ : δ ≤ 1) (hχδ : ∀ w, ‖χ w‖ < δ) (hχ' : ContDiff ℝ ∞ χ') (hχC' : ∀ w, ‖fderiv ℝ χ' w‖ ≤ C)
    (h3 : ∀ w, ‖χ' w‖ ≤ 3) :
    IsSmallTerm univ (B * (A + 6) * (A + C) + 2 * B * C) (2 * B * δ * C)
      (slopeTerm k χ χ' r t) := by
  have hA : 0 ≤ A := hr.trans hrA
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hχδ 0).le
  have key (x y : (ℝ × ℝ) × ℂ × ℂ × ℂ) : ∃ (κ κ' : ℝ × ℝ × ℂ), ‖κ‖ ≤ B * δ ∧
      ‖κ'‖ ≤ B * (A * ‖y.1‖ + C * ‖y.2.1‖) ∧ fderiv ℝ (slopeTerm k χ χ' r t) x y =
        I * (r • κ'.2.2 - (κ.1 • fderiv ℝ χ' x.2.2.1 y.2.2.1 + κ'.1 • χ' x.2.2.1) -
          (κ.2.1 • fderiv ℝ χ' x.2.2.2 y.2.2.2 + κ'.2.1 • χ' x.2.2.2)) := by
    set p : ℝ × ℂ := (t + r * x.1.2, χ x.2.1)
    have hp : ‖p.2‖ < 1 := (hχδ _).trans_le hδ
    refine ⟨k p, fderiv ℝ k p (r * y.1.2, fderiv ℝ χ x.2.1 y.2.1), ?_, ?_, ?_⟩
    · exact (hkB p hp).1.trans (mul_le_mul_of_nonneg_left (hχδ _).le hB)
    · refine ((fderiv ℝ k p).le_of_opNorm_le (hkB p hp).2 _).trans (mul_le_mul_of_nonneg_left ?_ hB)
      have k1 : ‖r * y.1.2‖ ≤ A * ‖y.1‖ := by
        rw [norm_mul, Real.norm_of_nonneg hr]
        exact mul_le_mul hrA (norm_snd_le _) (norm_nonneg _) hA
      have k2 := (fderiv ℝ χ x.2.1).le_of_opNorm_le (hχC _) y.2.1
      exact max_le (k1.trans (le_add_of_nonneg_right (by positivity)))
        (k2.trans (le_add_of_nonneg_left (by positivity)))
    · have x1 : HasFDerivAt (fun x : (ℝ × ℝ) × ℂ × ℂ × ℂ => x.1) (.fst ℝ _ _) x := hasFDerivAt_fst
      have x2 : HasFDerivAt (fun x : (ℝ × ℝ) × ℂ × ℂ × ℂ => x.2) (.snd ℝ _ _) x := hasFDerivAt_snd
      have dk := (hk.differentiable (by simp) p).hasFDerivAt.comp x
        (((x1.snd.const_mul r).const_add t).prodMk
          ((hχ.differentiable (by simp) x.2.1).hasFDerivAt.comp x x2.fst))
      have d1 := (hχ'.differentiable (by simp) x.2.2.1).hasFDerivAt.comp x x2.snd.fst
      have d2 := (hχ'.differentiable (by simp) x.2.2.2).hasFDerivAt.comp x x2.snd.snd
      exact DFunLike.congr_fun ((((dk.snd.snd.const_smul r).sub (dk.fst.smul d1)).sub
        (dk.snd.fst.smul d2)).const_mul I).fderiv y
  have hd (w u : ℂ) : ‖fderiv ℝ χ' w u‖ ≤ C * ‖u‖ := (fderiv ℝ χ' w).le_of_opNorm_le (hχC' w) u
  refine ⟨by positivity, by positivity, ?_, fun x _ P => ?_, fun x _ y => ?_⟩
  · refine ContDiff.contDiffOn ?_
    unfold slopeTerm
    fun_prop
  · obtain ⟨κ, κ', k1, k2, k3⟩ := key x (0, 0, P)
    have k4 : κ' = 0 := norm_le_zero_iff.1 (by simpa using k2)
    have k5 : ‖κ.1 • fderiv ℝ χ' x.2.2.1 P.1‖ ≤ B * δ * (C * ‖P‖) := by
      rw [norm_smul]
      exact mul_le_mul ((norm_fst_le κ).trans k1) ((hd _ _).trans (by gcongr; exact norm_fst_le P))
        (norm_nonneg _) (by positivity)
    have k6 : ‖κ.2.1 • fderiv ℝ χ' x.2.2.2 P.2‖ ≤ B * δ * (C * ‖P‖) := by
      rw [norm_smul]
      exact mul_le_mul (((norm_fst_le κ.2).trans (norm_snd_le κ)).trans k1)
        ((hd _ _).trans (by gcongr; exact norm_snd_le P)) (norm_nonneg _) (by positivity)
    rw [k3, k4, norm_mul, norm_I, one_mul]
    simp only [Prod.fst_zero, Prod.snd_zero, zero_smul, smul_zero, add_zero, zero_sub]
    rw [← neg_add', norm_neg]
    exact (norm_add_le _ _).trans (by linarith)
  · obtain ⟨κ, κ', k1, k2, k3⟩ := key x y
    have k4 : ‖r • κ'.2.2‖ ≤ A * ‖κ'‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr]
      exact mul_le_mul hrA ((norm_snd_le κ'.2).trans (norm_snd_le κ')) (norm_nonneg _) hA
    have k5 (a a' : ℝ) (w u : ℂ) (ha : ‖a‖ ≤ ‖κ‖) (ha' : ‖a'‖ ≤ ‖κ'‖) (hu : ‖u‖ ≤ ‖y.2‖) :
        ‖a • fderiv ℝ χ' w u + a' • χ' w‖ ≤ B * (C * ‖y.2‖) + ‖κ'‖ * 3 := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]
        exact mul_le_mul (ha.trans (k1.trans (mul_le_of_le_one_right hB hδ)))
          ((hd _ _).trans (by gcongr)) (norm_nonneg _) hB
      · rw [norm_smul]
        exact mul_le_mul ha' (h3 w) (norm_nonneg _) (norm_nonneg _)
    have k6 := k5 κ.1 κ'.1 x.2.2.1 y.2.2.1 (norm_fst_le κ) (norm_fst_le κ')
      ((norm_fst_le y.2.2).trans (norm_snd_le y.2))
    have k7 := k5 κ.2.1 κ'.2.1 x.2.2.2 y.2.2.2 ((norm_fst_le κ.2).trans (norm_snd_le κ))
      ((norm_fst_le κ'.2).trans (norm_snd_le κ')) ((norm_snd_le y.2.2).trans (norm_snd_le y.2))
    rw [k3, norm_mul, norm_I, one_mul]
    have k8 : ‖κ'‖ ≤ B * ((A + C) * (‖y.1‖ + ‖y.2‖)) := by
      refine k2.trans (mul_le_mul_of_nonneg_left ?_ hB)
      have := mul_le_mul_of_nonneg_left (norm_fst_le y.2) hC
      nlinarith [mul_nonneg hA (norm_nonneg y.2), mul_nonneg hC (norm_nonneg y.1)]
    have k9 : ‖y.1‖ + ‖y.2‖ ≤ (1 + ‖x.2‖) * ‖y.1‖ + ‖y.2‖ := by
      nlinarith [mul_nonneg (norm_nonneg x.2) (norm_nonneg y.1)]
    calc _ ≤ (A + 6) * ‖κ'‖ + 2 * B * C * ‖y.2‖ := by
          refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
          linarith
      _ ≤ (A + 6) * (B * ((A + C) * (‖y.1‖ + ‖y.2‖))) + 2 * B * C * (‖y.1‖ + ‖y.2‖) := by
          gcongr
          exact le_add_of_nonneg_left (norm_nonneg _)
      _ = (B * (A + 6) * (A + C) + 2 * B * C) * (‖y.1‖ + ‖y.2‖) := by ring
      _ ≤ _ := by gcongr

/-- **Small complex graphs** in a fibred tube have small slopes. -/
theorem exists_forall_norm_fderiv_le (B : ℝ) {η : ℝ} (hη : 0 < η) : ∃ δ > 0,
    ∀ K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ, IsFibredTube K →
      (∀ p : ℝ × ℂ, ‖p.2‖ < 1 → ‖fderiv ℝ K p‖ ≤ B) → ∀ (f : ℝ × ℝ → ℂ) (x₀ : ℝ × ℝ),
      ContDiffOn ℝ ∞ f (ball x₀ (1 / 2)) → (∀ x ∈ ball x₀ (1 / 2), ‖f x‖ < δ ∧
        IsComplexSlope K (x.2, f x) (fderiv ℝ f x)) → ‖fderiv ℝ f x₀‖ ≤ η := by
  obtain ⟨C, hC, hχ⟩ := exists_ball_clamp ℂ
  obtain ⟨ε₀, hε₀, h1⟩ := exists_forall_norm_discJet_sub_le
  obtain ⟨η', hη', hηη'⟩ : ∃ η' > 0, η = 2 * η' := ⟨η / 2, half_pos hη, by ring⟩
  obtain ⟨C₁, hC₁, h1⟩ := h1 (|B| * (η'⁻¹ + 6) * (η'⁻¹ + C) + 2 * |B| * C) (η' / 8) (by positivity)
  set μ := (volume : Measure ℂ).restrict (ball 0 (η' / 8))
  set N := (μ univ ^ (2 : ENNReal).toReal⁻¹).toReal * 2
  have hN : 0 ≤ N := by positivity
  obtain ⟨μ', hμ', h2⟩ := exists_forall_norm_discJet_le (C₁ * (1 + N))
    (by positivity : 0 < η' / 8 / 4) (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨δ, hδ, hδ1, hδμ, hδε⟩ : ∃ δ > 0, 2 * δ ≤ 1 ∧ δ ≤ μ' ∧ 2 * |B| * (2 * δ) * C ≤ ε₀ := by
    refine ⟨min (min (1 / 2) μ') (ε₀ / (4 * |B| * C + 1)), by positivity, ?_, ?_, ?_⟩
    · linarith [(min_le_left (min (1 / 2) μ') (ε₀ / (4 * |B| * C + 1))).trans (min_le_left _ _)]
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · have k1 := min_le_right (min (1 / 2) μ') (ε₀ / (4 * |B| * C + 1))
      rw [le_div_iff₀ (by positivity)] at k1
      have k2 : 0 < min (min (1 / 2) μ') (ε₀ / (4 * |B| * C + 1)) := by positivity
      linarith
  refine ⟨δ, hδ, fun K hK hKB f x₀ hf hfx => ?_⟩
  have hB : |B| = B := abs_of_nonneg ((norm_nonneg (fderiv ℝ K 0)).trans (hKB 0 (by simp)))
  rw [hB] at h1 hδε
  obtain ⟨χ, hχs, hχ1, hχ2, hχ3⟩ := hχ hδ.le (by linarith : δ < 2 * δ)
  obtain ⟨χ', hχ's, hχ'1, hχ'2, hχ'3⟩ := hχ two_pos.le (by norm_num : (2 : ℝ) < 3)
  have hlip {χ : ℂ → ℂ} (h : ∀ w w', ‖χ w - χ w'‖ ≤ C * ‖w - w'‖) (w : ℂ) : ‖fderiv ℝ χ w‖ ≤ C :=
    norm_fderiv_le_of_lip' ℝ hC.le (.of_forall fun w' => h w' w)
  -- the field of the graph
  set k : ℝ × ℂ → ℝ × ℝ × ℂ := fun p => K p (1, 0, 0) - (0, 1, 0)
  have hk : ContDiff ℝ ∞ k := (hK.contDiff.clm_apply contDiff_const).sub contDiff_const
  have hB0 : 0 ≤ B := hB ▸ abs_nonneg B
  have hkd (p : ℝ × ℂ) (hp : ‖p.2‖ < 1) : ‖fderiv ℝ k p‖ ≤ B := by
    refine ContinuousLinearMap.opNorm_le_bound _ hB0 fun u => ?_
    have k1 : fderiv ℝ k p u = fderiv ℝ K p u (1, 0, 0) := by
      have k1 := (((hK.contDiff.differentiable (by simp) p).hasFDerivAt.clm_apply
        (hasFDerivAt_const ((1, 0, 0) : ℝ × ℝ × ℂ) p)).sub_const ((0, 1, 0) : ℝ × ℝ × ℂ)).fderiv
      simpa using DFunLike.congr_fun k1 u
    rw [k1]
    refine ((fderiv ℝ K p u).le_opNorm _).trans ?_
    rw [show ‖((1, 0, 0) : ℝ × ℝ × ℂ)‖ = 1 by simp [Prod.norm_def], mul_one]
    exact (fderiv ℝ K p).le_of_opNorm_le (hKB p hp) u
  have hkB (p : ℝ × ℂ) (hp : ‖p.2‖ < 1) : ‖k p‖ ≤ B * ‖p.2‖ ∧ ‖fderiv ℝ k p‖ ≤ B := by
    refine ⟨?_, hkd p hp⟩
    have k1 : k (p.1, 0) = 0 := by simp [k, hK.apply_height]
    have k2 := (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
      (f := fun w => k (p.1, w)) (f' := fun w => (fderiv ℝ k (p.1, w)).comp (.inr ℝ ℝ ℂ)) (C := B)
      (fun w _ => ((hk.differentiable (by simp) (p.1, w)).hasFDerivAt.comp w
        (hasFDerivAt_prodMk_right p.1 w)).hasFDerivWithinAt)
      (fun w hw => ?_) (mem_ball_self one_pos) (mem_ball_zero_iff.2 hp)
    · rwa [k1, sub_zero, sub_zero] at k2
    · refine ((fderiv ℝ k (p.1, w)).opNorm_comp_le _).trans ?_
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (ContinuousLinearMap.norm_inr_le_one ℝ ℝ ℂ)).trans (hkd _ (mem_ball_zero_iff.1 hw))
  -- the function in the complex coordinate
  set e := equivRealProdCLM
  set z₀ := e.symm x₀
  set F := f ∘ e
  have he : MapsTo e (ball z₀ (1 / 2)) (ball x₀ (1 / 2)) := fun z hz => by
    have k1 : e z - x₀ = e (z - z₀) := by rw [map_sub, ContinuousLinearEquiv.apply_symm_apply]
    rw [mem_ball_iff_norm, k1]
    exact (equivRealProd_apply_le _).trans_lt (mem_ball_iff_norm.1 hz)
  have hF : ContDiffOn ℝ ∞ F (ball z₀ (1 / 2)) := hf.comp e.contDiff.contDiffOn he
  have hFd (z w : ℂ) : fderiv ℝ F z w = fderiv ℝ f (e z) (e w) :=
    DFunLike.congr_fun (e.comp_right_fderiv (f := f) (x := z)) w
  have e1 : e 1 = (1, 0) := by simp [e]
  have e2 : e I = (0, 1) := by simp [e]
  have hFe (z : ℂ) (hz : z ∈ ball z₀ (1 / 2)) : fderiv ℝ F z 1 + I * fderiv ℝ F z I =
      I * ((k (z.im, F z)).2.2 - (k (z.im, F z)).1 • fderiv ℝ F z 1 -
        (k (z.im, F z)).2.1 • fderiv ℝ F z I) := by
    obtain ⟨w, hw⟩ := (hfx _ (he hz)).2 (1, 0)
    have k1 : K (z.im, F z) (1, 0, fderiv ℝ f (e z) (1, 0)) =
        k (z.im, F z) + (0, 1, I * fderiv ℝ F z 1) := by
      have k2 := hK.apply_fibre (z.im, F z) (fderiv ℝ F z 1)
      rw [← e1, ← hFd, show ((1, 0, fderiv ℝ F z 1) : ℝ × ℝ × ℂ) =
        (1, 0, 0) + (0, 0, fderiv ℝ F z 1) by simp, map_add, k2]
      simp [k, sub_eq_add_neg, add_assoc]
    have k2 := k1.symm.trans hw
    have k3 : fderiv ℝ f (e z) w = w.1 • fderiv ℝ F z 1 + w.2 • fderiv ℝ F z I := by
      rw [hFd, hFd, e1, e2, ← map_smul, ← map_smul, ← map_add]
      simp
    have k4 : (k (z.im, F z)).1 + 0 = w.1 := congrArg (fun q => q.1) k2
    have k5 : (k (z.im, F z)).2.1 + 1 = w.2 := congrArg (fun q => q.2.1) k2
    have k6 : (k (z.im, F z)).2.2 + I * fderiv ℝ F z 1 = fderiv ℝ f (e z) w :=
      congrArg (fun q => q.2.2) k2
    rw [k3, ← k4, ← k5] at k6
    simp only [real_smul, add_zero, ofReal_add, ofReal_one] at k6 ⊢
    linear_combination -I * k6 + fderiv ℝ F z 1 * I_mul_I
  by_contra! h
  have h3 : η' < ‖fderiv ℝ F z₀‖ := by
    by_contra! h3
    refine h.not_ge (ContinuousLinearMap.opNorm_le_bound _ hη.le fun p => ?_)
    have k1 : fderiv ℝ f x₀ p = fderiv ℝ F z₀ (e.symm p) := by simp [hFd, z₀]
    have k2 : ‖e.symm p‖ ≤ 2 * ‖p‖ := by
      rw [equivRealProdCLM_symm_apply]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, mul_one, norm_real, norm_real, two_mul]
      exact add_le_add (norm_fst_le p) (norm_snd_le p)
    rw [k1, hηη', mul_comm 2, mul_assoc]
    exact ((fderiv ℝ F z₀).le_of_opNorm_le h3 _).trans (mul_le_mul_of_nonneg_left k2 hη'.le)
  -- the point where the slope is largest, in a sense
  have hsub : closedBall z₀ (1 / 4) ⊆ ball z₀ (1 / 2) := closedBall_subset_ball (by norm_num)
  have hFc : ContinuousOn (fun z => (1 / 4 - ‖z - z₀‖) * ‖fderiv ℝ F z‖) (closedBall z₀ (1 / 4)) :=
    (by fun_prop : Continuous fun z => 1 / 4 - ‖z - z₀‖).continuousOn.mul
      ((hF.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).mono hsub).norm
  obtain ⟨y, hy, hmax⟩ := (isCompact_closedBall z₀ (1 / 4)).exists_isMaxOn
    ⟨z₀, mem_closedBall_self (by norm_num)⟩ hFc
  set m := ‖fderiv ℝ F y‖
  set d := 1 / 4 - ‖y - z₀‖
  have hdm : η' / 4 < d * m := by
    have k1 : (1 / 4 - ‖z₀ - z₀‖) * ‖fderiv ℝ F z₀‖ ≤ d * m :=
      hmax (mem_closedBall_self (by norm_num))
    rw [sub_self, norm_zero, sub_zero] at k1
    linarith
  have hd0 : 0 ≤ d := sub_nonneg.2 (mem_closedBall_iff_norm.1 hy)
  have hm0 : 0 < m := by
    by_contra! k1
    nlinarith
  have hdl : d ≤ 1 / 4 := sub_le_self _ (norm_nonneg _)
  have hmη : η' < m := by nlinarith
  set r := m⁻¹
  have hr : 0 < r := inv_pos.2 hm0
  have hrη : r ≤ η'⁻¹ := inv_anti₀ hη' hmη.le
  have hrd : r * (η' / 8) ≤ d / 2 := by
    rw [inv_mul_le_iff₀ hm0]
    linarith
  have hin (x : ℂ) (hx : x ∈ ball (0 : ℂ) (η' / 8)) : y + r • x ∈ closedBall z₀ (1 / 4) ∧
      ‖fderiv ℝ F (y + r • x)‖ ≤ 2 * m := by
    have k1 : ‖y + r • x - z₀‖ ≤ 1 / 4 - d / 2 := by
      have k2 : y + r • x - z₀ = (y - z₀) + r • x := by abel
      rw [k2]
      refine (norm_add_le _ _).trans ?_
      have k3 : ‖r • x‖ ≤ d / 2 := by
        rw [norm_smul, Real.norm_of_nonneg hr.le]
        exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hx).le hr.le).trans hrd
      simp only [d] at k3 ⊢
      linarith
    have k2 : y + r • x ∈ closedBall z₀ (1 / 4) :=
      mem_closedBall_iff_norm.2 (k1.trans (by linarith))
    have k3 : (1 / 4 - ‖y + r • x - z₀‖) * ‖fderiv ℝ F (y + r • x)‖ ≤ d * m := hmax k2
    have hd0' : 0 < d := by
      by_contra! k4
      nlinarith
    have k4 : d / 2 * ‖fderiv ℝ F (y + r • x)‖ ≤ d / 2 * (2 * m) := by
      refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (k3.trans_eq (by ring))
      linarith
    exact ⟨k2, le_of_mul_le_mul_left k4 (by positivity)⟩
  -- the rescaled function
  set G : ℂ → ℂ := fun x => F (y + r • x)
  have hGs : ContDiffOn ℝ ∞ G (ball 0 (η' / 8)) :=
    hF.comp (by fun_prop : ContDiff ℝ ∞ fun x : ℂ => y + r • x).contDiffOn
      fun x hx => hsub (hin x hx).1
  have hGd (x : ℂ) (hx : x ∈ ball (0 : ℂ) (η' / 8)) (w : ℂ) :
      fderiv ℝ G x w = r • fderiv ℝ F (y + r • x) w := by
    have k1 : HasFDerivAt G _ x := HasFDerivAt.comp (g := F) (f := fun x => y + r • x) x
      ((hF.contDiffAt (isOpen_ball.mem_nhds (hsub (hin x hx).1))).differentiableAt
        (by simp)).hasFDerivAt (((hasFDerivAt_id x).const_smul r).const_add y)
    rw [k1.fderiv]
    simp
  have hG2 (x : ℂ) (hx : x ∈ ball (0 : ℂ) (η' / 8)) (w : ℂ) (hw : ‖w‖ = 1) :
      ‖fderiv ℝ G x w‖ ≤ 2 := by
    rw [hGd x hx, norm_smul, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hm0]
    refine ((fderiv ℝ F (y + r • x)).le_of_opNorm_le (hin x hx).2 w).trans_eq ?_
    rw [hw]
    ring
  have hGδ (x : ℂ) (hx : x ∈ ball (0 : ℂ) (η' / 8)) : ‖G x‖ ≤ δ :=
    (hfx _ (he (hsub (hin x hx).1))).1.le
  have hGN : eLpNorm (discJet G) 2 μ ≤ ENNReal.ofReal N := by
    have k1 : ∀ᵐ x ∂μ, ‖discJet G x‖ ≤ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact max_le ((hGδ x hx).trans (by linarith)) (max_le (hG2 x hx 1 norm_one)
        (hG2 x hx I norm_I))
    refine (eLpNorm_le_of_ae_bound k1).trans_eq ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal]
    exact ENNReal.rpow_ne_top_of_nonneg (by simp) (by simpa [μ] using measure_ball_lt_top.ne)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (η' / 8) := mem_ball_self (by positivity)
  have hH := isSmallTerm_slopeTerm (t := y.im) hk hB0 hkB hr.le hrη hC.le hχs (hlip hχ3) hδ1 hχ2
    hχ's (hlip hχ'3) fun w => (hχ'2 w).le
  have h4 := h1 isOpen_univ hH hδε (mapsTo_univ _ _) (fun z _ => ?_) hN hGs hGN fun x hx => ?_
  · have hsub' : ball (0 : ℂ) (η' / 8 / 4) ⊆ ball 0 (η' / 8) := ball_subset_ball (by linarith)
    have h5 := h2 (F := G) (fun ζ hζ => (hGs.contDiffAt (isOpen_ball.mem_nhds
      (hsub' hζ))).differentiableAt (by simp)) (fun ζ hζ => by
        simpa using (h4 ζ hζ).2 0 (mem_ball_self (by positivity)))
      fun ζ hζ => (hGδ ζ (hsub' hζ)).trans hδμ
    have h6 (w : ℂ) (hw : ‖fderiv ℝ G 0 w‖ ≤ 1 / 4) : ‖fderiv ℝ F y w‖ ≤ m / 4 := by
      rw [hGd 0 h0, smul_zero, add_zero, norm_smul, Real.norm_of_nonneg hr.le,
        inv_mul_le_iff₀ hm0] at hw
      linarith
    have h7 := (norm_snd_le _).trans h5
    have h8 : m ≤ 2 * (m / 4) := norm_le_two_mul_of_apply_le
      (h6 1 ((norm_fst_le _).trans h7)) (h6 I ((norm_snd_le _).trans h7))
    linarith
  · have k1 : k (y.im + r * z.2, χ 0) = 0 := by
      rw [hχ1 0 (norm_zero.trans_le hδ.le)]
      exact norm_le_zero_iff.1 (by simpa using (hkB (y.im + r * z.2, 0) (by simp)).1)
    simp only [slopeTerm, Prod.fst_zero, Prod.snd_zero, k1, smul_zero, zero_smul, sub_zero,
      mul_zero, norm_zero]
    positivity
  · have k1 := hFe _ (hsub (hin x hx).1)
    have k2 : slopeTerm k χ χ' r y.im (e x, discJet G x) = I * (r • (k (y.im + r * x.im, G x)).2.2 -
        (k (y.im + r * x.im, G x)).1 • fderiv ℝ G x 1 -
          (k (y.im + r * x.im, G x)).2.1 • fderiv ℝ G x I) := by
      simp only [slopeTerm, discJet, hχ1 _ (hGδ x hx), hχ'1 _ (hG2 x hx 1 norm_one),
        hχ'1 _ (hG2 x hx I norm_I)]
      rfl
    have k3 : (y + r • x).im = y.im + r * x.im := by simp
    rw [k3] at k1
    rw [k2, hGd x hx, hGd x hx]
    change _ = I * (r • (k (y.im + r * x.im, F (y + r • x))).2.2 - _ - _)
    simp only [real_smul] at k1 ⊢
    linear_combination (r : ℂ) * k1

end EmbeddedContact
