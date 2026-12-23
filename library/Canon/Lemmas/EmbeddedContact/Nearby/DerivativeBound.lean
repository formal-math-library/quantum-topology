/-
Bounds of the derivatives of solutions of equations in the plane that are nearly holomorphic.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.HolderBound
import Canon.Lemmas.EmbeddedContact.Nearby.WeakSmooth
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The derivatives of solutions of nearly holomorphic equations are Hölder continuous

Let `F` be a smooth function on a disc with `∂F / ∂s + i ∂F / ∂t = H (z, F, ∂F / ∂s, ∂F / ∂t)`.
The first derivatives of `H` are bounded, and its slope in the derivatives is small.  The partial
derivatives of `F` solve equations of the same kind.  So `F` and its partial derivatives are bounded
and Hölder continuous on a smaller disc, with constants that depend on the norm in `L²` only.

## Main definitions

* `FloerAnalysis.discJet F z`: the value and the partial derivatives of `F` at `z`.

## Main results

* `FloerAnalysis.exists_forall_norm_discJet_sub_le`: the bounds of the value and the derivatives.
* `FloerAnalysis.exists_forall_norm_discJet_le`: small functions have small derivatives.
-/

open Complex MeasureTheory Metric Set Filter
open scoped ContDiff Topology

noncomputable section

namespace FloerAnalysis

/-- The value and the partial derivatives of a function on the plane. -/
def discJet (F : ℂ → ℂ) (z : ℂ) : ℂ × ℂ × ℂ := (F z, fderiv ℝ F z 1, fderiv ℝ F z I)

/-- The partial derivatives are bounded by the derivative. -/
theorem norm_discJet_snd_le (F : ℂ → ℂ) (z : ℂ) : ‖(discJet F z).2‖ ≤ ‖fderiv ℝ F z‖ :=
  max_le (by simpa [discJet] using (fderiv ℝ F z).le_opNorm 1)
    (by simpa [discJet] using (fderiv ℝ F z).le_opNorm I)

/-- The jet of a smooth function is smooth. -/
theorem contDiffOn_discJet {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (discJet F) U := by
  have h := hF.fderiv_of_isOpen hU (m := ∞) (by simp)
  exact hF.prodMk ((h.clm_apply contDiffOn_const).prodMk (h.clm_apply contDiffOn_const))

/-- A root is small near zero. -/
theorem exists_forall_mul_rpow_le (C : ℝ) {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) :
    ∃ s > 0, s ≤ ρ ∧ ∀ t ∈ Ico 0 s, C * t ^ (1 / 3 : ℝ) ≤ κ := by
  have h1 : ContinuousAt (fun t : ℝ => C * t ^ (1 / 3 : ℝ)) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 (1 / 3) (.inr (by norm_num)))
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), C * t ^ (1 / 3 : ℝ) < κ := by
    refine h1.eventually_lt_const ?_
    simp [hκ]
  obtain ⟨s, hs, h⟩ := Metric.eventually_nhds_iff_ball.1 h2
  refine ⟨min s ρ, lt_min hs hρ, min_le_right _ _, fun t ht => (h t ?_).le⟩
  rw [mem_ball_zero_iff, Real.norm_of_nonneg ht.1]
  exact ht.2.trans_le (min_le_left _ _)

/-- A linear map of the plane is bounded by its values at the unit vectors. -/
theorem norm_le_two_mul_of_apply_le {L : ℂ →L[ℝ] ℂ} {a : ℝ} (h1 : ‖L 1‖ ≤ a) (hI : ‖L I‖ ≤ a) :
    ‖L‖ ≤ 2 * a := by
  have ha : 0 ≤ a := (norm_nonneg _).trans h1
  refine L.opNorm_le_bound (by positivity) fun w => ?_
  have h2 : L w = w.re • L 1 + w.im • L I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp
  rw [h2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h3 := mul_le_mul (abs_re_le_norm w) h1 (norm_nonneg _) (norm_nonneg w)
  have h4 := mul_le_mul (abs_im_le_norm w) hI (norm_nonneg _) (norm_nonneg w)
  linarith

/-- A small function with Hölder continuous derivatives has small derivatives. -/
theorem exists_forall_norm_discJet_le (C : ℝ) {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) :
    ∃ μ > 0, ∀ {F : ℂ → ℂ}, (∀ ζ ∈ ball (0 : ℂ) ρ, DifferentiableAt ℝ F ζ) →
      (∀ ζ ∈ ball (0 : ℂ) ρ, ‖discJet F ζ - discJet F 0‖ ≤ C * ‖ζ‖ ^ (1 / 3 : ℝ)) →
      (∀ ζ ∈ ball (0 : ℂ) ρ, ‖F ζ‖ ≤ μ) → ‖discJet F 0‖ ≤ κ := by
  obtain ⟨s, hs, hsρ, hsC⟩ := exists_forall_mul_rpow_le C hρ (by positivity : 0 < κ / 4)
  refine ⟨min κ (κ * s / 8), by positivity, fun {F} hF hd hFμ => ?_⟩
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  have hsub : ball (0 : ℂ) s ⊆ ball 0 ρ := ball_subset_ball hsρ
  have h1 (ζ : ℂ) (hζ : ζ ∈ ball 0 s) : ‖fderiv ℝ F ζ - fderiv ℝ F 0‖ ≤ κ / 2 := by
    have k1 := (hd ζ (hsub hζ)).trans (hsC ‖ζ‖ ⟨norm_nonneg _, mem_ball_zero_iff.1 hζ⟩)
    have k2 := (norm_snd_le _).trans k1
    have k3 : ‖fderiv ℝ F ζ 1 - fderiv ℝ F 0 1‖ ≤ κ / 4 := (norm_fst_le _).trans k2
    have k4 : ‖fderiv ℝ F ζ I - fderiv ℝ F 0 I‖ ≤ κ / 4 := (norm_snd_le _).trans k2
    exact (norm_le_two_mul_of_apply_le k3 k4).trans_eq (by ring)
  have h2 (e : ℂ) (he : ‖e‖ = 1) : ‖fderiv ℝ F 0 e‖ ≤ κ := by
    have k1 : ‖((s / 2 : ℝ) : ℂ) * e‖ = s / 2 := by
      rw [norm_mul, he, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
    have k2 : ((s / 2 : ℝ) : ℂ) * e ∈ ball (0 : ℂ) s := by
      rw [mem_ball_zero_iff, k1]
      linarith
    have k3 := (convex_ball (0 : ℂ) s).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
      (fun ζ hζ => hF ζ (hsub hζ)) h1 (mem_ball_self hs) k2
    rw [sub_zero, k1, ← real_smul, map_smul] at k3
    have k4 := norm_le_norm_add_norm_sub (F ((s / 2 : ℝ) • e) - F 0) ((s / 2) • fderiv ℝ F 0 e)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at k4
    have k5 := norm_sub_le (F ((s / 2 : ℝ) • e)) (F 0)
    have k6 := (hFμ _ (hsub k2)).trans (min_le_right _ _)
    have k7 := (hFμ 0 h0).trans (min_le_right _ _)
    rw [← real_smul] at k6
    have k8 : s / 2 * ‖fderiv ℝ F 0 e‖ ≤ s / 2 * κ := by linarith
    exact le_of_mul_le_mul_left k8 (by positivity)
  exact max_le ((hFμ 0 h0).trans (min_le_left _ _)) (max_le (h2 1 norm_one) (h2 I norm_I))

/-- **The derivatives of solutions of nearly holomorphic equations** are bounded and Hölder
continuous. -/
theorem exists_forall_norm_discJet_sub_le : ∃ ε₀ > 0, ∀ K ρ : ℝ, 0 < ρ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {U : Set (ℝ × ℝ)} {ε : ℝ} {H : (ℝ × ℝ) × ℂ × ℂ × ℂ → ℂ}, IsOpen U → IsSmallTerm U K ε H →
      ε ≤ ε₀ → MapsTo equivRealProdCLM (ball 0 ρ) U → (∀ z ∈ U, ‖H (z, 0)‖ ≤ K) →
      ∀ {F : ℂ → ℂ} {N : ℝ}, 0 ≤ N → ContDiffOn ℝ ∞ F (ball 0 ρ) →
        eLpNorm (discJet F) 2 (volume.restrict (ball 0 ρ)) ≤ ENNReal.ofReal N →
        (∀ z ∈ ball (0 : ℂ) ρ, fderiv ℝ F z 1 + I * fderiv ℝ F z I =
          H (equivRealProdCLM z, discJet F z)) →
        ∀ z ∈ ball (0 : ℂ) (ρ / 4), ‖discJet F z‖ ≤ C * (1 + N) ∧ ∀ w ∈ ball (0 : ℂ) (ρ / 4),
          ‖discJet F z - discJet F w‖ ≤ C * (1 + N) * ‖z - w‖ ^ (1 / 3 : ℝ) := by
  obtain ⟨ε, hε, h⟩ := exists_forall_ball_norm_sub_le_rpow
  refine ⟨min ε (1 / 2), lt_min hε (by norm_num), fun K ρ hρ => ?_⟩
  obtain ⟨C₁, hC₁, h1⟩ := h |K| ρ (abs_nonneg K) hρ
  obtain ⟨C₂, hC₂, h2⟩ := h (3 * |K|) (ρ / 2) (by positivity) (by positivity)
  set b₀ := |K| * (1 + 2 * |K|) * (1 + C₁ * (|K| + 1))
  have hb₀ : 0 ≤ b₀ := by positivity
  refine ⟨C₁ * (|K| + 1) + C₂ * (b₀ + 1), by positivity,
    fun {U ε' H} hU hH hε' hm hH0 {F N} hN hF hFN he => ?_⟩
  have hK := hH.bound_nonneg
  rw [abs_of_nonneg hK] at *
  have hε1 : ε' ≤ ε := hε'.trans (min_le_left _ _)
  have hε2 : ε' ≤ 1 / 2 := hε'.trans (min_le_right _ _)
  have hH1 (z : ℂ) (hz : z ∈ ball 0 ρ) : ‖fderiv ℝ F z 1 + I * fderiv ℝ F z I‖ ≤
      K + K * ‖F z‖ + ε' * ‖(discJet F z).2‖ := by
    rw [he z hz]
    exact (hH.norm_le hU (hm hz) _).trans
      (add_le_add (add_le_add (hH0 _ (hm hz)) le_rfl) le_rfl)
  have h3 := h1 F K N hK hN hF ((eLpNorm_mono fun z => norm_fst_le (discJet F z)).trans hFN)
    fun z hz => (hH1 z hz).trans (add_le_add le_rfl
      (mul_le_mul hε1 (norm_discJet_snd_le F z) (norm_nonneg _) hε.le))
  have h5 : K + N ≤ (K + 1) * (1 + N) := by nlinarith
  -- the equation bounds one partial derivative by the other
  have hp (d : ℂ) (hd : d = 1 ∨ d = I) (z : ℂ) (hz : z ∈ ball 0 ρ) :
      ‖discJet F z‖ ≤ ‖F z‖ + 2 * K * (1 + ‖F z‖) + 2 * ‖fderiv ℝ F z d‖ := by
    have k1 := hH1 z hz
    have k2 := norm_le_norm_add_norm_sub' (fderiv ℝ F z 1) (-(I * fderiv ℝ F z I))
    have k3 := norm_le_norm_add_norm_sub' (-(I * fderiv ℝ F z I)) (fderiv ℝ F z 1)
    rw [norm_sub_rev] at k3
    rw [sub_neg_eq_add, norm_neg, norm_mul, norm_I, one_mul] at k2 k3
    have k4 : ε' * ‖(discJet F z).2‖ ≤ ‖(discJet F z).2‖ / 2 := by
      have := mul_le_mul_of_nonneg_right hε2 (norm_nonneg (discJet F z).2)
      linarith
    have k5 : ‖(discJet F z).2‖ = max ‖fderiv ℝ F z 1‖ ‖fderiv ℝ F z I‖ := rfl
    have k6 : ‖discJet F z‖ = max ‖F z‖ ‖(discJet F z).2‖ := rfl
    have k7 : 0 ≤ 2 * K * (1 + ‖F z‖) := by positivity
    rw [k6]
    have k8 := norm_nonneg (fderiv ℝ F z d)
    have k9 := norm_nonneg (F z)
    refine max_le (by linarith) ?_
    rcases hd with rfl | rfl <;> rcases max_cases ‖fderiv ℝ F z 1‖ ‖fderiv ℝ F z I‖ with hm | hm <;>
      rw [k5] at k4 ⊢ <;> nlinarith
  -- the partial derivatives
  have hS : ball (0 : ℂ) (ρ / 2) ⊆ ball 0 ρ := ball_subset_ball (by linarith)
  have hdF := hF.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)
  have hd2 (d : ℂ) (hd : d = 1 ∨ d = I) (z : ℂ) (hz : z ∈ ball 0 ρ) :
      ‖fderiv ℝ (fun z => fderiv ℝ F z d) z 1 + I * fderiv ℝ (fun z => fderiv ℝ F z d) z I‖ ≤
        K * (1 + ‖discJet F z‖ + ‖fderiv ℝ F z d‖) +
          ε' * ‖fderiv ℝ (fun z => fderiv ℝ F z d) z‖ := by
    have n1 : ball (0 : ℂ) ρ ∈ 𝓝 z := isOpen_ball.mem_nhds hz
    set D := fderiv ℝ (fderiv ℝ F) z with hD
    have k1 : HasFDerivAt (fderiv ℝ F) D z :=
      ((hdF.contDiffAt n1).differentiableAt (by simp)).hasFDerivAt
    have k2 (w : ℂ) : HasFDerivAt (fun z => fderiv ℝ F z w)
        ((ContinuousLinearMap.apply ℝ ℂ w).comp D) z :=
      (ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt.comp z k1
    have k3 (u w : ℂ) : D u w = D w u :=
      (((hF.contDiffAt n1).of_le (WithTop.coe_le_coe.2 le_top :
        ((2 : ℕ∞) : WithTop ℕ∞) ≤ ∞)).isSymmSndFDerivAt (by simp)).eq u w
    have k4 : HasFDerivAt (fun z => H (equivRealProdCLM z, discJet F z)) _ z :=
      ((hH.contDiffOn.contDiffAt ((hU.prod isOpen_univ).mem_nhds
        ⟨hm hz, mem_univ _⟩)).differentiableAt (by simp)).hasFDerivAt.comp z
        ((equivRealProdCLM.hasFDerivAt (x := z)).prodMk
          (((hF.contDiffAt n1).differentiableAt (by simp)).hasFDerivAt.prodMk
            ((k2 1).prodMk (k2 I))))
    have k5 := ((k2 1).add ((k2 I).const_mul I)).unique
      (k4.congr_of_eventuallyEq (eventually_of_mem n1 he))
    have k6 := DFunLike.congr_fun k5 d
    have k7 (u : ℂ) : fderiv ℝ (fun z => fderiv ℝ F z d) z u = D d u := by
      rw [(k2 d).fderiv, ← k3]
      rfl
    have k8 := hH.fderiv_le_add (x := (equivRealProdCLM z, discJet F z)) (hm hz)
      (equivRealProdCLM d, fderiv ℝ F z d, D d 1, D d I)
    have k9 : ‖equivRealProdCLM d‖ ≤ 1 := by rcases hd with rfl | rfl <;> simp
    have k10 : ‖(D d 1, D d I)‖ ≤ ‖fderiv ℝ (fun z => fderiv ℝ F z d) z‖ := by
      rw [← k7, ← k7]
      exact norm_discJet_snd_le _ z
    rw [k7, k7]
    refine (congrArg norm k6).trans_le (k8.trans (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_of_le_one_right (by positivity) k9) le_rfl) hK)
      (mul_le_mul_of_nonneg_left k10 hH.slope_nonneg)))
  have key (d : ℂ) (hd : d = 1 ∨ d = I) (z : ℂ) (hz : z ∈ ball (0 : ℂ) (ρ / 4)) :
      ‖fderiv ℝ F z d‖ ≤ C₂ * (b₀ * (1 + N) + N) ∧ ∀ w ∈ ball (0 : ℂ) (ρ / 4),
        ‖fderiv ℝ F z d - fderiv ℝ F w d‖ ≤ C₂ * (b₀ * (1 + N) + N) * ‖z - w‖ ^ (1 / 3 : ℝ) := by
    have k1 := h2 (fun z => fderiv ℝ F z d) (b₀ * (1 + N)) N (by positivity) hN
      ((hdF.clm_apply contDiffOn_const).mono hS) ?_ ?_
    · rw [show ρ / 2 / 2 = ρ / 4 by ring] at k1
      exact k1 z hz
    · refine (eLpNorm_mono_measure _ (Measure.restrict_mono hS le_rfl)).trans
        ((eLpNorm_mono fun z => ?_).trans hFN)
      rcases hd with rfl | rfl
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    · intro z hz
      have k2 := hd2 d hd z (hS hz)
      have k3 := hp d hd z (hS hz)
      have k4 : 1 + ‖F z‖ ≤ (1 + C₁ * (K + 1)) * (1 + N) := by
        have := mul_le_mul_of_nonneg_left h5 hC₁
        linarith [(h3 z hz).1]
      have k5 : ε' * ‖fderiv ℝ (fun z => fderiv ℝ F z d) z‖ ≤
          ε * ‖fderiv ℝ (fun z => fderiv ℝ F z d) z‖ := by gcongr
      have k6 : K * (1 + ‖discJet F z‖ + ‖fderiv ℝ F z d‖) ≤
          K * ((1 + 2 * K) * (1 + ‖F z‖) + 3 * ‖fderiv ℝ F z d‖) :=
        mul_le_mul_of_nonneg_left (by linarith) hK
      have k7 : K * ((1 + 2 * K) * (1 + ‖F z‖)) ≤ b₀ * (1 + N) := by
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k4 (by positivity))
          hK).trans_eq ?_
        simp only [b₀, abs_of_nonneg hK]
        ring
      linarith
  have h6 : C₂ * (b₀ * (1 + N) + N) ≤ C₂ * (b₀ + 1) * (1 + N) := by
    have := mul_le_mul_of_nonneg_left
      (show b₀ * (1 + N) + N ≤ (b₀ + 1) * (1 + N) by linarith) hC₂
    linarith
  have h7 : C₁ * (K + N) ≤ C₁ * (K + 1) * (1 + N) := by
    have := mul_le_mul_of_nonneg_left h5 hC₁
    linarith
  have h8 : C₂ * (b₀ + 1) * (1 + N) ≤ (C₁ * (K + 1) + C₂ * (b₀ + 1)) * (1 + N) := by
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  have h9 : C₁ * (K + 1) * (1 + N) ≤ (C₁ * (K + 1) + C₂ * (b₀ + 1)) * (1 + N) := by
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have h10 : ball (0 : ℂ) (ρ / 4) ⊆ ball 0 (ρ / 2) := ball_subset_ball (by linarith)
  intro z hz
  refine ⟨max_le ((h3 z (h10 hz)).1.trans (h7.trans h9)) (max_le
    ((key 1 (.inl rfl) z hz).1.trans (h6.trans h8))
    ((key I (.inr rfl) z hz).1.trans (h6.trans h8))), fun w hw => ?_⟩
  have h11 : 0 ≤ ‖z - w‖ ^ (1 / 3 : ℝ) := by positivity
  refine max_le (((h3 z (h10 hz)).2 w (h10 hw)).trans
    (mul_le_mul_of_nonneg_right (h7.trans h9) h11)) (max_le ?_ ?_)
  · exact ((key 1 (.inl rfl) z hz).2 w hw).trans (mul_le_mul_of_nonneg_right (h6.trans h8) h11)
  · exact ((key I (.inr rfl) z hz).2 w hw).trans (mul_le_mul_of_nonneg_right (h6.trans h8) h11)

end FloerAnalysis
