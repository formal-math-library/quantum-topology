/-
Thick curves in other coordinates.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Affine
import Canon.Lemmas.EmbeddedContact.ThickCurve.Patches
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Thick curves in other coordinates

The inverse image of a thick curve under a change of coordinates is a thick curve of the same width,
near a compact set, if the integrals over discs that need not be flat are integers, too.

## Main results

* `EmbeddedContact.exists_isThickCurve_comp`.
-/

open Complex MeasureTheory Metric Set Topology
open scoped ContDiff

noncomputable section

namespace EmbeddedContact

variable {Ψ : ℂ × ℂ → ℂ × ℂ} {U V W s : Set (ℂ × ℂ)} {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {M : ℝ}

/-- On a compact set the derivative of a change of coordinates and its inverse are bounded. -/
private theorem exists_bound (hV : IsOpen V) (hΨ : ContDiffOn ℝ ∞ Ψ V)
    (h0 : ∀ p ∈ V, (fderiv ℝ Ψ p).IsInvertible) {C : Set (ℂ × ℂ)} (hC : IsCompact C) (hCV : C ⊆ V) :
    ∃ M, 1 ≤ M ∧ ∀ p ∈ C, ∃ e : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ, fderiv ℝ Ψ p = e ∧
      ‖fderiv ℝ Ψ p‖ ≤ M ∧ ‖e.symm.toContinuousLinearMap‖ ≤ M := by
  have h1 : ContinuousOn (fderiv ℝ Ψ) C :=
    (hΨ.continuousOn_fderiv_of_isOpen hV (by simp)).mono hCV
  have h2 : ContinuousOn (fun p => (fderiv ℝ Ψ p).inverse) C := fun p hp =>
    ((h0 p (hCV hp)).contDiffAt_map_inverse (n := 0)).continuousAt.comp_continuousWithinAt (h1 p hp)
  obtain ⟨M₁, hM₁⟩ := hC.exists_bound_of_continuousOn h1
  obtain ⟨M₂, hM₂⟩ := hC.exists_bound_of_continuousOn h2
  refine ⟨max 1 (max M₁ M₂), le_max_left _ _, fun p hp => ?_⟩
  obtain ⟨e, he⟩ := h0 p (hCV hp)
  refine ⟨e, he.symm, (hM₁ p hp).trans (by simp), ?_⟩
  have := hM₂ p hp
  rw [← he, ContinuousLinearMap.inverse_equiv] at this
  exact this.trans (by simp)

/-- The norm of a two-form in new coordinates. -/
private theorem norm_comp_le_sq {A : ℂ × ℂ →L[ℝ] ℂ × ℂ} (hA : ‖A‖ ≤ M)
    (σ : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) : ‖σ.compContinuousLinearMap A‖ ≤ M ^ 2 * ‖σ‖ := by
  refine (σ.norm_compContinuousLinearMap_le _).trans ?_
  rw [Fintype.card_fin, mul_comm]
  gcongr

private theorem norm_le_sq_comp {e : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ} (he : ‖e.symm.toContinuousLinearMap‖ ≤ M)
    (σ : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) :
    ‖σ‖ ≤ M ^ 2 * ‖σ.compContinuousLinearMap e.toContinuousLinearMap‖ := by
  refine le_of_eq_of_le (congrArg norm ?_) (norm_comp_le_sq he _)
  ext v
  exact congrArg σ (funext fun i => (e.apply_symm_apply (v i)).symm)

private theorem abs_det_le_pow_four {A : ℂ × ℂ →L[ℝ] ℂ × ℂ} (hA : ‖A‖ ≤ M) :
    |A.det| ≤ M ^ 4 := by
  simpa [Module.finrank_prod, finrank_real_complex] using
    abs_det_le_pow A ((norm_nonneg A).trans hA) fun y => A.le_of_opNorm_le hA y

private theorem one_le_pow_four_mul {e : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ}
    (he : ‖e.symm.toContinuousLinearMap‖ ≤ M) : 1 ≤ M ^ 4 * |e.toContinuousLinearMap.det| := by
  have e : e.symm.toContinuousLinearMap.det * e.toContinuousLinearMap.det = 1 :=
    LinearEquiv.det_symm_mul_det e.toLinearEquiv
  rw [← abs_one, ← e, abs_mul]
  gcongr
  exact abs_det_le_pow_four he

/-- The mass in new coordinates is comparable to the mass. -/
private theorem integral_norm_comp_le_and (hM : ∀ p ∈ s, ∃ e : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ,
      fderiv ℝ Ψ p = e ∧ ‖fderiv ℝ Ψ p‖ ≤ M ∧ ‖e.symm.toContinuousLinearMap‖ ≤ M)
    (hd : ∀ p ∈ s, DifferentiableAt ℝ Ψ p) (hi : InjOn Ψ s) (hs : MeasurableSet s)
    (hτ : IntegrableOn τ (Ψ '' s))
    (hτ' : IntegrableOn (fun p => (τ (Ψ p)).compContinuousLinearMap (fderiv ℝ Ψ p)) s) :
    ∫ p in s, ‖(τ (Ψ p)).compContinuousLinearMap (fderiv ℝ Ψ p)‖ ≤
        M ^ 6 * ∫ p in Ψ '' s, ‖τ p‖ ∧
      ∫ p in Ψ '' s, ‖τ p‖ ≤
        M ^ 6 * ∫ p in s, ‖(τ (Ψ p)).compContinuousLinearMap (fderiv ℝ Ψ p)‖ := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hd' (p) (hp : p ∈ s) := (hd p hp).hasFDerivAt.hasFDerivWithinAt (s := s)
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs hd' hi, ← integral_const_mul,
    ← integral_const_mul]
  constructor
  · refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hd' hi _).1
        hτ.norm).const_mul _) (ae_restrict_of_forall_mem hs fun p hp => ?_)
    obtain ⟨e, he, h1, h2⟩ := hM p hp
    have h3 := one_le_pow_four_mul h2
    rw [← he] at h3
    calc _ ≤ M ^ 2 * (1 * ‖τ (Ψ p)‖) := by rw [one_mul]; exact norm_comp_le_sq h1 _
      _ ≤ M ^ 2 * (M ^ 4 * |(fderiv ℝ Ψ p).det| * ‖τ (Ψ p)‖) := by gcongr
      _ = M ^ 6 * (|(fderiv ℝ Ψ p).det| * ‖τ (Ψ p)‖) := by ring
  · refine integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) (hτ'.norm.const_mul _)
      (ae_restrict_of_forall_mem hs fun p hp => ?_)
    obtain ⟨e, he, h1, h2⟩ := hM p hp
    have h3 := norm_le_sq_comp h2 (τ (Ψ p))
    rw [← he] at h3
    calc _ ≤ M ^ 4 * (M ^ 2 * ‖(τ (Ψ p)).compContinuousLinearMap (fderiv ℝ Ψ p)‖) :=
          mul_le_mul (abs_det_le_pow_four h1) h3 (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- Images of small balls contain balls. -/
private theorem exists_closedBall_subset_image (hV : IsOpen V) (hΨ : ContDiffOn ℝ ∞ Ψ V)
    (hWc : IsCompact (closure W)) (hWV : closure W ⊆ V) (hM1 : 1 ≤ M)
    (hM : ∀ p ∈ closure W, ∃ e : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ, fderiv ℝ Ψ p = e ∧ ‖fderiv ℝ Ψ p‖ ≤ M ∧
      ‖e.symm.toContinuousLinearMap‖ ≤ M) : ∃ ρ, 0 < ρ ∧ ∀ p r, 0 ≤ r → r < ρ →
        closedBall p r ⊆ W → closedBall (Ψ p) (r / (2 * M)) ⊆ Ψ '' closedBall p r := by
  have hu := hWc.uniformContinuousOn_of_continuous
    ((hΨ.continuousOn_fderiv_of_isOpen hV (by simp)).mono hWV)
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨ρ, hρ, hu⟩ := hu (2 * M)⁻¹ (by positivity)
  refine ⟨ρ, hρ, fun p r hr hrρ hpr => ?_⟩
  have hp : p ∈ closure W := subset_closure (hpr (mem_closedBall_self hr))
  obtain ⟨e, he, -, heM⟩ := hM p hp
  have ha : ApproximatesLinearOn Ψ (e : ℂ × ℂ →L[ℝ] ℂ × ℂ) (closedBall p r)
      (2 * M)⁻¹.toNNReal := by
    intro x hx y hy
    rw [Real.coe_toNNReal _ (by positivity)]
    refine (convex_closedBall p r).norm_image_sub_le_of_norm_fderiv_le' (fun z hz =>
      (hΨ.contDiffAt (hV.mem_nhds (hWV (subset_closure (hpr hz))))).differentiableAt (by simp))
      (fun z hz => ?_) hy hx
    rw [← he, ← dist_eq_norm]
    exact (hu z (subset_closure (hpr hz)) p hp ((mem_closedBall.1 hz).trans_lt hrρ)).le
  have := ha.surjOn_closedBall_of_nonlinearRightInverse e.toNonlinearRightInverse hr subset_rfl
  refine (closedBall_subset_closedBall ?_).trans this
  rw [Real.coe_toNNReal _ (by positivity), div_eq_inv_mul]
  gcongr
  have h1 : M⁻¹ ≤ ‖e.symm.toContinuousLinearMap‖⁻¹ :=
    inv_anti₀ e.norm_symm_pos heM
  have h2 : (2 * M)⁻¹ = M⁻¹ - (2 * M)⁻¹ := by field_simp; norm_num
  exact h2.trans_le (sub_le_sub_right h1 _)

/-- A flat disc in an open set becomes a smooth disc under a smooth map. -/
private theorem exists_contDiff_comp (hW : IsOpen W) (hΨ : ContDiffOn ℝ ∞ Ψ W) {p : ℂ × ℂ}
    {L : ℂ →L[ℝ] ℂ × ℂ} (hL : ∀ z, ‖z‖ ≤ 1 → p + L z ∈ W) : ∃ D : ℂ → ℂ × ℂ, ContDiff ℝ ∞ D ∧
      ∀ z, ‖z‖ ≤ 1 → D z = Ψ (p + L z) ∧ fderiv ℝ D z = (fderiv ℝ Ψ (p + L z)).comp L := by
  obtain ⟨D, hD, hDW, hDL⟩ := exists_contDiff_disc hW hL
  refine ⟨fun z => Ψ (D z), contDiffOn_univ.1 (hΨ.comp hD.contDiffOn fun z _ => hDW z),
    fun z hz => ⟨congrArg Ψ (hDL z hz).eq_of_nhds, ((hDL z hz).fun_comp Ψ).fderiv_eq.trans ?_⟩⟩
  exact (((hΨ.contDiffAt (hW.mem_nhds (hL z hz))).differentiableAt (by simp)).hasFDerivAt.comp z
    (L.hasFDerivAt.const_add p)).fderiv

/-- **Thick curves in other coordinates.** -/
theorem exists_isThickCurve_comp (hV : IsOpen V) (hΨ : ContDiffOn ℝ ∞ Ψ V) (hi : InjOn Ψ V)
    (h0 : ∀ p ∈ V, (fderiv ℝ Ψ p).IsInvertible)
    (hU : MapsTo Ψ V U) (hW : IsOpen W) (hWc : IsCompact (closure W)) (hWV : closure W ⊆ V)
    (K : ℝ) : ∃ K' δ : ℝ, 0 < δ ∧ ∀ J J' Z τ, ∀ ε : ℝ, 0 < ε → ε < δ → IsThickCurve J K ε U Z τ →
      (∀ D : ℂ → ℂ × ℂ, ContDiff ℝ ∞ D → MapsTo D (closedBall 0 1) U → (∀ z, ‖z‖ = 1 → D z ∉ Z) →
        ∃ m : ℤ, ∫ z in ball 0 1, τ (D z) ![fderiv ℝ D z 1, fderiv ℝ D z I] = m) →
      (∀ p ∈ W, ∀ u, fderiv ℝ Ψ p (J' p u) = J (Ψ p) (fderiv ℝ Ψ p u)) →
        IsThickCurve J' K' ε W (Ψ ⁻¹' Z)
            (fun p => (τ (Ψ p)).compContinuousLinearMap (fderiv ℝ Ψ p)) ∧
          ∫ p in W, ‖(τ (Ψ p)).compContinuousLinearMap (fderiv ℝ Ψ p)‖ ≤
            K' * ∫ p in Ψ '' W, ‖τ p‖ := by
  obtain ⟨M, hM1, hM⟩ := exists_bound hV hΨ h0 hWc hWV
  obtain ⟨ρ, hρ, hball⟩ := exists_closedBall_subset_image hV hΨ hWc hWV hM1 hM
  have hWV' := subset_closure.trans hWV
  have hM6 : 1 ≤ M ^ 6 := one_le_pow₀ hM1
  refine ⟨2 * M ^ 6 * (|K| + 1), ρ / (2 * M * (|K| + 1)), by positivity,
    fun J J' Z τ ε hε hεδ h hD hJ => ?_⟩
  set K' := 2 * M ^ 6 * (|K| + 1)
  have hdΨ (p) (hp : p ∈ V) : DifferentiableAt ℝ Ψ p :=
    (hΨ.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)
  have hopen : IsOpen (Ψ '' W) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨e, he⟩ := h0 q (hWV' hq)
    have h1 := (hΨ.contDiffAt (hV.mem_nhds (hWV' hq))).hasStrictFDerivAt (by simp)
    rw [← he] at h1
    rw [← HasStrictFDerivAt.map_nhds_eq_of_equiv h1]
    exact Filter.image_mem_map (hW.mem_nhds hq)
  have hWU : Ψ '' W ⊆ U := image_subset_iff.2 fun p hp => hU (hWV' hp)
  have hτ' : ContDiffOn ℝ ∞ (fun p => (τ (Ψ p)).compContinuousLinearMap (fderiv ℝ Ψ p)) W :=
    Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      ((h.contDiffOn.comp (hΨ.mono hWV') (hU.mono_left hWV')).prodMk
        ((hΨ.fderiv_of_isOpen hV (by simp)).mono hWV'))
  have hM' (p) (hp : p ∈ W) := hM p (subset_closure hp)
  have hn (p) (hp : p ∈ W) : ‖fderiv ℝ Ψ p‖ ≤ M := let ⟨_, _, h, _⟩ := hM' p hp; h
  have hK0 (p) (hp : p ∈ W) : 0 ≤ K := by
    have h1 := (norm_nonneg _).trans (h.norm_le _ (hU (hWV' hp)))
    exact nonneg_of_mul_nonneg_left (by rwa [div_eq_mul_inv] at h1) (by positivity)
  have hMK : M ^ 2 * K ≤ K' :=
    calc _ ≤ M ^ 2 * |K| := by gcongr; exact le_abs_self K
      _ ≤ M ^ 6 * |K| := by gcongr; norm_num
      _ ≤ 2 * M ^ 6 * (|K| + 1) := by nlinarith [mul_nonneg (zero_le_one.trans hM6) (abs_nonneg K)]
  have hnorm (p) (hp : p ∈ W) :
      ‖(τ (Ψ p)).compContinuousLinearMap (fderiv ℝ Ψ p)‖ ≤ K' / ε ^ 2 := by
    refine (norm_comp_le_sq (hn p hp) _).trans ?_
    calc _ ≤ M ^ 2 * (K / ε ^ 2) := by gcongr; exact h.norm_le _ (hU (hWV' hp))
      _ = M ^ 2 * K / ε ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hτi' : IntegrableOn (fun p => (τ (Ψ p)).compContinuousLinearMap (fderiv ℝ Ψ p)) W :=
    .of_bound ((measure_mono subset_closure).trans_lt hWc.measure_lt_top)
      (hτ'.continuousOn.aestronglyMeasurable hW.measurableSet) _
      (ae_restrict_of_forall_mem hW.measurableSet hnorm)
  have hτi : IntegrableOn τ (Ψ '' W) :=
    .of_bound ((measure_mono (image_mono subset_closure)).trans_lt
      (hWc.image_of_continuousOn (hΨ.continuousOn.mono hWV)).measure_lt_top)
      ((h.contDiffOn.continuousOn.mono hWU).aestronglyMeasurable hopen.measurableSet) _
      (ae_restrict_of_forall_mem hopen.measurableSet fun p hp => h.norm_le p (hWU hp))
  have hmass (s) (hs : s ⊆ W) (hs' : MeasurableSet s) := integral_norm_comp_le_and
    (fun p hp => hM' p (hs hp)) (fun p hp => hdΨ p (hWV' (hs hp))) (hi.mono (hs.trans hWV')) hs'
    (hτi.mono_set (image_mono hs)) (hτi'.mono_set hs)
  refine ⟨⟨hτ', fun p hp => ?_, fun p hp hpZ => ?_, hnorm, fun p hp x => ?_,
    fun p hp x y => ?_, fun p hp hpW => ?_, fun p L hLW hLZ => ?_⟩, ?_⟩
  · have h1 := (h.contDiffOn.contDiffAt (Filter.mem_of_superset
      (hopen.mem_nhds (mem_image_of_mem Ψ hp)) hWU)).differentiableAt (by simp)
    rw [extDeriv_pullback (r := 2) h1 ((hΨ.contDiffAt (hV.mem_nhds (hWV' hp))).of_le
      (WithTop.coe_le_coe.2 le_top)) (by simp),
      h.extDeriv_eq_zero _ (hU (hWV' hp))]
    rfl
  · rw [h.eq_zero _ (hU (hWV' hp)) hpZ]
    rfl
  · rw [comp_apply_pair, hJ p hp]
    refine (neg_le_neg ?_).trans (h.neg_le _ (hU (hWV' hp)) (fderiv ℝ Ψ p x))
    have := hK0 p hp
    calc _ ≤ K / ε * (M * ‖x‖) ^ 2 := by
          gcongr
          exact ContinuousLinearMap.le_of_opNorm_le _ (hn p hp) x
      _ = M ^ 2 * K / ε * ‖x‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  · rw [comp_apply_pair, comp_apply_pair, hJ p hp, hJ p hp]
    refine (h.abs_sub_le _ (hU (hWV' hp)) _ _).trans ?_
    have := hK0 p hp
    calc _ ≤ K / ε * (M * ‖x‖) * (M * ‖y‖) := by
          gcongr <;> exact ContinuousLinearMap.le_of_opNorm_le _ (hn p hp) _
      _ = M ^ 2 * K / ε * ‖x‖ * ‖y‖ := by ring
      _ ≤ _ := by gcongr
  · have hpW' : p ∈ W := hpW (mem_closedBall_self (by positivity))
    have hK : 0 < K := by
      refine (hK0 p hpW').lt_of_ne' fun h1 => ?_
      have h2 := h.le_integral _ hp (by simpa [h1] using hU (hWV' hpW'))
      rw [h1, zero_mul] at h2
      exact h2.not_gt (by positivity)
    have hMK' : M ^ 6 * K < K' := by
      have : 0 < M ^ 6 * K := by positivity
      rw [← abs_of_pos hK] at this ⊢
      exact lt_of_lt_of_eq (b := 2 * (M ^ 6 * |K|) + 2 * M ^ 6) (by linarith) (by ring)
    have hr : 2 * M * K * ε < K' * ε := by
      refine mul_lt_mul_of_pos_right ?_ hε
      calc _ ≤ 2 * M ^ 6 * |K| := by
            rw [abs_of_pos hK]
            gcongr
            exact le_self_pow₀ hM1 (by norm_num)
        _ < _ := mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
    have hB : ball p (K' * ε) ⊆ W := ball_subset_closedBall.trans hpW
    have h1 := hball p (2 * M * K * ε) (by positivity) (by
      rw [lt_div_iff₀ (by positivity)] at hεδ
      rw [← abs_of_pos hK]
      nlinarith [mul_pos hε (one_pos.trans_le hM1)])
      ((closedBall_subset_closedBall hr.le).trans hpW)
    rw [show 2 * M * K * ε / (2 * M) = K * ε by field_simp] at h1
    have h3 : closedBall (Ψ p) (K * ε) ⊆ Ψ '' ball p (K' * ε) :=
      h1.trans (image_mono (closedBall_subset_ball hr))
    have h4 := setIntegral_mono_set (hτi.mono_set (image_mono hB)).norm
      (ae_of_all _ fun _ => norm_nonneg _) (ball_subset_closedBall.trans h3).eventuallyLE
    calc _ ≤ K * ∫ q in ball (Ψ p) (K * ε), ‖τ q‖ :=
          h.le_integral _ hp (h3.trans ((image_mono hB).trans hWU))
      _ ≤ K * (M ^ 6 * _) :=
          mul_le_mul_of_nonneg_left (h4.trans (hmass _ hB measurableSet_ball).2) hK.le
      _ = M ^ 6 * K * _ := by rw [← mul_assoc, mul_comm K]
      _ ≤ _ := mul_le_mul_of_nonneg_right hMK'.le (integral_nonneg fun _ => norm_nonneg _)
  · obtain ⟨D, hD1, hD2⟩ := exists_contDiff_comp hW (hΨ.mono hWV') hLW
    obtain ⟨m, hm⟩ := hD D hD1
      (fun z hz => by
        rw [(hD2 z (by simpa using hz)).1]
        exact hU (hWV' (hLW z (by simpa using hz))))
      (fun z hz => by rw [(hD2 z hz.le).1]; exact hLZ z hz)
    refine ⟨m, hm ▸ setIntegral_congr_fun measurableSet_ball fun z hz => ?_⟩
    obtain ⟨h1, h2⟩ := hD2 z (mem_ball_zero_iff.1 hz).le
    rw [h1, h2]
    exact comp_apply_pair _ _ _ _
  · refine (hmass W subset_rfl hW.measurableSet).1.trans ?_
    gcongr
    nlinarith [abs_nonneg K]

end EmbeddedContact
