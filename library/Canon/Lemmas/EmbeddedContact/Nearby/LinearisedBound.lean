/-
Bounds of the derivatives of solutions of linearised equations in the plane.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.DerivativeBound

/-!
# The derivatives of solutions of linearised equations

Let `h` be a smooth function on a disc with `∂h / ∂s + i ∂h / ∂t = F (z, h, ∂h / ∂s, ∂h / ∂t)`,
where the slope of `F` in the derivatives is small, and let `k` solve the linearised equation.  Then
the derivative of `k` in the middle of the disc is bounded by the supremum of `|k|`.

## Main results

* `FloerAnalysis.exists_forall_eLpNorm_fderiv_le`: the estimate in `Lᵖ` for functions that are
  nearly holomorphic.
* `FloerAnalysis.exists_forall_norm_fderiv_le_of_linearised`: the bound of the derivative.
-/

open Complex MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

namespace FloerAnalysis

/-- **Functions that are nearly holomorphic** up to a term in `Lᵖ` have derivatives in `Lᵖ`. -/
theorem exists_forall_eLpNorm_fderiv_le {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ⊤) : ∃ ε₀ > 0,
    ∀ r R : ℝ, 0 < r → r < R → ∃ C : ℝ≥0, ∀ {ε : ℝ} {g : ℂ → ℂ} {b : ℂ → ℝ} {U : Set ℂ}, 0 ≤ ε →
      ε ≤ ε₀ → IsOpen U → closedBall 0 R ⊆ U → ContDiffOn ℝ ∞ g U →
      ContinuousOn b (closedBall 0 R) → (∀ z ∈ closedBall (0 : ℂ) R, 0 ≤ b z ∧
        ‖fderiv ℝ g z 1 + I * fderiv ℝ g z I‖ ≤ b z + ε * ‖fderiv ℝ g z‖) →
      eLpNorm (fderiv ℝ g) p (volume.restrict (closedBall 0 r)) ≤
        C * (eLpNorm b p (volume.restrict (closedBall 0 R)) +
          eLpNorm g p (volume.restrict (closedBall 0 R))) := by
  obtain ⟨C, hC⟩ := LP.exists_eLpNorm_fderiv_le hp hp'
  refine ⟨(2 * (C + 1))⁻¹, by positivity, fun r R hr hrR => ?_⟩
  obtain ⟨χ, c, hc, hχ, hs, ho, hb⟩ :=
    exists_forall_cutoff_disc (by linarith : 0 < (r + R) / 2) (by linarith : (r + R) / 2 < R)
  refine ⟨2 * C * (1 + 3 * c.toNNReal), fun {ε g b U} hε0 hε hU hRU hg hbc hgb => ?_⟩
  set h := fun z => χ z • g z with hh
  set S := closedBall (0 : ℂ) R
  have hzero {z : ℂ} (hz : z ∉ S) : h =ᶠ[𝓝 z] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hs h)] with x hx
    simp [hh, hx]
  have hsm : ContDiff ℝ ∞ h := contDiff_smul_of_tsupport_subset hU hg hχ (hs.trans hRU)
  have hcχ : HasCompactSupport χ :=
    (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_tsupport χ) hs
  have hcs : HasCompactSupport h := hcχ.smul_right
  have hε1 : ε ≤ 1 := hε.trans (inv_le_one_of_one_le₀ (by linarith [C.coe_nonneg]))
  have hpt (z : ℂ) : ‖fderiv ℝ h z 1 + I * fderiv ℝ h z I‖ ≤
      ‖S.indicator (fun z => b z + 3 * c * ‖g z‖) z + ε * ‖fderiv ℝ h z‖‖ := by
    by_cases hz : z ∈ S
    · have h1 := norm_dbar_smul_le (m := 0) (w := 0)
        ((hg.contDiffAt (hU.mem_nhds (hRU hz))).differentiableAt (by simp))
        (hχ.differentiable (by simp) z) (hgb z hz).1 le_rfl hε0 hε1 (by simpa using (hgb z hz).2)
        (hb z).1 (hb z).2.1 (hb z).2.2
      rw [smul_zero, add_zero, zero_add] at h1
      rw [indicator_of_mem hz]
      exact h1.trans (le_abs_self _)
    · rw [(hzero hz).fderiv_eq]
      simp
  have hX : eLpNorm (fderiv ℝ h) p volume ≠ ⊤ :=
    ((hsm.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hcs.fderiv ℝ)).eLpNorm_ne_top
  have hk (k : ℝ) (hk : 0 ≤ k) {V : Type} [NormedAddCommGroup V] (f : ℂ → V) (μ : Measure ℂ) :
      eLpNorm (fun z => k * ‖f z‖) p μ = ENNReal.ofReal k * eLpNorm f p μ := by
    have h2 := eLpNorm_const_smul k (fun z => ‖f z‖) p μ
    rw [eLpNorm_norm, Real.enorm_of_nonneg hk] at h2
    exact h2
  have hp1 : 1 ≤ p := one_le_two.trans hp
  have hbm : AEStronglyMeasurable b (volume.restrict S) :=
    hbc.aestronglyMeasurable isClosed_closedBall.measurableSet
  have hgm : AEStronglyMeasurable g (volume.restrict S) :=
    (hg.continuousOn.mono hRU).aestronglyMeasurable isClosed_closedBall.measurableSet
  set N := eLpNorm b p (volume.restrict S) + eLpNorm g p (volume.restrict S)
  set X := eLpNorm (fderiv ℝ h) p volume
  have h1 : eLpNorm (fun z => fderiv ℝ h z 1 + I * fderiv ℝ h z I) p volume ≤
      (1 + 3 * ENNReal.ofReal c) * N + ENNReal.ofReal ε * X := by
    refine (eLpNorm_mono hpt).trans ((eLpNorm_add_le
      ((aestronglyMeasurable_indicator_iff isClosed_closedBall.measurableSet).2
        (hbm.add (hgm.norm.const_mul _)))
      ((hsm.continuous_fderiv (by simp)).norm.const_mul ε).aestronglyMeasurable hp1).trans ?_)
    rw [hk ε hε0, eLpNorm_indicator_eq_eLpNorm_restrict isClosed_closedBall.measurableSet]
    gcongr
    refine (eLpNorm_add_le hbm (hgm.norm.const_mul _) hp1).trans ?_
    rw [hk _ (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, add_mul,
      one_mul]
    gcongr
    · exact le_self_add
    · exact le_add_self
  have h2 : X ≤ C * ((1 + 3 * ENNReal.ofReal c) * N) + X / 2 := by
    refine (hC h hsm hcs).trans ((mul_le_mul_right h1 _).trans ?_)
    rw [mul_add, ← mul_assoc (C : ℝ≥0∞) (ENNReal.ofReal ε), ENNReal.div_eq_inv_mul]
    gcongr
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
    refine (ENNReal.ofReal_le_ofReal (?_ : _ ≤ (2 : ℝ)⁻¹)).trans_eq ?_
    · refine (mul_le_mul_of_nonneg_left hε C.coe_nonneg).trans ?_
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    · rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have h3 : X / 2 ≤ C * ((1 + 3 * ENNReal.ofReal c) * N) := by
    refine ENNReal.le_of_add_le_add_right (a := X / 2) (ENNReal.div_ne_top hX two_ne_zero) ?_
    rwa [ENNReal.add_halves]
  have h4 : eLpNorm (fderiv ℝ g) p (volume.restrict (closedBall 0 r)) ≤ X := by
    refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_restrict_le (fderiv ℝ h) p volume _)
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with z hz
    refine Filter.EventuallyEq.fderiv_eq ?_
    have h5 : ball (0 : ℂ) ((r + R) / 2) ∈ 𝓝 z :=
      isOpen_ball.mem_nhds ((mem_closedBall.1 hz).trans_lt (by linarith))
    filter_upwards [h5] with x hx
    rw [hh]
    simp only
    rw [ho x (ball_subset_closedBall hx), one_smul]
  refine h4.trans ?_
  rw [← ENNReal.add_halves X]
  refine (add_le_add h3 h3).trans_eq ?_
  push_cast
  rw [ENNReal.ofReal]
  ring

/-- Functions on a disc are bounded in the middle by their derivatives in `L³`. -/
theorem exists_forall_enorm_le {r : ℝ} (hr : 0 < r) : ∃ C : ℝ≥0, ∀ {g : ℂ → ℂ} {U : Set ℂ},
    IsOpen U → closedBall 0 r ⊆ U → ContDiffOn ℝ ∞ g U →
      ‖g 0‖ₑ ≤ C * (eLpNorm g 3 (volume.restrict (closedBall 0 r)) +
        eLpNorm (fderiv ℝ g) 3 (volume.restrict (closedBall 0 r))) := by
  set D := closedBall (0 : ℂ) r
  have hD0 : volume D ≠ 0 := (measure_closedBall_pos volume _ hr).ne'
  have hDR : ∀ x ∈ D, ∀ y ∈ D, ‖y - x‖ ≤ 2 * r := fun x hx y hy => by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right y x 0, mem_closedBall.1 hx, mem_closedBall.1 hy]
  have hdim : (Module.finrank ℝ ℂ : ℝ) < (3 : ℝ≥0∞).toReal := by
    rw [Complex.finrank_real_complex]
    norm_num
  have hDs : volume D ^ (-(1 / (3 : ℝ≥0∞).toReal)) ≠ ⊤ := by
    rw [ENNReal.rpow_neg]
    exact ENNReal.inv_ne_top.2
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 hD0) measure_closedBall_lt_top.ne).ne'
  set V := volume D ^ (-(1 / (3 : ℝ≥0∞).toReal))
  set M := ENNReal.ofReal (2 * r *
    ((3 : ℝ≥0∞).toReal / ((3 : ℝ≥0∞).toReal - Module.finrank ℝ ℂ)))
  refine ⟨(V * (1 + M)).toNNReal, fun {g U} hU hrU hg => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top hDs (by simp [M]))]
  refine (enorm_le_eLpNorm_morrey (μ := volume) (convex_closedBall 0 r)
    isClosed_closedBall.measurableSet hDR (by norm_num) (by simp) hdim hD0
    (fun x hx => ((hg.contDiffAt (hU.mem_nhds (hrU hx))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt)
    ((hg.fderiv_of_isOpen hU (m := ∞) (by simp)).continuousOn.mono hrU)
    (mem_closedBall_self hr.le)).trans ?_
  refine (mul_le_mul_right ?_ V).trans_eq (mul_assoc V _ _).symm
  rw [add_mul, one_mul]
  exact add_le_add le_self_add (mul_le_mul_right le_add_self M)

/-- The derivative of a jet in a direction is the jet of the derivative. -/
theorem hasFDerivAt_discJet {h : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U)
    {z : ℂ} (hz : z ∈ U) : ∃ L : ℂ →L[ℝ] ℂ × ℂ × ℂ, HasFDerivAt (discJet h) L z ∧
      ∀ d, L d = discJet (fun w => fderiv ℝ h w d) z := by
  have n1 : U ∈ 𝓝 z := hU.mem_nhds hz
  set D := fderiv ℝ (fderiv ℝ h) z
  have k1 : HasFDerivAt (fderiv ℝ h) D z :=
    (((hh.fderiv_of_isOpen hU (m := ∞) (by simp)).contDiffAt n1).differentiableAt
      (by simp)).hasFDerivAt
  have k2 (w : ℂ) : HasFDerivAt (fun z => fderiv ℝ h z w)
      ((ContinuousLinearMap.apply ℝ ℂ w).comp D) z :=
    (ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt.comp z k1
  have k3 (u w : ℂ) : D u w = D w u :=
    (((hh.contDiffAt n1).of_le (WithTop.coe_le_coe.2 le_top :
      ((2 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).isSymmSndFDerivAt (by simp)).eq u w
  refine ⟨_, ((hh.contDiffAt n1).differentiableAt (by simp)).hasFDerivAt.prodMk
    ((k2 1).prodMk (k2 I)), fun d => ?_⟩
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change D d 1 = fderiv ℝ (fun w => fderiv ℝ h w d) z 1
    rw [(k2 d).fderiv, k3]
    rfl
  · change D d I = fderiv ℝ (fun w => fderiv ℝ h w d) z I
    rw [(k2 d).fderiv, k3]
    rfl

/-- The equation of the derivative of a solution in a direction. -/
theorem dbar_fderiv_eq {h G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U)
    (he : ∀ w ∈ U, fderiv ℝ h w 1 + I * fderiv ℝ h w I = G w) {z : ℂ} (hz : z ∈ U)
    {G' : ℂ →L[ℝ] ℂ} (hG : HasFDerivAt G G' z) (d : ℂ) :
    fderiv ℝ (fun w => fderiv ℝ h w d) z 1 + I * fderiv ℝ (fun w => fderiv ℝ h w d) z I = G' d := by
  obtain ⟨L, hL, hLd⟩ := hasFDerivAt_discJet hU hh hz
  have h1 := (hL.snd.fst.add (hL.snd.snd.const_mul I)).unique
    (hG.congr_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hz) he))
  rw [← h1]
  change _ = (L d).2.1 + I * (L d).2.2
  rw [hLd]
  rfl

/-- A linear map with small slope in the last variables. -/
theorem norm_apply_le_add {L : ℂ × ℂ × ℂ × ℂ →L[ℝ] ℂ} {K ε : ℝ} (hK : ‖L‖ ≤ K)
    (hε : ∀ P, ‖L (0, 0, P)‖ ≤ ε * ‖P‖) (d u : ℂ) (P : ℂ × ℂ) :
    ‖L (d, u, P)‖ ≤ K * (‖d‖ + ‖u‖) + ε * ‖P‖ := by
  have h1 : L (d, u, P) = L (d, u, 0) + L (0, 0, P) := by
    rw [← map_add]
    simp
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add ((L.le_of_opNorm_le hK _).trans ?_) (hε P))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
  gcongr
  refine max_le (by simp) (max_le (by simp) (by simp; positivity))

/-- **Solutions of the linearised equation** have bounded derivatives. -/
theorem exists_forall_norm_fderiv_le_of_linearised : ∃ ε > 0, ∀ K r ρ : ℝ, 0 < ρ → ∃ C : ℝ,
    ∀ (F : ℂ × ℂ × ℂ × ℂ → ℂ) (h k : ℂ → ℂ) (a : ℝ),
      ContDiffOn ℝ ∞ F (ball 0 ρ ×ˢ ball 0 r) →
      (∀ x ∈ ball (0 : ℂ) ρ ×ˢ ball (0 : ℂ × ℂ × ℂ) r, ‖fderiv ℝ F x‖ ≤ K ∧
        ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K ∧ ∀ P, ‖fderiv ℝ F x (0, 0, P)‖ ≤ ε * ‖P‖) →
      ContDiffOn ℝ ∞ h (ball 0 ρ) → ContDiffOn ℝ ∞ k (ball 0 ρ) →
      (∀ z ∈ ball (0 : ℂ) ρ, ‖discJet h z‖ < r ∧ ‖k z‖ ≤ a ∧
        fderiv ℝ h z 1 + I * fderiv ℝ h z I = F (z, discJet h z) ∧
        fderiv ℝ k z 1 + I * fderiv ℝ k z I = fderiv ℝ F (z, discJet h z) (0, discJet k z)) →
      ‖fderiv ℝ k 0‖ ≤ C * a := by
  obtain ⟨ε₆, hε₆, h6⟩ := exists_forall_eLpNorm_fderiv_le (p := 6) (by norm_num) (by simp)
  obtain ⟨ε₃, hε₃, h3⟩ := exists_forall_eLpNorm_fderiv_le (p := 3) (by norm_num) (by simp)
  refine ⟨min ε₆ ε₃, lt_min hε₆ hε₃, fun K r ρ hρ => ?_⟩
  obtain ⟨C₆, h6⟩ := h6 (ρ / 2) (3 / 4 * ρ) (by linarith) (by linarith)
  obtain ⟨C₃, h3⟩ := h3 (ρ / 4) (ρ / 2) (by linarith) (by linarith)
  obtain ⟨C₀, h0⟩ := exists_forall_enorm_le (r := ρ / 4) (by linarith)
  set V := volume (closedBall (0 : ℂ) (3 / 4 * ρ)) ^ (6 : ℝ≥0∞).toReal⁻¹
  set W := volume (closedBall (0 : ℂ) (ρ / 2)) ^ (6 : ℝ≥0∞).toReal⁻¹
  have hV : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_closedBall_lt_top.ne
  have hW : W ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_closedBall_lt_top.ne
  set M₁ := ENNReal.ofReal (K + 1) * (W * ENNReal.ofReal (2 + r) +
    C₆ * (2 * V) * ENNReal.ofReal (K * (1 + r) + r))
  set M₂ := W + C₆ * (2 * V) * ENNReal.ofReal (K + 1)
  have hM₁ : M₁ ≠ ⊤ := by finiteness
  have hM₂ : M₂ ≠ ⊤ := by finiteness
  set Q := C₀ * (1 + C₃ * 2) * (M₁ * M₂)
  have hQ : Q ≠ ⊤ := by finiteness
  refine ⟨2 * Q.toReal, fun F h k a hF hFb hh hk he => ?_⟩
  set ε := min ε₆ ε₃
  have hε0 : 0 ≤ ε := (lt_min hε₆ hε₃).le
  have hz0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  have ha : 0 ≤ a := (norm_nonneg _).trans (he 0 hz0).2.1
  have hr : 0 < r := (norm_nonneg _).trans_lt (he 0 hz0).1
  have hx (z : ℂ) (hz : z ∈ ball 0 ρ) :
      (z, discJet h z) ∈ ball (0 : ℂ) ρ ×ˢ ball (0 : ℂ × ℂ × ℂ) r :=
    ⟨hz, mem_ball_zero_iff.2 (he z hz).1⟩
  have hK : 0 ≤ K := (norm_nonneg _).trans (hFb _ (hx 0 hz0)).1
  have key6 {g : ℂ → ℂ} {b : ℝ} (hb : 0 ≤ b) (hg : ContDiffOn ℝ ∞ g (ball 0 ρ))
      (hgb : ∀ z ∈ ball 0 ρ, ‖g z‖ ≤ b ∧
        ‖fderiv ℝ g z 1 + I * fderiv ℝ g z I‖ ≤ b + ε * ‖fderiv ℝ g z‖) :
      eLpNorm (fderiv ℝ g) 6 (volume.restrict (closedBall 0 (ρ / 2))) ≤
        C₆ * (2 * V) * ENNReal.ofReal b := by
    have hS : closedBall (0 : ℂ) (3 / 4 * ρ) ⊆ ball 0 ρ := closedBall_subset_ball (by linarith)
    have k1 {E : Type} [NormedAddCommGroup E] {f : ℂ → E}
        (hf : ∀ z ∈ closedBall (0 : ℂ) (3 / 4 * ρ), ‖f z‖ ≤ b) :
        eLpNorm f 6 (volume.restrict (closedBall (0 : ℂ) (3 / 4 * ρ))) ≤
          V * ENNReal.ofReal b := by
      refine (eLpNorm_le_of_ae_bound (C := b) ?_).trans_eq (by rw [Measure.restrict_apply_univ])
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with z hz
      exact hf z hz
    refine (h6 hε0 (min_le_left _ _) isOpen_ball hS hg (b := fun _ => b) continuousOn_const
      fun z hz => ⟨hb, (hgb z (hS hz)).2⟩).trans ?_
    refine (mul_le_mul_right (add_le_add (k1 fun _ _ => (Real.norm_of_nonneg hb).le)
      (k1 fun z hz => (hgb z (hS hz)).1)) _).trans_eq (by ring)
  have hsm {h : ℂ → ℂ} (hh : ContDiffOn ℝ ∞ h (ball 0 ρ)) (d : ℂ) :
      ContDiffOn ℝ ∞ (fun w => fderiv ℝ h w d) (ball 0 ρ) :=
    (hh.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).clm_apply contDiffOn_const
  have h6k : eLpNorm (fderiv ℝ k) 6 (volume.restrict (closedBall 0 (ρ / 2))) ≤
      C₆ * (2 * V) * ENNReal.ofReal ((K + 1) * a) := by
    refine key6 (by positivity) hk fun z hz => ⟨(he z hz).2.1.trans (by nlinarith), ?_⟩
    rw [(he z hz).2.2.2]
    refine (norm_apply_le_add (hFb _ (hx z hz)).1 (hFb _ (hx z hz)).2.2 0 (k z) _).trans ?_
    have k1 := (he z hz).2.1
    have k2 := norm_discJet_snd_le k z
    have k3 : K * (‖(0 : ℂ)‖ + ‖k z‖) ≤ (K + 1) * a := by
      rw [norm_zero, zero_add]
      nlinarith
    exact add_le_add k3 (mul_le_mul_of_nonneg_left k2 hε0)
  have main (d : ℂ) (hd : d = 1 ∨ d = I) : ‖fderiv ℝ k 0 d‖ ≤ Q.toReal * a := by
    have hS : closedBall (0 : ℂ) (ρ / 2) ⊆ ball 0 ρ := closedBall_subset_ball (by linarith)
    have hd1 : ‖d‖ = 1 := by rcases hd with rfl | rfl <;> simp
    set g := fun w => fderiv ℝ h w d
    set m := fun w => fderiv ℝ k w d
    have hgr (z : ℂ) (hz : z ∈ ball 0 ρ) : ‖g z‖ ≤ r := by
      refine le_trans ?_ (he z hz).1.le
      rcases hd with rfl | rfl
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    have hL (z : ℂ) (hz : z ∈ ball 0 ρ) : ∃ L : ℂ →L[ℝ] ℂ × ℂ × ℂ × ℂ,
        HasFDerivAt (fun w => (w, discJet h w)) L z ∧ L d = (d, discJet g z) := by
      obtain ⟨L, hL, hLd⟩ := hasFDerivAt_discJet isOpen_ball hh hz
      exact ⟨_, (hasFDerivAt_id z).prodMk hL, Prod.ext rfl (hLd d)⟩
    have h6h : eLpNorm (fderiv ℝ g) 6 (volume.restrict (closedBall 0 (ρ / 2))) ≤
        C₆ * (2 * V) * ENNReal.ofReal (K * (1 + r) + r) := by
      refine key6 (by positivity) (hsm hh d) fun z hz => ⟨(hgr z hz).trans
        (le_add_of_nonneg_left (by positivity)), ?_⟩
      obtain ⟨L, hL, hLd⟩ := hL z hz
      have k2 := (((hF.contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds
        (hx z hz))).differentiableAt (by simp)).hasFDerivAt).comp z hL
      rw [dbar_fderiv_eq isOpen_ball hh (fun w hw => (he w hw).2.2.1) hz k2 d]
      rw [ContinuousLinearMap.comp_apply, hLd]
      refine (norm_apply_le_add (hFb _ (hx z hz)).1 (hFb _ (hx z hz)).2.2 d (g z) _).trans ?_
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left (norm_discJet_snd_le g z) hε0)
      rw [hd1]
      exact (mul_le_mul_of_nonneg_left (by linarith [hgr z hz]) hK).trans
        (le_add_of_nonneg_right hr.le)
    set φ : ℂ → ℝ := fun z => (K + 1) * (2 + r + ‖fderiv ℝ g z‖)
    set ψ : ℂ → ℝ := fun z => a + ‖fderiv ℝ k z‖
    have hdc {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f (ball 0 ρ)) :
        ContinuousOn (fderiv ℝ f) (closedBall 0 (ρ / 2)) :=
      (hf.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).continuousOn.mono hS
    have hφc : ContinuousOn φ (closedBall 0 (ρ / 2)) :=
      continuousOn_const.mul (continuousOn_const.add (hdc (hsm hh d)).norm)
    have hψc : ContinuousOn ψ (closedBall 0 (ρ / 2)) := continuousOn_const.add (hdc hk).norm
    have hb (z : ℂ) (hz : z ∈ ball 0 ρ) : 0 ≤ (φ • ψ) z ∧ ‖m z‖ ≤ (φ • ψ) z ∧
        ‖fderiv ℝ m z 1 + I * fderiv ℝ m z I‖ ≤ (φ • ψ) z + ε * ‖fderiv ℝ m z‖ := by
      have k0 : ‖m z‖ ≤ ‖fderiv ℝ k z‖ := by simpa [hd1] using (fderiv ℝ k z).le_opNorm d
      have k1 : (φ • ψ) z = (K + 1) * (2 + r + ‖fderiv ℝ g z‖) * (a + ‖fderiv ℝ k z‖) := rfl
      have k2 : 0 ≤ ‖fderiv ℝ g z‖ := norm_nonneg _
      have k3 : 0 ≤ ‖fderiv ℝ k z‖ := norm_nonneg _
      refine ⟨by rw [k1]; positivity, ?_, ?_⟩
      · rw [k1]
        refine k0.trans ((le_add_of_nonneg_left ha).trans
          (le_mul_of_one_le_left (by positivity) ?_))
        nlinarith
      · obtain ⟨L, hL, hLd⟩ := hL z hz
        obtain ⟨L', hL', hLd'⟩ := hasFDerivAt_discJet isOpen_ball hk hz
        have k4 := (((hF.fderiv_of_isOpen (isOpen_ball.prod isOpen_ball) (m := ∞)
          (by simp)).contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds
            (hx z hz))).differentiableAt (by simp)).hasFDerivAt.comp z hL
        have k5 := k4.clm_apply ((hasFDerivAt_const (0 : ℂ) z).prodMk hL')
        rw [dbar_fderiv_eq isOpen_ball hk (fun w hw => (he w hw).2.2.2) hz k5 d]
        have k6 : (0, L' d) = ((0 : ℂ), discJet m z) := by rw [hLd']
        change ‖fderiv ℝ F (z, discJet h z) (0, L' d) +
          fderiv ℝ (fderiv ℝ F) (z, discJet h z) (L d) (0, discJet k z)‖ ≤ _
        rw [hLd, k6]
        refine (norm_add_le _ _).trans ?_
        have k7 := norm_apply_le_add (hFb _ (hx z hz)).1 (hFb _ (hx z hz)).2.2 0 (m z)
          (discJet m z).2
        have k8 : ‖(d, discJet g z)‖ ≤ 1 + r + ‖fderiv ℝ g z‖ :=
          max_le (hd1.le.trans (by linarith)) (max_le ((hgr z hz).trans (by linarith))
            ((norm_discJet_snd_le g z).trans (by linarith)))
        have k9 : ‖((0 : ℂ), discJet k z)‖ ≤ a + ‖fderiv ℝ k z‖ :=
          max_le (norm_zero.le.trans (by positivity)) (max_le ((he z hz).2.1.trans (by linarith))
            ((norm_discJet_snd_le k z).trans (by linarith)))
        have k10 := (fderiv ℝ (fderiv ℝ F) (z, discJet h z) (d, discJet g z)).le_of_opNorm_le_of_le
          ((fderiv ℝ (fderiv ℝ F) (z, discJet h z)).le_of_opNorm_le_of_le
            (hFb _ (hx z hz)).2.1 k8) k9
        have k11 : K * (‖(0 : ℂ)‖ + ‖m z‖) ≤ K * (a + ‖fderiv ℝ k z‖) := by
          rw [norm_zero, zero_add]
          exact mul_le_mul_of_nonneg_left (by linarith) hK
        have k12 := mul_le_mul_of_nonneg_left (norm_discJet_snd_le m z) hε0
        have k13 : 0 ≤ (2 + r + ‖fderiv ℝ g z‖) * (a + ‖fderiv ℝ k z‖) := by positivity
        refine (add_le_add k7 k10).trans ?_
        rw [k1]
        linarith
    have hconst {c : ℝ} (hc : 0 ≤ c) {f : ℂ → ℂ →L[ℝ] ℂ}
        (hf : ContinuousOn f (closedBall 0 (ρ / 2))) :
        eLpNorm (fun z => c + ‖f z‖) 6 (volume.restrict (closedBall 0 (ρ / 2))) ≤
          W * ENNReal.ofReal c + eLpNorm f 6 (volume.restrict (closedBall 0 (ρ / 2))) := by
      refine (eLpNorm_add_le aestronglyMeasurable_const
        (hf.norm.aestronglyMeasurable isClosed_closedBall.measurableSet) (by norm_num)).trans
          (add_le_add ?_ (eLpNorm_norm f).le)
      refine (eLpNorm_le_of_ae_bound (C := c) (.of_forall fun _ =>
        (Real.norm_of_nonneg hc).le)).trans_eq (by rw [Measure.restrict_apply_univ])
    have hN : eLpNorm (φ • ψ) 3 (volume.restrict (closedBall 0 (ρ / 2))) ≤
        M₁ * M₂ * ENNReal.ofReal a := by
      have : ENNReal.HolderTriple 6 6 3 := ⟨by
        rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
          ENNReal.toReal_add (by simp) (by simp)]
        norm_num⟩
      refine (eLpNorm_smul_le_mul_eLpNorm (p := 6) (q := 6)
        (hψc.aestronglyMeasurable isClosed_closedBall.measurableSet)
        (hφc.aestronglyMeasurable isClosed_closedBall.measurableSet)).trans ?_
      rw [mul_assoc]
      refine mul_le_mul' ?_ ?_
      · refine (eLpNorm_const_smul (K + 1) (fun z => 2 + r + ‖fderiv ℝ g z‖) 6 _).trans_le ?_
        rw [Real.enorm_of_nonneg (by positivity)]
        exact mul_le_mul_right ((hconst (by positivity) (hdc (hsm hh d))).trans
          (add_le_add le_rfl h6h)) _
      · refine (hconst ha (hdc hk)).trans ((add_le_add le_rfl h6k).trans_eq ?_)
        rw [ENNReal.ofReal_mul (by positivity)]
        ring
    have k1 := h0 isOpen_ball (closedBall_subset_ball (by linarith)) (hsm hk d)
    have k2 := h3 hε0 (min_le_right _ _) isOpen_ball hS (hsm hk d) (hφc.smul hψc) fun z hz =>
      ⟨(hb z (hS hz)).1, (hb z (hS hz)).2.2⟩
    have k3 : eLpNorm m 3 (volume.restrict (closedBall 0 (ρ / 2))) ≤
        eLpNorm (φ • ψ) 3 (volume.restrict (closedBall 0 (ρ / 2))) := by
      refine eLpNorm_mono_ae ?_
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with z hz
      exact (hb z (hS hz)).2.1.trans (le_abs_self _)
    have k4 : eLpNorm m 3 (volume.restrict (closedBall 0 (ρ / 4))) ≤
        eLpNorm m 3 (volume.restrict (closedBall 0 (ρ / 2))) :=
      eLpNorm_mono_measure _ (Measure.restrict_mono (closedBall_subset_closedBall
        (by linarith)) le_rfl)
    have k5 : ‖m 0‖ₑ ≤ Q * ENNReal.ofReal a := by
      refine (k1.trans (mul_le_mul_right (add_le_add (k4.trans (k3.trans hN)) (k2.trans
        (mul_le_mul_right (add_le_add hN (k3.trans hN)) _))) _)).trans_eq ?_
      simp only [Q]
      ring
    have k6 := ENNReal.toReal_mono (ENNReal.mul_ne_top hQ ENNReal.ofReal_ne_top) k5
    rwa [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha] at k6
  refine (norm_le_two_mul_of_apply_le (main 1 (.inl rfl)) (main I (.inr rfl))).trans_eq ?_
  ring

end FloerAnalysis
