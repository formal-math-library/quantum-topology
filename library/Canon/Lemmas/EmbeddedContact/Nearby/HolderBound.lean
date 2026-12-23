/-
Bounds of solutions of equations in the plane that are nearly holomorphic.
-/
import Canon.Lemmas.FloerAnalysis.LP.MorreyLimit
import Canon.Lemmas.FloerAnalysis.TR.DbarEstimates

/-!
# Solutions of nearly holomorphic equations are bounded and Hölder continuous

Let `g` be a smooth function on a disc for which `|∂g / ∂s + i ∂g / ∂t|` is at most
`b + m |g| + ε |dg|`, where `ε` is small.  The estimates of the operator `∂ / ∂s + i ∂ / ∂t` in `L²`
and in `L³`, and the inequality of Morrey, bound `g` on the disc of half the radius by `b` and by
the norm of `g` in `L²`.

## Main results

* `FloerAnalysis.exists_forall_norm_sub_le_rpow`: the bounds of `g` and of its differences.
-/

open Complex MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal

namespace FloerAnalysis

/-- Smooth cut-offs of discs. -/
theorem exists_forall_cutoff_disc {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ (χ : ℂ → ℝ) (c : ℝ), 0 ≤ c ∧ ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ closedBall 0 R ∧
      (∀ z ∈ closedBall (0 : ℂ) r, χ z = 1) ∧
      ∀ z, 0 ≤ χ z ∧ χ z ≤ 1 ∧ ‖fderiv ℝ χ z‖ ≤ c := by
  let f : ContDiffBump (0 : ℂ) := ⟨r, R, hr, hrR⟩
  have hc : HasCompactSupport (fderiv ℝ f) := f.hasCompactSupport.fderiv ℝ
  obtain ⟨c, hc⟩ := hc.exists_bound_of_continuous
    ((f.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  exact ⟨f, c, (norm_nonneg _).trans (hc 0), f.contDiff, f.tsupport_eq.subset,
    fun z hz => f.one_of_mem_closedBall hz, fun z => ⟨f.nonneg, f.le_one, hc z⟩⟩

/-- The inequality at a point behind the estimate of a function that is cut off. -/
theorem norm_dbar_smul_le {g : ℂ → ℂ} {χ : ℂ → ℝ} {z w : ℂ} (hg : DifferentiableAt ℝ g z)
    (hχ : DifferentiableAt ℝ χ z) {b m c ε : ℝ} (hb : 0 ≤ b) (hm : 0 ≤ m) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hgb : ‖fderiv ℝ g z 1 + I * fderiv ℝ g z I + w‖ ≤ b + m * ‖g z‖ + ε * ‖fderiv ℝ g z‖)
    (hχ0 : 0 ≤ χ z) (hχ1 : χ z ≤ 1) (hc : ‖fderiv ℝ χ z‖ ≤ c) :
    ‖fderiv ℝ (fun z => χ z • g z) z 1 + I * fderiv ℝ (fun z => χ z • g z) z I + χ z • w‖ ≤
      b + (m + 3 * c) * ‖g z‖ + ε * ‖fderiv ℝ (fun z => χ z • g z) z‖ := by
  have hd := fderiv_fun_smul hχ hg
  have h1 : χ z * ‖fderiv ℝ g z‖ ≤ ‖fderiv ℝ (fun z => χ z • g z) z‖ + c * ‖g z‖ := by
    have h2 : χ z • fderiv ℝ g z = fderiv ℝ (fun z => χ z • g z) z -
        (fderiv ℝ χ z).smulRight (g z) := by rw [hd, add_sub_cancel_right]
    calc χ z * ‖fderiv ℝ g z‖ = ‖χ z • fderiv ℝ g z‖ := by
          rw [norm_smul, Real.norm_of_nonneg hχ0]
      _ ≤ _ := by
        rw [h2]
        refine (norm_sub_le _ _).trans ?_
        gcongr
        rw [ContinuousLinearMap.norm_smulRight_apply]
        gcongr
  have h2 : fderiv ℝ (fun z => χ z • g z) z 1 + I * fderiv ℝ (fun z => χ z • g z) z I + χ z • w =
      χ z • (fderiv ℝ g z 1 + I * fderiv ℝ g z I + w) +
        (fderiv ℝ χ z 1 • g z + I * (fderiv ℝ χ z I • g z)) := by
    rw [hd]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_add, mul_add,
      mul_smul_comm]
    abel
  have h3 : ‖fderiv ℝ χ z 1 • g z + I * (fderiv ℝ χ z I • g z)‖ ≤ 2 * c * ‖g z‖ := by
    have h4 {v : ℂ} (hv : ‖v‖ = 1) : ‖fderiv ℝ χ z v • g z‖ ≤ c * ‖g z‖ := by
      rw [norm_smul]
      gcongr
      simpa [hv] using (fderiv ℝ χ z).le_of_opNorm_le hc v
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, one_mul]
    linarith [h4 (v := 1) (by simp), h4 (v := I) (by simp)]
  rw [h2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hχ0]
  have h4 := mul_le_mul_of_nonneg_left hgb hχ0
  have h5 := mul_le_mul_of_nonneg_left h1 hε
  have h6 : χ z * b ≤ b := mul_le_of_le_one_left hb hχ1
  have h7 : χ z * (m * ‖g z‖) ≤ m * ‖g z‖ := mul_le_of_le_one_left (by positivity) hχ1
  have h8 : ε * (c * ‖g z‖) ≤ c * ‖g z‖ :=
    mul_le_of_le_one_left (mul_nonneg ((norm_nonneg _).trans hc) (norm_nonneg _)) hε1
  linarith

/-- A smooth function on an open set that is cut off is smooth. -/
theorem contDiff_smul_of_tsupport_subset {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχU : tsupport χ ⊆ U) :
    ContDiff ℝ ∞ fun z => χ z • g z := contDiff_iff_contDiffAt.2 fun z => by
  by_cases hz : z ∈ tsupport χ
  · exact hχ.contDiffAt.smul (hg.contDiffAt (hU.mem_nhds (hχU hz)))
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with x hx
    simp [hx]

/-- **The estimate of a function that is cut off.** -/
theorem eLpNorm_fderiv_smul_le {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) {C : ℝ≥0}
    (hC : ∀ f : ℂ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → eLpNorm (fderiv ℝ f) p volume ≤
      C * eLpNorm (fun z => fderiv ℝ f z 1 + I * fderiv ℝ f z I) p volume)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε : C * ε ≤ 1 / 2) {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) {b m c R : ℝ} (hb : 0 ≤ b) (hm : 0 ≤ m)
    (hgb : ∀ z ∈ U, ‖fderiv ℝ g z 1 + I * fderiv ℝ g z I‖ ≤
      b + m * ‖g z‖ + ε * ‖fderiv ℝ g z‖)
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχR : tsupport χ ⊆ closedBall 0 R) (hRU : closedBall 0 R ⊆ U)
    (hχ1 : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1 ∧ ‖fderiv ℝ χ z‖ ≤ c) {G : ℂ → ℂ}
    (hGm : AEStronglyMeasurable G (volume.restrict (closedBall 0 R)))
    (hG : ∀ z ∈ closedBall (0 : ℂ) R, ‖g z‖ ≤ ‖G z‖) :
    eLpNorm (fderiv ℝ fun z => χ z • g z) p volume ≤ 2 * (C *
      (ENNReal.ofReal b * volume (closedBall (0 : ℂ) R) ^ (1 / p.toReal) +
        ENNReal.ofReal (m + 3 * c) * eLpNorm G p (volume.restrict (closedBall 0 R)))) := by
  set h := fun z => χ z • g z with hh
  set S := closedBall (0 : ℂ) R
  have hc : 0 ≤ c := (norm_nonneg _).trans (hχ1 0).2.2
  have hzero {z : ℂ} (hz : z ∉ S) : h =ᶠ[nhds z] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hχR h)] with x hx
    simp [hh, hx]
  have hsm : ContDiff ℝ ∞ h := contDiff_smul_of_tsupport_subset hU hg hχ (hχR.trans hRU)
  have hcχ : HasCompactSupport χ :=
    (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_tsupport χ) hχR
  have hcs : HasCompactSupport h := hcχ.smul_right
  have hpt (z : ℂ) : ‖fderiv ℝ h z 1 + I * fderiv ℝ h z I‖ ≤
      ‖S.indicator (fun z => b + (m + 3 * c) * ‖G z‖) z + ε * ‖fderiv ℝ h z‖‖ := by
    by_cases hz : z ∈ S
    · have h1 := norm_dbar_smul_le
        ((hg.contDiffAt (hU.mem_nhds (hRU hz))).differentiableAt (by simp))
        (hχ.differentiable (by simp) z) hb hm hε0 hε1 (w := 0) (by simpa using hgb z (hRU hz))
        (hχ1 z).1 (hχ1 z).2.1 (hχ1 z).2.2
      rw [smul_zero, add_zero] at h1
      rw [indicator_of_mem hz]
      refine (h1.trans ?_).trans (le_abs_self _)
      gcongr
      exact hG z hz
    · rw [(hzero hz).fderiv_eq]
      simp
  have hX : eLpNorm (fderiv ℝ h) p volume ≠ ⊤ :=
    ((hsm.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hcs.fderiv ℝ)).eLpNorm_ne_top
  have h1 : eLpNorm (fun z => fderiv ℝ h z 1 + I * fderiv ℝ h z I) p volume ≤
      (ENNReal.ofReal b * volume S ^ (1 / p.toReal) +
        ENNReal.ofReal (m + 3 * c) * eLpNorm G p (volume.restrict S)) +
        ENNReal.ofReal ε * eLpNorm (fderiv ℝ h) p volume := by
    have hk (k : ℝ) (hk : 0 ≤ k) {V : Type} [NormedAddCommGroup V] (f : ℂ → V) (μ : Measure ℂ) :
        eLpNorm (fun z => k * ‖f z‖) p μ = ENNReal.ofReal k * eLpNorm f p μ := by
      have h2 := eLpNorm_const_smul k (fun z => ‖f z‖) p μ
      rw [eLpNorm_norm, Real.enorm_of_nonneg hk] at h2
      exact h2
    have m1 : AEStronglyMeasurable (fun z => b + (m + 3 * c) * ‖G z‖) (volume.restrict S) :=
      aestronglyMeasurable_const.add (hGm.norm.const_mul _)
    have m2 : AEStronglyMeasurable (fun z => ε * ‖fderiv ℝ h z‖) volume :=
      ((hsm.continuous_fderiv (by simp)).norm.const_mul ε).aestronglyMeasurable
    refine (eLpNorm_mono hpt).trans ((eLpNorm_add_le
      ((aestronglyMeasurable_indicator_iff isClosed_closedBall.measurableSet).2 m1) m2 hp).trans ?_)
    rw [hk ε hε0, eLpNorm_indicator_eq_eLpNorm_restrict isClosed_closedBall.measurableSet]
    gcongr
    refine (eLpNorm_add_le aestronglyMeasurable_const (hGm.norm.const_mul _) hp).trans_eq ?_
    rw [hk _ (by positivity), eLpNorm_const' _ (one_pos.trans_le hp).ne' hp',
      Measure.restrict_apply_univ, Real.enorm_of_nonneg hb]
  set A := ENNReal.ofReal b * volume S ^ (1 / p.toReal) +
    ENNReal.ofReal (m + 3 * c) * eLpNorm G p (volume.restrict S)
  set X := eLpNorm (fderiv ℝ h) p volume
  have h2 : X ≤ C * A + X / 2 := by
    refine (hC h hsm hcs).trans ((mul_le_mul_right h1 _).trans ?_)
    rw [mul_add, ← mul_assoc]
    gcongr
    rw [ENNReal.div_eq_inv_mul]
    gcongr
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
    refine (ENNReal.ofReal_le_ofReal hε).trans_eq ?_
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have h3 : X / 2 ≤ C * A := by
    refine ENNReal.le_of_add_le_add_right (a := X / 2) (ENNReal.div_ne_top hX two_ne_zero) ?_
    rwa [ENNReal.add_halves]
  rw [← ENNReal.add_halves X, two_mul]
  exact add_le_add h3 h3

/-- Solutions on a disc about the origin of equations that are nearly holomorphic. -/
theorem exists_forall_ball_norm_sub_le_rpow : ∃ ε > 0, ∀ m ρ : ℝ, 0 ≤ m → 0 < ρ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (g : ℂ → ℂ) (b N : ℝ), 0 ≤ b → 0 ≤ N → ContDiffOn ℝ ∞ g (ball 0 ρ) →
      eLpNorm g 2 (volume.restrict (ball 0 ρ)) ≤ ENNReal.ofReal N →
      (∀ z ∈ ball 0 ρ, ‖fderiv ℝ g z 1 + I * fderiv ℝ g z I‖ ≤
        b + m * ‖g z‖ + ε * ‖fderiv ℝ g z‖) →
      ∀ z ∈ ball (0 : ℂ) (ρ / 2), ‖g z‖ ≤ C * (b + N) ∧ ∀ w ∈ ball (0 : ℂ) (ρ / 2),
        ‖g z - g w‖ ≤ C * (b + N) * ‖z - w‖ ^ (1 / 3 : ℝ) := by
  obtain ⟨C₂, hC₂⟩ := LP.exists_eLpNorm_fderiv_le (p := 2) le_rfl (by simp)
  obtain ⟨C₃, hC₃⟩ := LP.exists_eLpNorm_fderiv_le (p := 3) (by norm_num) (by simp)
  refine ⟨(2 * (C₂ + C₃ + 1))⁻¹, by positivity, fun m ρ hm hρ => ?_⟩
  set ε : ℝ := (2 * (C₂ + C₃ + 1))⁻¹
  obtain ⟨χ₁, c₁, hc₁, hχ₁, hs₁, ho₁, hb₁⟩ :=
    exists_forall_cutoff_disc (by linarith : 0 < 3 / 4 * ρ) (by linarith : 3 / 4 * ρ < 7 / 8 * ρ)
  obtain ⟨χ₂, c₂, hc₂, hχ₂, hs₂, ho₂, hb₂⟩ :=
    exists_forall_cutoff_disc (by linarith : 0 < ρ / 2) (by linarith : ρ / 2 < 3 / 4 * ρ)
  obtain ⟨C', hC'⟩ := exists_eLpNorm_le_dbar_two (7 / 8 * ρ) (r := 3) (by norm_num)
  set K₁ : ℝ≥0∞ := 2 * (C₂ * (volume (closedBall (0 : ℂ) (7 / 8 * ρ)) ^ (1 / (2 : ℝ≥0∞).toReal) +
    ENNReal.ofReal (m + 3 * c₁)))
  set K₂ : ℝ≥0∞ := C' * (2 * K₁)
  set K₃ : ℝ≥0∞ := 2 * (C₃ * (volume (closedBall (0 : ℂ) (3 / 4 * ρ)) ^ (1 / (3 : ℝ≥0∞).toReal) +
    ENNReal.ofReal (m + 3 * c₂) * K₂))
  have hV (r : ℝ) {s : ℝ} (hs : 0 ≤ s) : volume (closedBall (0 : ℂ) r) ^ s ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hs measure_closedBall_lt_top.ne
  have hK₁ : K₁ ≠ ⊤ := ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp)
    (ENNReal.add_ne_top.2 ⟨hV _ (by positivity), ENNReal.ofReal_ne_top⟩))
  have hK₂ : K₂ ≠ ⊤ := ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp) hK₁)
  have hK₃ : K₃ ≠ ⊤ := ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp)
    (ENNReal.add_ne_top.2 ⟨hV _ (by positivity), ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK₂⟩))
  have key (g : ℂ → ℂ) (b N : ℝ) (hb : 0 ≤ b) (hN : 0 ≤ N) (hg : ContDiffOn ℝ ∞ g (ball 0 ρ))
      (hgN : eLpNorm g 2 (volume.restrict (ball 0 ρ)) ≤ ENNReal.ofReal N)
      (hgb : ∀ z ∈ ball 0 ρ, ‖fderiv ℝ g z 1 + I * fderiv ℝ g z I‖ ≤
        b + m * ‖g z‖ + ε * ‖fderiv ℝ g z‖) :
      eLpNorm (fun z => χ₂ z • g z) 3 volume ≤ K₂ * ENNReal.ofReal (b + N) ∧
        eLpNorm (fderiv ℝ fun z => χ₂ z • g z) 3 volume ≤ K₃ * ENNReal.ofReal (b + N) := by
    have hbN : ENNReal.ofReal b ≤ ENNReal.ofReal (b + N) := ENNReal.ofReal_le_ofReal (by linarith)
    have hNb : ENNReal.ofReal N ≤ ENNReal.ofReal (b + N) := ENNReal.ofReal_le_ofReal (by linarith)
    have hS₁ : closedBall (0 : ℂ) (7 / 8 * ρ) ⊆ ball 0 ρ := closedBall_subset_ball (by linarith)
    have hS₂ : closedBall (0 : ℂ) (3 / 4 * ρ) ⊆ ball 0 ρ := closedBall_subset_ball (by linarith)
    have hsm := contDiff_smul_of_tsupport_subset isOpen_ball hg hχ₁ (hs₁.trans hS₁)
    have hε0 : 0 ≤ ε := by positivity
    have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith [C₂.coe_nonneg, C₃.coe_nonneg])
    have hεC {C : ℝ≥0} (hC : C ≤ C₂ + C₃) : C * ε ≤ 1 / 2 := by
      have : (C : ℝ) ≤ C₂ + C₃ := by exact_mod_cast hC
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) two_pos]
      linarith
    have h1 : eLpNorm (fderiv ℝ fun z => χ₁ z • g z) 2 volume ≤ K₁ * ENNReal.ofReal (b + N) := by
      refine (eLpNorm_fderiv_smul_le (by norm_num) (by simp) hC₂ hε0 hε1 (hεC le_self_add)
        isOpen_ball hg hb hm hgb hχ₁ hs₁ hS₁ hb₁ (G := g)
        ((hg.continuousOn.mono hS₁).aestronglyMeasurable isClosed_closedBall.measurableSet)
        fun _ _ => le_rfl).trans ?_
      rw [mul_assoc, mul_assoc, add_mul, mul_comm (ENNReal.ofReal b)]
      gcongr
      exact (eLpNorm_mono_measure _ (Measure.restrict_mono hS₁ le_rfl)).trans (hgN.trans hNb)
    have h2 : eLpNorm (fun z => χ₁ z • g z) 3 volume ≤ K₂ * ENNReal.ofReal (b + N) := by
      refine (hC' _ hsm ((Function.support_smul_subset_left _ _).trans
        ((subset_tsupport _).trans hs₁))).trans ?_
      rw [mul_assoc, mul_assoc]
      gcongr
      refine le_trans ?_ (mul_le_mul_right h1 2)
      rw [← ENNReal.ofReal_ofNat 2]
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun z => ?_) _
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, one_mul, two_mul]
      exact add_le_add (by simpa using (fderiv ℝ (fun z => χ₁ z • g z) z).le_opNorm 1)
        (by simpa using (fderiv ℝ (fun z => χ₁ z • g z) z).le_opNorm I)
    refine ⟨(eLpNorm_mono fun z => ?_).trans h2, ?_⟩
    · by_cases hz : z ∈ closedBall (0 : ℂ) (3 / 4 * ρ)
      · rw [ho₁ z hz, one_smul, norm_smul, Real.norm_of_nonneg (hb₂ z).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hb₂ z).2.1
      · rw [image_eq_zero_of_notMem_tsupport fun h => hz (hs₂ h), zero_smul, norm_zero]
        exact norm_nonneg _
    · refine (eLpNorm_fderiv_smul_le (by norm_num) (by simp) hC₃ hε0 hε1 (hεC le_add_self)
        isOpen_ball hg hb hm hgb hχ₂ hs₂ hS₂ hb₂ (G := fun z => χ₁ z • g z)
        hsm.continuous.aestronglyMeasurable fun z hz => ?_).trans ?_
      · rw [ho₁ z hz, one_smul]
      · rw [mul_assoc, mul_assoc, add_mul, mul_comm (ENNReal.ofReal b), mul_assoc]
        gcongr
        exact (eLpNorm_restrict_le _ _ _ _).trans h2
  set D := closedBall (0 : ℂ) ρ
  have hD0 : volume D ≠ 0 := (measure_closedBall_pos volume _ hρ).ne'
  have hDR : ∀ x ∈ D, ∀ y ∈ D, ‖y - x‖ ≤ 2 * ρ := fun x hx y hy => by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right y x 0, mem_closedBall.1 hx, mem_closedBall.1 hy]
  have hdim : (Module.finrank ℝ ℂ : ℝ) < (3 : ℝ≥0∞).toReal := by
    rw [Complex.finrank_real_complex]
    norm_num
  set K₄ : ℝ≥0∞ := volume D ^ (-(1 / (3 : ℝ≥0∞).toReal)) * (K₂ + ENNReal.ofReal (2 * ρ *
    ((3 : ℝ≥0∞).toReal / ((3 : ℝ≥0∞).toReal - Module.finrank ℝ ℂ))) * K₃)
  set K₅ : ℝ≥0∞ := ENNReal.ofReal (4 * ((3 : ℝ≥0∞).toReal / ((3 : ℝ≥0∞).toReal -
    Module.finrank ℝ ℂ)) * (2 * ρ) ^ ((Module.finrank ℝ ℂ : ℝ) / (3 : ℝ≥0∞).toReal)) *
      volume D ^ (-(1 / (3 : ℝ≥0∞).toReal)) * K₃
  have hDs : volume D ^ (-(1 / (3 : ℝ≥0∞).toReal)) ≠ ⊤ := by
    rw [ENNReal.rpow_neg]
    exact ENNReal.inv_ne_top.2
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 hD0) measure_closedBall_lt_top.ne).ne'
  have hK₄ : K₄ ≠ ⊤ := ENNReal.mul_ne_top hDs
    (ENNReal.add_ne_top.2 ⟨hK₂, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK₃⟩)
  have hK₅ : K₅ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDs) hK₃
  have hreal {x : ℂ} {K : ℝ≥0∞} (hK : K ≠ ⊤) {t : ℝ} (ht : 0 ≤ t)
      (h : ‖x‖ₑ ≤ K * ENNReal.ofReal t) : ‖x‖ ≤ K.toReal * t := by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top) h
    rwa [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht] at h1
  refine ⟨K₄.toReal + K₅.toReal, by positivity, fun g b N hb hN hg hgN hgb z hz => ?_⟩
  obtain ⟨h1, h2⟩ := key g b N hb hN hg hgN hgb
  have hsm := contDiff_smul_of_tsupport_subset isOpen_ball hg hχ₂
    (hs₂.trans (closedBall_subset_ball (by linarith)))
  have hd (x : ℂ) (_ : x ∈ D) :=
    (hsm.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt (s := D)
  have hd' : ContinuousOn (fderiv ℝ fun z => χ₂ z • g z) D :=
    (hsm.continuous_fderiv (by simp)).continuousOn
  have ho {z : ℂ} (hz : z ∈ ball (0 : ℂ) (ρ / 2)) : χ₂ z • g z = g z := by
    rw [ho₂ z (ball_subset_closedBall hz), one_smul]
  have hzD {z : ℂ} (hz : z ∈ ball (0 : ℂ) (ρ / 2)) : z ∈ D :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) hz
  constructor
  · have h3 := enorm_le_eLpNorm_morrey (μ := volume) (convex_closedBall 0 ρ)
      isClosed_closedBall.measurableSet hDR (by norm_num) (by simp) hdim hD0 hd hd' (hzD hz)
    rw [ho hz] at h3
    refine (hreal hK₄ (add_nonneg hb hN) (h3.trans ?_)).trans ?_
    · refine (mul_le_mul_right (add_le_add ((eLpNorm_restrict_le _ _ _ _).trans h1)
        (mul_le_mul_right ((eLpNorm_restrict_le _ _ _ _).trans h2) _)) _).trans_eq ?_
      simp only [K₄, D]
      ring
    · gcongr
      exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  · intro w hw
    have h3 := enorm_sub_le_eLpNorm_morrey (μ := volume) (convex_closedBall 0 ρ)
      isClosed_closedBall.measurableSet hDR (by norm_num) (by simp) hdim hD0 hd hd' (hzD hw)
      (hzD hz)
    rw [ho hz, ho hw] at h3
    refine (hreal hK₅ (by positivity) (t := (b + N) * ‖z - w‖ ^ (1 / 3 : ℝ)) (h3.trans ?_)).trans ?_
    · refine (mul_le_mul_right ((eLpNorm_restrict_le _ _ _ _).trans h2) _).trans_eq ?_
      have h4 : (1 : ℝ) - (Module.finrank ℝ ℂ : ℝ) / (3 : ℝ≥0∞).toReal = 1 / 3 := by
        rw [Complex.finrank_real_complex]
        norm_num
      rw [h4, ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num)
        (div_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 hdim.le))) (by positivity)),
        ENNReal.ofReal_mul (add_nonneg hb hN)]
      simp only [K₅, D]
      ring
    · rw [mul_assoc]
      gcongr
      exact le_add_of_nonneg_left ENNReal.toReal_nonneg

/-- **Solutions of nearly holomorphic equations are bounded and Hölder continuous.** -/
theorem exists_forall_norm_sub_le_rpow : ∃ ε > 0, ∀ m ρ : ℝ, 0 < ρ → ∃ C : ℝ,
    ∀ (g : ℂ → ℂ) (z₀ : ℂ) (b N : ℝ), 0 ≤ b → 0 ≤ N → ContDiffOn ℝ ∞ g (ball z₀ ρ) →
      IntegrableOn (fun z => ‖g z‖ ^ 2) (ball z₀ ρ) → ∫ z in ball z₀ ρ, ‖g z‖ ^ 2 ≤ N ^ 2 →
      (∀ z ∈ ball z₀ ρ, ‖fderiv ℝ g z 1 + I * fderiv ℝ g z I‖ ≤
        b + m * ‖g z‖ + ε * ‖fderiv ℝ g z‖) →
      ∀ z ∈ ball z₀ (ρ / 2), ‖g z‖ ≤ C * (b + N) ∧ ∀ w ∈ ball z₀ (ρ / 2),
        ‖g z - g w‖ ≤ C * (b + N) * ‖z - w‖ ^ (1 / 3 : ℝ) := by
  obtain ⟨ε, hε, h⟩ := exists_forall_ball_norm_sub_le_rpow
  refine ⟨ε, hε, fun m ρ hρ => ?_⟩
  obtain ⟨C, -, h⟩ := h |m| ρ (abs_nonneg m) hρ
  refine ⟨C, fun g z₀ b N hb hN hg hi hgN hgb => ?_⟩
  have hpre (r : ℝ) : (z₀ + ·) ⁻¹' ball z₀ r = ball 0 r := by
    ext z
    simp
  have hmem {r : ℝ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) : z₀ + z ∈ ball z₀ r := by
    rwa [← hpre r] at hz
  have hm : AEStronglyMeasurable g (volume.restrict (ball z₀ ρ)) :=
    hg.continuousOn.aestronglyMeasurable measurableSet_ball
  have h2 : eLpNorm (fun z => g (z₀ + z)) 2 (volume.restrict (ball 0 ρ)) ≤ ENNReal.ofReal N := by
    have h3 := eLpNorm_comp_measurePreserving (p := 2) hm
      ((measurePreserving_add_left volume z₀).restrict_preimage measurableSet_ball)
    rw [hpre] at h3
    refine h3.trans_le ?_
    rw [((memLp_two_iff_integrable_sq_norm hm).2 hi).eLpNorm_eq_integral_rpow_norm two_ne_zero
      (by simp)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
    rw [Real.rpow_inv_le_iff_of_pos (by positivity) hN two_pos]
    exact_mod_cast hgN
  have h3 := h (fun z => g (z₀ + z)) b N hb hN
    (hg.comp (contDiff_const.add contDiff_id).contDiffOn fun z hz => hmem hz) h2 fun z hz => by
      rw [fderiv_comp_add_left]
      exact (hgb _ (hmem hz)).trans (by gcongr; exact le_abs_self m)
  have h4 {z : ℂ} (hz : z ∈ ball z₀ (ρ / 2)) : z - z₀ ∈ ball (0 : ℂ) (ρ / 2) := by
    rwa [mem_ball_zero_iff, ← dist_eq_norm]
  intro z hz
  obtain ⟨h5, h6⟩ := h3 _ (h4 hz)
  refine ⟨by simpa using h5, fun w hw => ?_⟩
  simpa using h6 _ (h4 hw)

end FloerAnalysis
