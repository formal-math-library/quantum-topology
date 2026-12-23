/-
Estimates for `∂/∂s + i ∂/∂t` on compactly supported functions of the plane, and regularity of
compactly supported weak solutions.
-/
import Canon.Lemmas.FloerAnalysis.LP.Mollify
import Canon.Lemmas.FloerAnalysis.LP.MorreyLimit
import Canon.Lemmas.FloerAnalysis.LP.PlaneEstimate
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Embeddings for the Cauchy-Riemann operator of the plane

For functions supported in a fixed disc, `∂_s + i ∂_t` in `L²` controls every finite `L^r` norm, and
in `L⁴` the supremum.  So a compactly supported function whose weak `∂_s + i ∂_t` is in `L²` is in
`L⁴`, and it is continuous when that is in `L⁴`.

## Main results

* `FloerAnalysis.exists_eLpNorm_le_dbar_two`, `FloerAnalysis.exists_enorm_le_dbar_four`.
* `FloerAnalysis.exists_eLpNorm_le_of_weak_dbar`, `FloerAnalysis.exists_enorm_le_of_weak_dbar`: the
  same for weak solutions.
-/

open MeasureTheory Set Filter Metric ContinuousLinearMap Module
open scoped ENNReal NNReal Topology Convolution

noncomputable section

namespace FloerAnalysis

/-- Functions supported in a disc: lower exponents are bounded by higher ones. -/
theorem exists_eLpNorm_le_of_support_subset {G : Type*} [NormedAddCommGroup G] (R : ℝ)
    {p q : ℝ≥0∞} (hpq : p ≤ q) :
    ∃ C : ℝ≥0, ∀ f : ℂ → G, AEStronglyMeasurable f volume → f.support ⊆ closedBall 0 R →
      eLpNorm f p volume ≤ C * eLpNorm f q volume := by
  rcases eq_or_ne p 0 with rfl | hp0
  · exact ⟨0, fun f _ _ => by simp⟩
  have hfin : (volume.restrict (closedBall (0 : ℂ) R)) univ ≠ ∞ := by
    rw [Measure.restrict_apply_univ]
    exact measure_closedBall_lt_top.ne
  have hexp : 0 ≤ 1 / p.toReal - 1 / q.toReal := by
    rcases eq_or_ne q ∞ with rfl | hq
    · simp
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (ENNReal.toReal_pos hp0 (ne_top_of_le_ne_top hq hpq))
      ((ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hq hpq) hq).2 hpq)
  refine ⟨(((volume.restrict (closedBall (0 : ℂ) R)) univ) ^
    (1 / p.toReal - 1 / q.toReal)).toNNReal, fun f hf hs => ?_⟩
  rw [← eLpNorm_restrict_eq_of_support_subset hs,
    ← eLpNorm_restrict_eq_of_support_subset (p := q) hs,
    ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg hexp hfin), mul_comm]
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq hf.restrict

/-- For smooth functions supported in a disc, every finite `L^r` norm is bounded by the `L²` norm of
`∂_s + i ∂_t`. -/
theorem exists_eLpNorm_le_dbar_two (R : ℝ) {r : ℝ≥0} (hr : 2 ≤ r) :
    ∃ C : ℝ≥0, ∀ w : ℂ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w → w.support ⊆ closedBall 0 R →
      eLpNorm w r volume ≤
        C * eLpNorm (fun z => fderiv ℝ w z 1 + Complex.I * fderiv ℝ w z Complex.I) 2 volume := by
  obtain ⟨C₁, hC₁⟩ := LP.exists_eLpNorm_fderiv_le (p := 2) le_rfl ENNReal.ofNat_ne_top
  set p : ℝ≥0 := 2 * r / (r + 2) with hp
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hp1 : 1 ≤ p := by
    rw [hp, one_le_div (by positivity)]
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  have hp2 : p < 2 := by
    rw [hp, div_lt_iff₀ (by positivity), ← NNReal.coe_lt_coe]
    push_cast
    linarith
  obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_le_of_support_subset (G := ℂ →L[ℝ] ℂ) R
    (show (p : ℝ≥0∞) ≤ 2 by exact_mod_cast hp2.le)
  refine ⟨eLpNormLESNormFDerivOfLeConst ℂ volume (closedBall (0 : ℂ) R) p r * C₂ * C₁,
    fun w hw hs => ?_⟩
  have hc : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs
  have hsd : (fderiv ℝ w).support ⊆ closedBall 0 R :=
    (support_fderiv_subset ℝ).trans (closure_minimal hs isClosed_closedBall)
  refine (eLpNorm_le_eLpNorm_fderiv_of_le volume (hw.of_le (by exact_mod_cast le_top)) hs hp1
    (q := r) (by simpa [Complex.finrank_real_complex] using hp2) ?_ isBounded_closedBall).trans ?_
  · rw [Complex.finrank_real_complex, hp]
    push_cast
    rw [inv_div]
    field_simp
    linarith
  push_cast
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_right ?_ _
  refine (hC₂ _ (hw.continuous_fderiv (by simp)).aestronglyMeasurable hsd).trans ?_
  exact mul_le_mul_right (hC₁ w hw hc) _

/-- For smooth functions supported in a disc, the supremum is bounded by the `L⁴` norm of
`∂_s + i ∂_t`. -/
theorem exists_enorm_le_dbar_four (R : ℝ) :
    ∃ C : ℝ≥0, ∀ w : ℂ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w → w.support ⊆ closedBall 0 R →
      ∀ z, ‖w z‖ₑ ≤
        C * eLpNorm (fun z => fderiv ℝ w z 1 + Complex.I * fderiv ℝ w z Complex.I) 4 volume := by
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_le_dbar_two R (r := 4) (by norm_num)
  obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_le_of_support_subset (G := ℂ) R
    (show (2 : ℝ≥0∞) ≤ 4 by norm_num)
  obtain ⟨C₃, hC₃⟩ := LP.exists_eLpNorm_fderiv_le (p := 4) (by norm_num) (by simp)
  set D := closedBall (0 : ℂ) (|R| + 1) with hD
  set c : ℝ≥0∞ := volume D ^ (-(1 / (4 : ℝ≥0∞).toReal)) with hc
  set K : ℝ≥0∞ := ENNReal.ofReal ((2 * (|R| + 1)) *
    ((4 : ℝ≥0∞).toReal / ((4 : ℝ≥0∞).toReal - finrank ℝ ℂ))) with hK
  have hD0 : volume D ≠ 0 := (measure_closedBall_pos volume _ (by positivity)).ne'
  have hcfin : c ≠ ∞ := ENNReal.rpow_ne_top_of_ne_zero hD0 measure_closedBall_lt_top.ne
  refine ⟨c.toNNReal * (C₁ * C₂ + K.toNNReal * C₃), fun w hw hs z => ?_⟩
  set g := fun z => fderiv ℝ w z 1 + Complex.I * fderiv ℝ w z Complex.I with hg
  by_cases hz : z ∈ D
  swap
  · have : w z = 0 := by_contra fun h => hz (closedBall_subset_closedBall
      (by linarith [le_abs_self R]) (hs h))
    simp [this]
  have hsup : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs
  have hgs : g.support ⊆ closedBall 0 R := fun x hx => by
    refine closure_minimal hs isClosed_closedBall (by_contra fun h => hx ?_)
    simp [hg, fderiv_of_notMem_tsupport ℝ (f := w) h]
  have hgc : AEStronglyMeasurable g volume := by
    have h := hw.continuous_fderiv (by simp)
    exact ((h.clm_apply continuous_const).add
      (continuous_const.mul (h.clm_apply continuous_const))).aestronglyMeasurable
  refine (enorm_le_eLpNorm_morrey (p := 4) (μ := volume) (convex_closedBall _ _)
      measurableSet_closedBall
    (R := 2 * (|R| + 1)) (fun x hx y hy => ?_) (by norm_num) (by simp)
    (by simp [Complex.finrank_real_complex]; norm_num) hD0
    (fun x _ => ((hw.differentiable (by simp)) x).hasFDerivAt.hasFDerivWithinAt)
    (hw.continuous_fderiv (by simp)).continuousOn hz).trans ?_
  · rw [mem_closedBall, dist_zero_right] at hx hy
    linarith [norm_sub_le y x]
  rw [← hc, ← hK]
  push_cast
  rw [ENNReal.coe_toNNReal hcfin, ENNReal.coe_toNNReal ENNReal.ofReal_ne_top, mul_assoc, add_mul]
  refine mul_le_mul_right (add_le_add ?_ ?_) c
  · refine (eLpNorm_restrict_le _ _ _ _).trans ((hC₁ w hw hs).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_right (hC₂ g hgc hgs) _
  · rw [mul_assoc]
    exact mul_le_mul_right ((eLpNorm_restrict_le _ _ _ _).trans (hC₃ w hw hsup)) _

/-- The mollifications of a function with a weak `∂_s + i ∂_t` have the mollified one as theirs. -/
theorem dbar_convolution_eq_of_weak {v g : ℂ → ℂ} (hv : LocallyIntegrable v)
    (hweak : ∀ φ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      ∫ x, φ x • g x = -∫ x, ((fderiv ℝ φ x 1 : ℂ) + Complex.I * fderiv ℝ φ x Complex.I) * v x)
    {k : ℂ → ℝ} (hk : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) k) (hck : HasCompactSupport k) (x : ℂ) :
    fderiv ℝ (k ⋆[lsmul ℝ ℝ, volume] v) x 1 +
        Complex.I * fderiv ℝ (k ⋆[lsmul ℝ ℝ, volume] v) x Complex.I =
      (k ⋆[lsmul ℝ ℝ, volume] g) x := by
  have hk1 : ContDiff ℝ 1 k := hk.of_le (by exact_mod_cast le_top)
  set L : (ℂ →L[ℝ] ℝ) →L[ℝ] ℂ →L[ℝ] ℂ →L[ℝ] ℂ := (lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).precompL ℂ
    with hL
  have hd : HasFDerivAt (k ⋆[lsmul ℝ ℝ, volume] v) ((fderiv ℝ k ⋆[L, volume] v) x) x :=
    hck.hasFDerivAt_convolution_left (lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ) hk1 hv x
  have hi : Integrable (fun t => L (fderiv ℝ k (x - t)) (v t)) :=
    ((hck.fderiv ℝ).convolutionExists_left L (hk1.continuous_fderiv one_ne_zero) hv
        x).integrable_swap
  have hcs : HasCompactSupport fun y => k (x - y) :=
    hck.comp_homeomorph (Homeomorph.subLeft x)
  rw [hd.fderiv, convolution_eq_swap, convolution_lsmul_swap,
    ContinuousLinearMap.integral_apply hi, ContinuousLinearMap.integral_apply hi,
    hweak (fun y => k (x - y)) (hk.comp (contDiff_const.sub contDiff_id)) hcs,
    ← integral_const_mul, ← integral_neg,
    ← integral_add (hi.apply_continuousLinearMap 1)
      ((hi.apply_continuousLinearMap Complex.I).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h2 : HasFDerivAt (fun y => k (x - y))
      ((fderiv ℝ k (x - y)).comp (-ContinuousLinearMap.id ℝ ℂ)) y :=
    ((hk1.differentiable one_ne_zero) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_sub x)
  simp [h2.fderiv, hL, precompL_apply, Complex.real_smul]
  ring

/-- The bump functions used to mollify. -/
def planeMollifier (n : ℕ) : ContDiffBump (0 : ℂ) :=
  ⟨((n : ℝ) + 2)⁻¹ / 2, ((n : ℝ) + 2)⁻¹, by positivity, half_lt_self (by positivity)⟩

/-- Their radii are at most one and tend to zero. -/
theorem tendsto_planeMollifier_rOut : Tendsto (fun n => (planeMollifier n).rOut) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Mollifications of a function supported in a disc are supported in a larger one. -/
theorem support_planeMollifier_convolution_subset {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G]
    {v : ℂ → G} {R : ℝ} (hs : v.support ⊆ closedBall 0 R) (n : ℕ) :
    ((planeMollifier n).normed volume ⋆[lsmul ℝ ℝ, volume] v).support ⊆ closedBall 0 (R + 1) := by
  refine (support_convolution_subset _).trans ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have h1 := hs hb
  rw [(planeMollifier n).support_normed_eq, mem_ball, dist_zero_right] at ha
  rw [mem_closedBall, dist_zero_right] at h1 ⊢
  have : (planeMollifier n).rOut ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
  exact (norm_add_le _ _).trans (by linarith)

/-- For `L²` functions supported in a disc whose weak `∂_s + i ∂_t` is in `L²`, every finite `L^r`
norm is bounded by its `L²` norm. -/
theorem exists_eLpNorm_le_of_weak_dbar (R : ℝ) {r : ℝ≥0} (hr : 2 ≤ r) :
    ∃ C : ℝ≥0, ∀ {v g : ℂ → ℂ}, MemLp v 2 → MemLp g 2 → v.support ⊆ closedBall 0 R →
      (∀ φ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → ∫ x, φ x • g x =
        -∫ x, ((fderiv ℝ φ x 1 : ℂ) + Complex.I * fderiv ℝ φ x Complex.I) * v x) →
      MemLp v r ∧ eLpNorm v r volume ≤ C * eLpNorm g 2 volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_dbar_two (R + 1) hr
  refine ⟨C, fun {v g} hv hg hs hweak => ?_⟩
  set k := fun n => (planeMollifier n).normed volume with hk
  set vn := fun n => k n ⋆[lsmul ℝ ℝ, volume] v with hvn
  have hsm : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (vn n) := fun n =>
    (planeMollifier n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (planeMollifier n).contDiff_normed (hv.locallyIntegrable one_le_two)
  have hb : ∀ n, eLpNorm (vn n) r volume ≤ C * eLpNorm g 2 volume := fun n => by
    refine (hC (vn n) (hsm n) (support_planeMollifier_convolution_subset hs n)).trans
      (mul_le_mul_right ?_ _)
    rw [show (fun z => fderiv ℝ (vn n) z 1 + Complex.I * fderiv ℝ (vn n) z Complex.I) =
        (k n ⋆[lsmul ℝ ℝ, volume] g) from funext fun z => dbar_convolution_eq_of_weak
        (hv.locallyIntegrable one_le_two) hweak (planeMollifier n).contDiff_normed
        (planeMollifier n).hasCompactSupport_normed z]
    exact LP.eLpNorm_convolution_le_of_integral_eq_one one_le_two ENNReal.ofNat_ne_top hg.1
      (planeMollifier n).continuous_normed (planeMollifier n).hasCompactSupport_normed
      (planeMollifier n).nonneg_normed (planeMollifier n).integral_normed
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    (fun n => (hsm n).continuous.aestronglyMeasurable) hv.1
    (LP.tendsto_eLpNorm_normed_convolution_sub tendsto_planeMollifier_rOut one_le_two
      ENNReal.ofNat_ne_top hv)).exists_seq_tendsto_ae
  have hle : eLpNorm v r volume ≤ C * eLpNorm g 2 volume :=
    (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hsm (ns n)).continuous.aestronglyMeasurable) v
      hae).trans (Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun n => hb (ns n)))
  exact ⟨⟨hv.1, hle.trans_lt (ENNReal.mul_lt_top (ENNReal.coe_lt_top (r := C)) hg.2)⟩, hle⟩

/-- A compactly supported `L²` function whose weak `∂_s + i ∂_t` is in `L²` is in `L⁴`. -/
theorem memLp_four_of_weak_dbar {v g : ℂ → ℂ} {R : ℝ} (hv : MemLp v 2) (hg : MemLp g 2)
    (hs : v.support ⊆ closedBall 0 R)
    (hweak : ∀ φ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      ∫ x, φ x • g x = -∫ x, ((fderiv ℝ φ x 1 : ℂ) + Complex.I * fderiv ℝ φ x Complex.I) * v x) :
    MemLp v 4 := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_of_weak_dbar R (r := 4) (by norm_num)
  exact (hC hv hg hs hweak).1

/-- `L²` functions supported in a disc whose weak `∂_s + i ∂_t` is in `L⁴` are almost everywhere
equal to continuous ones, the uniform limits of their mollifications, and bounded by the `L⁴`
norm. -/
theorem exists_enorm_le_of_weak_dbar (R : ℝ) :
    ∃ C : ℝ≥0, ∀ {v g : ℂ → ℂ}, MemLp v 2 → MemLp g 4 → v.support ⊆ closedBall 0 R →
      (∀ φ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → ∫ x, φ x • g x =
        -∫ x, ((fderiv ℝ φ x 1 : ℂ) + Complex.I * fderiv ℝ φ x Complex.I) * v x) →
      ∃ v' : ℂ → ℂ, Continuous v' ∧ v =ᵐ[volume] v' ∧ ∀ z, ‖v' z‖ₑ ≤ C * eLpNorm g 4 volume := by
  obtain ⟨C, hC⟩ := exists_enorm_le_dbar_four (R + 1)
  refine ⟨C, fun {v g} hv hg hs hweak => ?_⟩
  set k := fun n => (planeMollifier n).normed volume with hk
  set vn := fun n => k n ⋆[lsmul ℝ ℝ, volume] v with hvn
  set gn := fun n => k n ⋆[lsmul ℝ ℝ, volume] g with hgn
  have hvl := hv.locallyIntegrable one_le_two
  have hsm : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (vn n) := fun n =>
    (planeMollifier n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (planeMollifier n).contDiff_normed hvl
  have hgt := LP.tendsto_eLpNorm_normed_convolution_sub tendsto_planeMollifier_rOut
    (show (1 : ℝ≥0∞) ≤ 4 by norm_num) (by simp) hg
  have hgm : ∀ n, AEStronglyMeasurable (gn n) volume := fun n =>
    ((planeMollifier n).hasCompactSupport_normed.continuous_convolution_left (lsmul ℝ ℝ)
      (planeMollifier n).continuous_normed (hg.locallyIntegrable
          (by norm_num))).aestronglyMeasurable
  have hdbar : ∀ n z, fderiv ℝ (vn n) z 1 + Complex.I * fderiv ℝ (vn n) z Complex.I = gn n z :=
    fun n z => dbar_convolution_eq_of_weak hvl hweak (planeMollifier n).contDiff_normed
      (planeMollifier n).hasCompactSupport_normed z
  have hdiff : ∀ m n z, ‖vn m z - vn n z‖ₑ ≤
      C * (eLpNorm (gn m - g) 4 volume + eLpNorm (gn n - g) 4 volume) := fun m n z => by
    refine (hC (vn m - vn n) ((hsm m).sub (hsm n)) ((Function.support_sub _ _).trans
      (union_subset (support_planeMollifier_convolution_subset hs m)
        (support_planeMollifier_convolution_subset hs n))) z).trans (mul_le_mul_right ?_ _)
    have e : (fun z => fderiv ℝ (vn m - vn n) z 1 +
        Complex.I * fderiv ℝ (vn m - vn n) z Complex.I) = gn m - gn n := by
      funext z
      rw [fderiv_sub ((hsm m).differentiable (by simp) z) ((hsm n).differentiable (by simp) z)]
      simp only [sub_apply, Pi.sub_apply, ← hdbar]
      ring
    rw [e, show gn m - gn n = (gn m - g) + (g - gn n) by abel, eLpNorm_sub_comm (gn n) g]
    exact eLpNorm_add_le ((hgm m).sub hg.1) (hg.1.sub (hgm n)) (by norm_num)
  have hU : UniformCauchySeqOn vn atTop univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have h0 : Tendsto (fun n => (C : ℝ≥0∞) * eLpNorm (gn n - g) 4 volume) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hgt (Or.inr ENNReal.coe_ne_top)
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (h0.eventually_lt_const (show (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) by simpa using hε))
    refine ⟨N, fun m hm n hn z _ => ?_⟩
    have h := (hdiff m n z).trans_lt (by
      rw [mul_add]
      exact ENNReal.add_lt_add (hN m hm) (hN n hn))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves, ← ofReal_norm] at h
    rw [dist_eq_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).1 h
  obtain ⟨v', hv'⟩ : ∃ v' : ℂ → ℂ, ∀ z, Tendsto (fun n => vn n z) atTop (𝓝 (v' z)) :=
    ⟨_, fun z => (hU.cauchySeq (mem_univ z)).tendsto_limUnder⟩
  refine ⟨v', ?_, ?_, fun z => ?_⟩
  · exact (tendstoUniformlyOn_univ.1 (hU.tendstoUniformlyOn_of_tendsto fun z _ => hv' z)).continuous
      (Frequently.of_forall fun n => (hsm n).continuous)
  · obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
      (fun n => (hsm n).continuous.aestronglyMeasurable) hv.1
      (LP.tendsto_eLpNorm_normed_convolution_sub tendsto_planeMollifier_rOut one_le_two
        ENNReal.ofNat_ne_top hv)).exists_seq_tendsto_ae
    filter_upwards [hae] with z hz
    exact tendsto_nhds_unique hz ((hv' z).comp hns.tendsto_atTop)
  · refine le_of_tendsto (hv' z).enorm (.of_forall fun n => ?_)
    refine (hC (vn n) (hsm n) (support_planeMollifier_convolution_subset hs n) z).trans
      (mul_le_mul_right ?_ _)
    simp only [hdbar]
    exact LP.eLpNorm_convolution_le_of_integral_eq_one (by norm_num) ENNReal.ofNat_ne_top hg.1
      (planeMollifier n).continuous_normed (planeMollifier n).hasCompactSupport_normed
      (planeMollifier n).nonneg_normed (planeMollifier n).integral_normed

/-- A compactly supported `L²` function whose weak `∂_s + i ∂_t` is in `L⁴` is almost everywhere
equal to a continuous one. -/
theorem exists_continuous_of_weak_dbar {v g : ℂ → ℂ} {R : ℝ} (hv : MemLp v 2) (hg : MemLp g 4)
    (hs : v.support ⊆ closedBall 0 R)
    (hweak : ∀ φ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      ∫ x, φ x • g x = -∫ x, ((fderiv ℝ φ x 1 : ℂ) + Complex.I * fderiv ℝ φ x Complex.I) * v x) :
    ∃ v' : ℂ → ℂ, Continuous v' ∧ v =ᵐ[volume] v' := by
  obtain ⟨C, hC⟩ := exists_enorm_le_of_weak_dbar R
  obtain ⟨v', h1, h2, -⟩ := hC hv hg hs hweak
  exact ⟨v', h1, h2⟩

end FloerAnalysis
