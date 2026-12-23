/-
Weak solutions of the Cauchy-Riemann equation on the plane with values and data in `L^p`.
-/
import Canon.FloerAnalysis.SobolevStrip
import Canon.Lemmas.FloerAnalysis.LP.Mollify
import Canon.Lemmas.FloerAnalysis.LP.PlaneEstimate
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Regularity of weak solutions of the Cauchy-Riemann equation in `L^p`

Suppose that `‖du‖_p ≤ C ‖∂ₛu + i ∂ₜu‖_p` for smooth maps `u` of compact support on the plane.
Then the estimate holds for all smooth maps in `L^p`, and a map `u` in `L^p` whose distributional
`∂ₛu + i ∂ₜu` is in `L^p` has weak partial derivatives in `L^p`, with the same bound.  This is the
interior regularity of order one, and the extension of the estimate to `W^{1,p}`.

## Main results

* `FloerAnalysis.LP.eLpNorm_fderiv_le_of_memLp`
* `FloerAnalysis.LP.exists_hasWeakPartial_of_weak_dbar`
* `FloerAnalysis.LP.eLpNorm_weakPartial_le`
* `FloerAnalysis.LP.exists_weak_dbar_regularity`
* `FloerAnalysis.LP.exists_eLpNorm_weakPartials_le`
-/

open MeasureTheory Filter Set Metric ContinuousLinearMap
open Complex (I)
open scoped Topology ENNReal NNReal ContDiff Convolution

noncomputable section

namespace FloerAnalysis.LP

/-- Lebesgue measure on `ℝ × ℝ` is a Haar measure. -/
private theorem isAddHaarMeasure_volume_plane :
    (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

attribute [local instance] isAddHaarMeasure_volume_plane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Cut-off functions equal to one on growing balls, with gradients tending to zero. -/
theorem exists_cutoff_seq :
    ∃ (K : ℝ) (χ : ℕ → ℝ × ℝ → ℝ), ∀ n, ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧
      (∀ x, χ n x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, ‖x‖ ≤ n + 1 → χ n x = 1) ∧
      ∀ x, ‖fderiv ℝ (χ n) x‖ ≤ K / (n + 1) := by
  let b : ContDiffBump (0 : ℝ × ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb : ContDiff ℝ ∞ (b : ℝ × ℝ → ℝ) := b.contDiff
  obtain ⟨K, hK⟩ : ∃ K, ∀ x, ‖fderiv ℝ (b : ℝ × ℝ → ℝ) x‖ ≤ K :=
    (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
      (hb.continuous_fderiv (by simp))
  refine ⟨K, fun n x => b (((n : ℝ) + 1)⁻¹ • x), fun n => ?_⟩
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨hb.comp (contDiff_const_smul _), ?_, fun x => ⟨b.nonneg, b.le_one⟩, fun x hx => ?_,
    fun x => ?_⟩
  · exact b.hasCompactSupport.comp_smul (inv_ne_zero hn.ne')
  · refine b.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hn.le,
      inv_mul_le_iff₀ hn]
    simpa [b] using hx
  · have hd : HasFDerivAt (fun y => b (((n : ℝ) + 1)⁻¹ • y))
        ((fderiv ℝ (b : ℝ × ℝ → ℝ) (((n : ℝ) + 1)⁻¹ • x)).comp
          (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ))) x :=
      ((hb.differentiable (by simp)) _).hasFDerivAt.comp x
        ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul ((n : ℝ) + 1)⁻¹)
    rw [hd.fderiv, comp_smul, comp_id, norm_smul, norm_inv, Real.norm_of_nonneg hn.le,
      inv_mul_eq_div]
    gcongr
    exact hK _

/-- If the `L^p` estimate for `∂ₛ + i ∂ₜ` holds for smooth maps of compact support, then it holds
for every smooth map in `L^p`. -/
theorem eLpNorm_fderiv_le_of_memLp {p : ℝ≥0∞} (hp : 1 ≤ p) {C : ℝ≥0}
    (hplane : ∀ f : ℝ × ℝ → E, ContDiff ℝ ∞ f → HasCompactSupport f →
      eLpNorm (fderiv ℝ f) p volume ≤
        C * eLpNorm (fun x => fderiv ℝ f x (1, 0) + I • fderiv ℝ f x (0, 1)) p volume)
    {f : ℝ × ℝ → E} (hf : ContDiff ℝ ∞ f) (hfp : MemLp f p volume) :
    eLpNorm (fderiv ℝ f) p volume ≤
      C * eLpNorm (fun x => fderiv ℝ f x (1, 0) + I • fderiv ℝ f x (0, 1)) p volume := by
  obtain ⟨K, χ, hχ⟩ := exists_cutoff_seq
  have hdf : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  set g := fun x => fderiv ℝ f x (1, 0) + I • fderiv ℝ f x (0, 1) with hg
  have hgc : Continuous g :=
    (hdf.clm_apply continuous_const).add ((hdf.clm_apply continuous_const).const_smul I)
  have hfχ : ∀ n, ContDiff ℝ ∞ (fun x => χ n x • f x) := fun n => (hχ n).1.smul hf
  have hd : ∀ n x v, fderiv ℝ (fun y => χ n y • f y) x v =
      χ n x • fderiv ℝ f x v + fderiv ℝ (χ n) x v • f x := fun n x v => by
    rw [fderiv_fun_smul ((hχ n).1.differentiable (by simp) x) (hf.differentiable (by simp) x)]
    rfl
  have bound : ∀ n, eLpNorm (fun x => fderiv ℝ (fun y => χ n y • f y) x (1, 0) +
      I • fderiv ℝ (fun y => χ n y • f y) x (0, 1)) p volume ≤
      eLpNorm g p volume + ENNReal.ofReal (2 * (K / (n + 1))) * eLpNorm f p volume := by
    intro n
    set r := fun x => fderiv ℝ (χ n) x (1, 0) • f x + I • (fderiv ℝ (χ n) x (0, 1) • f x) with hr
    have e : (fun x => fderiv ℝ (fun y => χ n y • f y) x (1, 0) +
        I • fderiv ℝ (fun y => χ n y • f y) x (0, 1)) = (fun x => χ n x • g x) + r := by
      funext x
      simp only [hd, hg, hr, Pi.add_apply, smul_add, smul_comm (χ n x) I]
      abel
    have hdχ : Continuous (fderiv ℝ (χ n)) := (hχ n).1.continuous_fderiv (by simp)
    rw [e]
    refine (eLpNorm_add_le ((hχ n).1.continuous.smul hgc).aestronglyMeasurable
      (((hdχ.clm_apply continuous_const).smul hf.continuous).add
        (((hdχ.clm_apply continuous_const).smul hf.continuous).const_smul I)).aestronglyMeasurable
      hp).trans (add_le_add ?_ ?_)
    · refine eLpNorm_mono fun x => ?_
      show ‖χ n x • g x‖ ≤ ‖g x‖
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.2
        ⟨(neg_nonpos.2 zero_le_one).trans ((hχ n).2.2.1 x).1, ((hχ n).2.2.1 x).2⟩)
    · refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) p
      refine (norm_add_le _ _).trans ?_
      show ‖fderiv ℝ (χ n) x (1, 0) • f x‖ + ‖I • fderiv ℝ (χ n) x (0, 1) • f x‖ ≤
        2 * (K / (n + 1)) * ‖f x‖
      have h := (hχ n).2.2.2.2 x
      have h1 : ‖fderiv ℝ (χ n) x (1, 0)‖ ≤ K / (n + 1) :=
        ((le_opNorm _ _).trans (by simp [Prod.norm_mk])).trans h
      have h2 : ‖fderiv ℝ (χ n) x (0, 1)‖ ≤ K / (n + 1) :=
        ((le_opNorm _ _).trans (by simp [Prod.norm_mk])).trans h
      rw [norm_smul I, Complex.norm_I, one_mul, norm_smul, norm_smul, ← add_mul]
      gcongr
      linarith
  have hlim : Tendsto (fun n : ℕ => (C : ℝ≥0∞) * (eLpNorm g p volume +
      ENNReal.ofReal (2 * (K / (n + 1))) * eLpNorm f p volume)) atTop
      (𝓝 (C * eLpNorm g p volume)) := by
    have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * (K / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal
        (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K).const_mul 2)
      simpa [mul_one_div, div_eq_mul_inv] using this
    have h1 := ENNReal.Tendsto.mul_const h0 (Or.inr hfp.eLpNorm_ne_top)
    rw [zero_mul] at h1
    simpa using ENNReal.Tendsto.const_mul (tendsto_const_nhds.add h1) (Or.inr ENNReal.coe_ne_top)
  refine le_trans ?_ hlim.liminf_eq.le
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n => ((hfχ n).continuous_fderiv (by simp)).aestronglyMeasurable) _
    (.of_forall fun x => ?_)).trans (liminf_le_liminf (.of_forall fun n =>
      (hplane _ (hfχ n) ((hχ n).2.1.smul_right)).trans (mul_le_mul_right (bound n) _)))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with n hn
  refine (Filter.EventuallyEq.fderiv_eq ?_).symm
  have hx : ‖x‖ < n + 1 := ((Nat.le_ceil _).trans (Nat.cast_le.2 hn)).trans_lt (lt_add_one _)
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
  rw [(hχ n).2.2.2.1 y (le_of_lt hy), one_smul]

/-- The derivative along `v` of a convolution with a test function, as an integral against the
derivative of the reflected and translated test function. -/
theorem fderiv_convolution_apply_eq_neg_integral [CompleteSpace E] {f : ℝ × ℝ → E}
    (hf : LocallyIntegrable f volume) {k : ℝ × ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    (hck : HasCompactSupport k) (x v : ℝ × ℝ) :
    fderiv ℝ (k ⋆[lsmul ℝ ℝ, volume] f) x v =
      -∫ y, fderiv ℝ (fun z => k (x - z)) y v • f y := by
  have hk1 : ContDiff ℝ 1 k := hk.of_le (by exact_mod_cast le_top)
  set L : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] (ℝ × ℝ) →L[ℝ] E :=
    (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).precompL (ℝ × ℝ) with hL
  have hd : HasFDerivAt (k ⋆[lsmul ℝ ℝ, volume] f) ((fderiv ℝ k ⋆[L, volume] f) x) x :=
    hck.hasFDerivAt_convolution_left (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E) hk1 hf x
  have hi : Integrable (fun t => L (fderiv ℝ k (x - t)) (f t)) volume :=
    ((hck.fderiv ℝ).convolutionExists_left L (hk1.continuous_fderiv one_ne_zero) hf
      x).integrable_swap
  rw [hd.fderiv, convolution_eq_swap, ContinuousLinearMap.integral_apply hi, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h2 : HasFDerivAt (fun y => k (x - y))
      ((fderiv ℝ k (x - y)).comp (-ContinuousLinearMap.id ℝ (ℝ × ℝ))) y :=
    ((hk1.differentiable one_ne_zero) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_sub x)
  simp [h2.fderiv, hL, precompL_apply]

/-- If `g` is the distributional `∂ₛu + i ∂ₜu` of `u`, then convolution with a test function
commutes with this operator. -/
theorem dbar_convolution_eq [CompleteSpace E] {u g : ℝ × ℝ → E} (hu : LocallyIntegrable u volume)
    (hweak : ∀ w : ℝ × ℝ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w → ∫ x, w x • g x =
      -∫ x, (fderiv ℝ w x (1, 0) • u x + I • (fderiv ℝ w x (0, 1) • u x)))
    {k : ℝ × ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (hck : HasCompactSupport k) (x : ℝ × ℝ) :
    fderiv ℝ (k ⋆[lsmul ℝ ℝ, volume] u) x (1, 0) +
        I • fderiv ℝ (k ⋆[lsmul ℝ ℝ, volume] u) x (0, 1) =
      (k ⋆[lsmul ℝ ℝ, volume] g) x := by
  have hcs : HasCompactSupport fun y => k (x - y) :=
    hck.comp_homeomorph (Homeomorph.subLeft x)
  have hw : ContDiff ℝ ∞ fun y => k (x - y) := hk.comp (contDiff_const.sub contDiff_id)
  have hint : ∀ v, Integrable (fun y => fderiv ℝ (fun z => k (x - z)) y v • u y) volume := fun v =>
    hu.integrable_smul_left_of_hasCompactSupport
      ((hw.continuous_fderiv (by simp)).clm_apply continuous_const) (hcs.fderiv_apply ℝ v)
  rw [fderiv_convolution_apply_eq_neg_integral hu hk hck,
    fderiv_convolution_apply_eq_neg_integral hu hk hck, smul_neg, ← neg_add, ← integral_smul,
    ← integral_add (hint (1, 0)) (g := fun y => I • (fderiv ℝ (fun z => k (x - z)) y (0, 1) • u y))
      ((hint _).smul I), ← hweak _ hw hcs, convolution_lsmul_swap]

/-- `L^p` convergence implies convergence of the integrals against a test function. -/
theorem tendsto_integral_smul_of_tendsto_eLpNorm
    {p : ℝ≥0∞} (hp : 1 ≤ p) {a : ℕ → ℝ × ℝ → E} {b : ℝ × ℝ → E}
    (ha : ∀ n, MemLp (a n) p volume) (hb : MemLp b p volume)
    (h : Tendsto (fun n => eLpNorm (a n - b) p volume) atTop (𝓝 0)) {w : ℝ × ℝ → ℝ}
    (hw : Continuous w) (hwc : HasCompactSupport w) :
    Tendsto (fun n => ∫ x, w x • a n x) atTop (𝓝 (∫ x, w x • b x)) := by
  refine tendsto_integral_of_L1 _
    ((hb.locallyIntegrable hp).integrable_smul_left_of_hasCompactSupport
      hw hwc).aestronglyMeasurable (.of_forall fun n =>
      ((ha n).locallyIntegrable hp).integrable_smul_left_of_hasCompactSupport hw hwc) ?_
  obtain ⟨M, hM⟩ := hwc.exists_bound_of_continuous hw
  set S := tsupport w with hS
  have hSf : volume S ≠ (⊤ : ℝ≥0∞) := hwc.isCompact.measure_lt_top.ne
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n => ENNReal.ofReal M * (eLpNorm (a n - b) p volume *
      volume S ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal))) ?_ (fun _ => zero_le) fun n => ?_
  · have hne : volume S ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) ≠ (⊤ : ℝ≥0∞) := by
      refine ENNReal.rpow_ne_top_of_nonneg ?_ hSf
      rcases eq_or_ne p ⊤ with rfl | hp'
      · simp
      · have : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
        simpa using inv_le_one_of_one_le₀ this
    simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const h (Or.inr hne))
      (Or.inr ENNReal.ofReal_ne_top)
  · have hm : AEStronglyMeasurable (a n - b) (volume.restrict S) := ((ha n).1.sub hb.1).restrict
    calc ∫⁻ x, ‖w x • a n x - w x • b x‖ₑ
        = eLpNorm (fun x => w x • (a n - b) x) 1 volume := by
          simp [eLpNorm_one_eq_lintegral_enorm, smul_sub]
      _ = eLpNorm (fun x => w x • (a n - b) x) 1 (volume.restrict S) := by
          refine (eLpNorm_restrict_eq_of_support_subset fun x hx => ?_).symm
          exact subset_tsupport _ fun h => hx (by simp [h])
      _ ≤ ENNReal.ofReal M * eLpNorm (a n - b) 1 (volume.restrict S) :=
          eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => by
            rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)) 1
      _ ≤ _ := by
          refine mul_le_mul_right ?_ _
          refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hm).trans ?_
          rw [Measure.restrict_apply_univ]
          exact mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _

/-- A map in `L^p` of the plane whose distributional `∂ₛu + i ∂ₜu` lies in `L^p` has weak partial
derivatives in `L^p`, bounded by it. -/
theorem exists_hasWeakPartial_of_weak_dbar [CompleteSpace E] {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    {C : ℝ≥0}
    (hplane : ∀ f : ℝ × ℝ → E, ContDiff ℝ ∞ f → HasCompactSupport f →
      eLpNorm (fderiv ℝ f) p volume ≤
        C * eLpNorm (fun x => fderiv ℝ f x (1, 0) + I • fderiv ℝ f x (0, 1)) p volume)
    {u g : ℝ × ℝ → E} (hu : MemLp u p volume) (hg : MemLp g p volume)
    (hweak : ∀ w : ℝ × ℝ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w → ∫ x, w x • g x =
      -∫ x, (fderiv ℝ w x (1, 0) • u x + I • (fderiv ℝ w x (0, 1) • u x))) :
    ∃ v₁ v₂ : ℝ × ℝ → E, MemLp v₁ p volume ∧ MemLp v₂ p volume ∧
      HasWeakPartial univ (1, 0) u v₁ ∧ HasWeakPartial univ (0, 1) u v₂ ∧
      eLpNorm v₁ p volume ≤ C * eLpNorm g p volume ∧
      eLpNorm v₂ p volume ≤ C * eLpNorm g p volume := by
  let φ : ℕ → ContDiffBump (0 : ℝ × ℝ) := fun n =>
    ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity,
      one_div_lt_one_div_of_lt (by positivity) (lt_mul_of_one_lt_left (by positivity) one_lt_two)⟩
  have hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set k := fun n => (φ n).normed (volume : Measure (ℝ × ℝ)) with hk
  have hkd : ∀ n, ContDiff ℝ ∞ (k n) := fun n => (φ n).contDiff_normed
  have hkc : ∀ n, HasCompactSupport (k n) := fun n => (φ n).hasCompactSupport_normed
  have hul := hu.locallyIntegrable hp
  have hgl := hg.locallyIntegrable hp
  set U := fun n => k n ⋆[lsmul ℝ ℝ, volume] u with hU
  set G := fun n => k n ⋆[lsmul ℝ ℝ, volume] g with hG
  have hUd : ∀ n, ContDiff ℝ ∞ (U n) := fun n =>
    (hkc n).contDiff_convolution_left (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E) (hkd n) hul
  have hGc : ∀ n, Continuous (G n) := fun n =>
    ((hkc n).contDiff_convolution_left (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E) (n := 0)
      ((hkd n).of_le zero_le) hgl).continuous
  have hUL : ∀ n, MemLp (U n) p volume := fun n => ⟨(hUd n).continuous.aestronglyMeasurable,
    (eLpNorm_convolution_le_of_integral_eq_one hp hp' hu.1 (hkd n).continuous (hkc n)
      (φ n).nonneg_normed (φ n).integral_normed).trans_lt hu.eLpNorm_lt_top⟩
  have hGL : ∀ n, eLpNorm (G n) p volume ≤ eLpNorm g p volume := fun n =>
    eLpNorm_convolution_le_of_integral_eq_one hp hp' hg.1 (hkd n).continuous (hkc n)
      (φ n).nonneg_normed (φ n).integral_normed
  have hDU : ∀ n, (fun x => fderiv ℝ (U n) x (1, 0) + I • fderiv ℝ (U n) x (0, 1)) = G n :=
    fun n => funext (dbar_convolution_eq hul hweak (hkd n) (hkc n))
  set a := fun (v : ℝ × ℝ) n x => fderiv ℝ (U n) x v with ha
  have hle : ∀ (v : ℝ × ℝ), ‖v‖ ≤ 1 → ∀ n,
      eLpNorm (a v n) p volume ≤ C * eLpNorm (G n) p volume := fun v hv n =>
    (eLpNorm_mono fun x => (le_opNorm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hv)).trans
      (hDU n ▸ eLpNorm_fderiv_le_of_memLp hp hplane (hUd n) (hUL n))
  have hdiff : ∀ (v : ℝ × ℝ), ‖v‖ ≤ 1 → ∀ m n, eLpNorm (a v m - a v n) p volume ≤
      C * eLpNorm (G m - G n) p volume := by
    intro v hv m n
    have hd : ∀ x, fderiv ℝ (U m - U n) x = fderiv ℝ (U m) x - fderiv ℝ (U n) x := fun x =>
      fderiv_sub ((hUd m).differentiable (by simp) x) ((hUd n).differentiable (by simp) x)
    refine (eLpNorm_mono fun x => ?_).trans ((eLpNorm_fderiv_le_of_memLp hp hplane
      ((hUd m).sub (hUd n)) ((hUL m).sub (hUL n))).trans (le_of_eq ?_))
    · show ‖fderiv ℝ (U m) x v - fderiv ℝ (U n) x v‖ ≤ ‖fderiv ℝ (U m - U n) x‖
      rw [hd, ← sub_apply]
      exact (le_opNorm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
    · congr 2
      funext x
      rw [Pi.sub_apply, ← hDU m, ← hDU n]
      show fderiv ℝ (U m - U n) x (1, 0) + I • fderiv ℝ (U m - U n) x (0, 1) = _
      rw [hd]
      simp only [sub_apply, smul_sub]
      abel
  have hlimit : ∀ (v : ℝ × ℝ), ‖v‖ ≤ 1 → ∃ b, MemLp b p volume ∧
      eLpNorm b p volume ≤ C * eLpNorm g p volume ∧ HasWeakPartial univ v u b := by
    intro v hv
    have hm : ∀ n, MemLp (a v n) p volume := fun n =>
      ⟨(((hUd n).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable,
        ((hle v hv n).trans (mul_le_mul_right (hGL n) _)).trans_lt
          (ENNReal.mul_lt_top ENNReal.coe_lt_top hg.eLpNorm_lt_top)⟩
    have : Fact (1 ≤ p) := ⟨hp⟩
    have hcg : CauchySeq fun n => (hm n).toLp (a v n) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / ((C : ℝ) + 1)) / 2 :=
        ENNReal.half_pos (ENNReal.ofReal_pos.2 (by positivity)).ne'
      obtain ⟨N, hN⟩ := eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.1
        (tendsto_eLpNorm_normed_convolution_sub hφ hp hp' hg)) _ hpos)
      refine ⟨N, fun m hm' n hn => ?_⟩
      have h1 : eLpNorm (G m - G n) p volume ≤ ENNReal.ofReal (ε / ((C : ℝ) + 1)) := by
        rw [← ENNReal.add_halves (ENNReal.ofReal _),
          show G m - G n = (G m - g) + (g - G n) by abel]
        refine (eLpNorm_add_le ((hGc m).aestronglyMeasurable.sub hg.1)
          (hg.1.sub (hGc n).aestronglyMeasurable) hp).trans (add_le_add (hN m hm') ?_)
        rw [eLpNorm_sub_comm]
        exact hN n hn
      have h2 := (hdiff v hv m n).trans (mul_le_mul_right h1 _)
      have h3 : edist ((hm m).toLp (a v m)) ((hm n).toLp (a v n)) ≤
          ENNReal.ofReal ((C : ℝ) * (ε / ((C : ℝ) + 1))) := by
        rw [Lp.edist_toLp_toLp, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        exact h2
      rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
      refine h3.trans_lt ?_
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [C.coe_nonneg]
    obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hcg
    have hbt : Tendsto (fun n => eLpNorm (a v n - (b : ℝ × ℝ → E)) p volume) atTop (𝓝 0) := by
      have := tendsto_iff_edist_tendsto_0.1 hb
      simp only [Lp.edist_def] at this
      refine this.congr fun n => eLpNorm_congr_ae ?_
      filter_upwards [(hm n).coeFn_toLp] with x hx
      simp [hx]
    refine ⟨b, Lp.memLp b, ?_, ?_⟩
    · have h := (continuous_enorm.tendsto b).comp hb
      rw [← Lp.enorm_def]
      refine le_of_tendsto h (.of_forall fun n => ?_)
      simp only [Function.comp, Lp.enorm_def, eLpNorm_congr_ae (hm n).coeFn_toLp]
      exact (hle v hv n).trans (mul_le_mul_right (hGL n) _)
    · intro w hw hwc _
      rw [integrableOn_univ, integrableOn_univ]
      simp only [Measure.restrict_univ]
      have hwd : Continuous fun x => fderiv ℝ w x v :=
        (hw.continuous_fderiv (by simp)).clm_apply continuous_const
      refine ⟨((Lp.memLp b).locallyIntegrable hp).integrable_smul_left_of_hasCompactSupport
        hw.continuous hwc, hul.integrable_smul_left_of_hasCompactSupport hwd
          (hwc.fderiv_apply ℝ v), ?_⟩
      have t1 := tendsto_integral_smul_of_tendsto_eLpNorm hp hm (Lp.memLp b) hbt hw.continuous hwc
      have t2 := tendsto_integral_smul_of_tendsto_eLpNorm hp hUL hu
        (tendsto_eLpNorm_normed_convolution_sub hφ hp hp' hu) hwd (hwc.fderiv_apply ℝ v)
      refine tendsto_nhds_unique t1 (t2.neg.congr fun n => ?_)
      have hUc := (hUd n).continuous
      have hac : Continuous (a v n) :=
        ((hUd n).continuous_fderiv (by simp)).clm_apply continuous_const
      exact (integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (𝕜 := ℝ)
        ((hwd.smul hUc).integrable_of_hasCompactSupport (hwc.fderiv_apply ℝ v).smul_right)
        ((hw.continuous.smul hac).integrable_of_hasCompactSupport hwc.smul_right)
        ((hw.continuous.smul hUc).integrable_of_hasCompactSupport hwc.smul_right)
        (fun x _ => hw.differentiable (by simp) x)
        fun x _ => (hUd n).differentiable (by simp) x).symm
  obtain ⟨v₁, h1, h1', h1''⟩ := hlimit (1, 0) (by simp [Prod.norm_mk])
  obtain ⟨v₂, h2, h2', h2''⟩ := hlimit (0, 1) (by simp [Prod.norm_mk])
  exact ⟨v₁, v₂, h1, h2, h1'', h2'', h1', h2'⟩

/-- Two weak derivatives of the same map along the same vector agree almost everywhere on the
plane. -/
theorem hasWeakPartial_univ_unique [CompleteSpace E] [FiniteDimensional ℝ E] {v : ℝ × ℝ}
    {u a b : ℝ × ℝ → E} (ha : LocallyIntegrable a volume) (hb : LocallyIntegrable b volume)
    (h : HasWeakPartial univ v u a) (h' : HasWeakPartial univ v u b) : a =ᵐ[volume] b := by
  refine ae_eq_of_integral_contDiff_smul_eq ha hb fun w hw hwc => ?_
  have h1 := (h w hw hwc (by simp)).2.2
  have h2 := (h' w hw hwc (by simp)).2.2
  rw [setIntegral_univ] at h1 h2
  rw [h1, h2]

/-- The `L^p` estimate for every map of class `W^{1,p}` on the plane: weak partial derivatives
`a`, `b` are bounded by `a + i b`. -/
theorem eLpNorm_weakPartial_le [CompleteSpace E] [FiniteDimensional ℝ E] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ⊤) {C : ℝ≥0}
    (hplane : ∀ f : ℝ × ℝ → E, ContDiff ℝ ∞ f → HasCompactSupport f →
      eLpNorm (fderiv ℝ f) p volume ≤
        C * eLpNorm (fun x => fderiv ℝ f x (1, 0) + I • fderiv ℝ f x (0, 1)) p volume)
    {u a b : ℝ × ℝ → E} (hu : MemLp u p volume) (ha : MemLp a p volume) (hb : MemLp b p volume)
    (hwa : HasWeakPartial univ (1, 0) u a) (hwb : HasWeakPartial univ (0, 1) u b) :
    eLpNorm a p volume ≤ C * eLpNorm (fun x => a x + I • b x) p volume ∧
      eLpNorm b p volume ≤ C * eLpNorm (fun x => a x + I • b x) p volume := by
  obtain ⟨v₁, v₂, h₁, h₂, e₁, e₂, l₁, l₂⟩ :=
    exists_hasWeakPartial_of_weak_dbar hp hp' hplane hu (ha.add (hb.const_smul I))
      (fun w hw hwc => by
        obtain ⟨ia, ja, ea⟩ := hwa w hw hwc (by simp)
        obtain ⟨ib, jb, eb⟩ := hwb w hw hwc (by simp)
        rw [integrableOn_univ] at ia ja ib jb
        rw [setIntegral_univ, setIntegral_univ] at ea eb
        simp only [Pi.add_apply, Pi.smul_apply, smul_add, smul_comm (w _) I]
        rw [integral_add ia (g := fun x => I • (w x • b x)) (ib.smul I),
          integral_add ja (g := fun x => I • (fderiv ℝ w x (0, 1) • u x)) (jb.smul I),
          integral_smul, integral_smul, ea, eb, smul_neg, neg_add])
  exact ⟨(eLpNorm_congr_ae (hasWeakPartial_univ_unique (ha.locallyIntegrable hp)
    (h₁.locallyIntegrable hp) hwa e₁)).le.trans l₁,
    (eLpNorm_congr_ae (hasWeakPartial_univ_unique (hb.locallyIntegrable hp)
      (h₂.locallyIntegrable hp) hwb e₂)).le.trans l₂⟩

/-- For `2 ≤ p < ∞`, with one constant: a map into `ℂ^d` in `L^p` of the plane with distributional
`∂ₛu + i ∂ₜu` in `L^p` has weak partial derivatives in `L^p` bounded by it, and those of a map of
class `W^{1,p}` are bounded by `∂ₛu + i ∂ₜu`. -/
theorem exists_weak_dbar_regularity {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ⊤) (d : ℕ) :
    ∃ C : ℝ≥0, (∀ u g : ℝ × ℝ → Fin d → ℂ, MemLp u p volume → MemLp g p volume →
      (∀ w : ℝ × ℝ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w → ∫ x, w x • g x =
        -∫ x, (fderiv ℝ w x (1, 0) • u x + I • (fderiv ℝ w x (0, 1) • u x))) →
      ∃ v₁ v₂ : ℝ × ℝ → Fin d → ℂ, MemLp v₁ p volume ∧ MemLp v₂ p volume ∧
        HasWeakPartial univ (1, 0) u v₁ ∧ HasWeakPartial univ (0, 1) u v₂ ∧
        eLpNorm v₁ p volume ≤ C * eLpNorm g p volume ∧
        eLpNorm v₂ p volume ≤ C * eLpNorm g p volume) ∧
    ∀ u a b : ℝ × ℝ → Fin d → ℂ, MemLp u p volume → MemLp a p volume → MemLp b p volume →
      HasWeakPartial univ (1, 0) u a → HasWeakPartial univ (0, 1) u b →
      eLpNorm a p volume ≤ C * eLpNorm (fun x => a x + I • b x) p volume ∧
        eLpNorm b p volume ≤ C * eLpNorm (fun x => a x + I • b x) p volume := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_fderiv_le_prod hp hp' d
  exact ⟨C, fun u g hu hg hw =>
      exists_hasWeakPartial_of_weak_dbar (one_le_two.trans hp) hp' hC hu hg hw,
    fun u a b hu ha hb h₁ h₂ => eLpNorm_weakPartial_le (one_le_two.trans hp) hp' hC hu ha hb h₁ h₂⟩

/-- The plane estimate for the pair of weak partial derivatives of a map of class `W^{1,p}` into
`ℂ^d`, `2 ≤ p < ∞`. -/
theorem exists_eLpNorm_weakPartials_le {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ⊤) (d : ℕ) :
    ∃ C : ℝ≥0, ∀ u a b : ℝ × ℝ → Fin d → ℂ, MemLp u p volume → MemLp a p volume →
      MemLp b p volume → HasWeakPartial univ (1, 0) u a → HasWeakPartial univ (0, 1) u b →
      eLpNorm (fun x => (a x, b x)) p volume ≤ C * eLpNorm (fun x => a x + I • b x) p volume := by
  obtain ⟨C, -, hC⟩ := exists_weak_dbar_regularity hp hp' d
  refine ⟨C + C, fun u a b hu ha hb h₁ h₂ => ?_⟩
  obtain ⟨la, lb⟩ := hC u a b hu ha hb h₁ h₂
  refine (eLpNorm_mono_real (g := fun x => ‖a x‖ + ‖b x‖) fun x => ?_).trans ?_
  · exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  refine (eLpNorm_add_le ha.1.norm hb.1.norm (one_le_two.trans hp)).trans ?_
  rw [eLpNorm_norm, eLpNorm_norm, ENNReal.coe_add, add_mul]
  exact add_le_add la lb

end FloerAnalysis.LP
