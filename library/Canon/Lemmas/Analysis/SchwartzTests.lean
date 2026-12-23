/-
Measures against which all Schwartz functions are integrable.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Measures that integrate every test function

A measure on a finite-dimensional space for which every Schwartz function is integrable has
temperate growth: otherwise a series of dilated bump functions is a Schwartz function that is not
integrable.  Consequently an integral against test functions that always converges absolutely is
a tempered distribution.

## Main results

* `MeasureTheory.Measure.hasTemperateGrowth_of_forall_integrable`
* `MeasureTheory.exists_clm_eq_integral_mul_comp`
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped SchwartzMap ENNReal NNReal ContDiff

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth cut-off, one on the unit ball and supported in the ball of radius two. -/
def unitCutoff (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The derivatives of the dilated cut-off are bounded by those of the cut-off and supported in
the ball of twice the radius. -/
theorem exists_bound_unitCutoff_dilation (a m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (y : E),
      ‖y‖ ^ a * ‖iteratedFDeriv ℝ m
        (fun z : E => (((unitCutoff E) (((2 : ℝ) ^ j)⁻¹ • z) : ℝ) : ℂ)) y‖ ≤
        C * (2 ^ j) ^ a := by
  have hs : ContDiff ℝ ∞ (fun z : E => (((unitCutoff E) z : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (unitCutoff E).contDiff
  have hc : HasCompactSupport (fun z : E => (((unitCutoff E) z : ℝ) : ℂ)) :=
    (unitCutoff E).hasCompactSupport.comp_left Complex.ofReal_zero
  obtain ⟨C, hC⟩ := (hc.iteratedFDeriv (𝕜 := ℝ) m).exists_bound_of_continuous
    ((hs.of_le (mod_cast le_top)).continuous_iteratedFDeriv' (m := m))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨2 ^ a * C, by positivity, fun j y => ?_⟩
  set r : ℝ := ((2 : ℝ) ^ j)⁻¹ with hr
  set L : E →L[ℝ] E := r • ContinuousLinearMap.id ℝ E
  set D := iteratedFDeriv ℝ m (fun z : E => (((unitCutoff E) z : ℝ) : ℂ)) (r • y) with hD
  have hL : ‖L‖ ≤ 1 := by
    refine (norm_smul_le r (ContinuousLinearMap.id ℝ E)).trans ?_
    refine mul_le_one₀ ?_ (norm_nonneg _) ContinuousLinearMap.norm_id_le
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have hcomp : iteratedFDeriv ℝ m (fun z : E => (((unitCutoff E) (r • z) : ℝ) : ℂ)) y =
      D.compContinuousLinearMap fun _ => L := by
    have h := L.iteratedFDeriv_comp_right hs y (i := m) (mod_cast le_top)
    simpa [L, hD, Function.comp_def] using h
  rw [hcomp]
  rcases eq_or_ne D 0 with h0 | h0
  · have : D.compContinuousLinearMap (fun _ => L) = 0 := by
      ext v
      simp [h0]
    rw [this, norm_zero, mul_zero]
    positivity
  have hy : r • y ∈ tsupport (fun z : E => (((unitCutoff E) z : ℝ) : ℂ)) :=
    support_iteratedFDeriv_subset m h0
  have hy' : r • y ∈ Metric.closedBall (0 : E) 2 := by
    refine closure_minimal ?_ Metric.isClosed_closedBall hy
    intro z hz
    have hz' : z ∈ Function.support ((unitCutoff E) : E → ℝ) := by simpa using hz
    rw [(unitCutoff E).support_eq] at hz'
    exact Metric.ball_subset_closedBall hz'
  have hyn : ‖y‖ ≤ 2 * 2 ^ j := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      hr, inv_mul_le_iff₀ (by positivity), mul_comm] at hy'
    exact hy'
  calc ‖y‖ ^ a * ‖D.compContinuousLinearMap fun _ => L‖
      ≤ (2 * 2 ^ j) ^ a * (‖D‖ * ∏ _i : Fin m, ‖L‖) := by
        gcongr
        exact D.norm_compContinuousLinearMap_le _
    _ ≤ (2 * 2 ^ j) ^ a * (C * 1) := by
        gcongr
        · exact hC _
        · exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hL
    _ = 2 ^ a * C * (2 ^ j) ^ a := by rw [mul_pow]; ring

variable [MeasurableSpace E] [BorelSpace E]

/-- A measure against which all Schwartz functions are integrable has temperate growth. -/
theorem Measure.hasTemperateGrowth_of_forall_integrable (ν : Measure E)
    (h : ∀ φ : 𝓢(E, ℂ), Integrable φ ν) : ν.HasTemperateGrowth := by
  classical
  set χ : ℕ → E → ℂ := fun j z => (((unitCutoff E) (((2 : ℝ) ^ j)⁻¹ • z) : ℝ) : ℂ) with hχ
  have hχc : ∀ j, HasCompactSupport (χ j) := fun j =>
    ((unitCutoff E).hasCompactSupport.comp_smul (by positivity)).comp_left Complex.ofReal_zero
  have hχs : ∀ j, ContDiff ℝ ∞ (χ j) := fun j =>
    Complex.ofRealCLM.contDiff.comp ((unitCutoff E).contDiff.comp (contDiff_const_smul _))
  have hball : ∀ j : ℕ, ν (Metric.closedBall (0 : E) (2 ^ j)) < ⊤ := fun j => by
    have hi : Integrable (χ j) ν := h ((hχc j).toSchwartzMap (hχs j))
    refine lt_of_le_of_lt ?_ hi.hasFiniteIntegral
    rw [← setLIntegral_one]
    refine (setLIntegral_mono' measurableSet_closedBall fun z hz => ?_).trans
      (setLIntegral_le_lintegral _ _)
    rw [hχ]
    simp only
    rw [(unitCutoff E).one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
      simpa [unitCutoff] using hz)]
    simp
  obtain ⟨k, C, hk⟩ : ∃ k : ℕ, ∃ C : ℝ, ∀ j : ℕ,
      ν.real (Metric.closedBall (0 : E) (2 ^ j)) ≤ C * (2 ^ j) ^ k := by
    by_contra! hcon
    choose j hj using fun k : ℕ => hcon k (4 ^ k)
    set c : ℕ → ℝ := fun k => (2 ^ k * (2 ^ j k) ^ k)⁻¹
    set ψ : ℕ → E → ℂ := fun k z => (c k : ℂ) * χ (j k) z with hψ
    choose B hB0 hB using fun a m => exists_bound_unitCutoff_dilation (E := E) a m
    set v : ℕ → ℕ → ℕ → ℝ := fun a m k => c k * (B a m * (2 ^ j k) ^ a)
    have hv0 : ∀ a m k, 0 ≤ v a m k := fun a m k =>
      mul_nonneg (by positivity) (mul_nonneg (hB0 a m) (by positivity))
    have hv : ∀ a m, Summable (v a m) := fun a m => by
      refine Summable.of_norm_bounded_eventually_nat
        (summable_geometric_two.mul_left (B a m)) ?_
      filter_upwards [eventually_ge_atTop a] with n hn
      rw [Real.norm_of_nonneg (hv0 a m n)]
      calc v a m n ≤ c n * (B a m * (2 ^ j n) ^ n) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (one_le_pow₀ one_le_two) hn) (hB0 a m)) (by positivity)
        _ = B a m * (1 / 2) ^ n := by
            simp only [c, div_pow, one_pow, mul_inv]
            field_simp
    have hψs : ∀ k, ContDiff ℝ ∞ (ψ k) := fun k => (hχs (j k)).const_smul (c k : ℂ)
    have hbd : ∀ a m k (y : E), ‖y‖ ^ a * ‖iteratedFDeriv ℝ m (ψ k) y‖ ≤ v a m k := by
      intro a m k y
      have e : iteratedFDeriv ℝ m (ψ k) y = (c k : ℂ) • iteratedFDeriv ℝ m (χ (j k)) y :=
        iteratedFDeriv_const_smul_apply' (a := (c k : ℂ))
          ((hχs (j k)).of_le (mod_cast le_top)).contDiffAt
      rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hB a m (j k) y) (by positivity)
    have hbd0 : ∀ (m k : ℕ) (y : E), (m : ℕ∞) ≤ ⊤ →
        ‖iteratedFDeriv ℝ m (ψ k) y‖ ≤ v 0 m k := fun m k y _ => by
      simpa using hbd 0 m k y
    set φ : 𝓢(E, ℂ) :=
      { toFun := fun y => ∑' k, ψ k y
        smooth' := contDiff_tsum (N := ⊤) hψs (fun m _ => hv 0 m) hbd0
        decay' := fun a m => ⟨∑' k, v a m k, fun y => by
          rw [iteratedFDeriv_tsum_apply (N := ⊤) hψs (fun m _ => hv 0 m) hbd0 le_top y]
          have hs : Summable fun k => ‖iteratedFDeriv ℝ m (ψ k) y‖ :=
            Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => hbd0 m k y le_top) (hv 0 m)
          refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs) (by positivity)).trans ?_
          rw [← tsum_mul_left]
          exact (hs.mul_left _).tsum_le_tsum (fun k => hbd a m k y) (hv a m)⟩ }
    have key : ∀ k : ℕ, (2 : ℝ) ^ k ≤ ∫ y, ‖φ y‖ ∂ν := fun k => by
      have h1 : c k * ν.real (Metric.closedBall (0 : E) (2 ^ j k)) ≤ ∫ y, ‖φ y‖ ∂ν := by
        rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
        refine (setIntegral_mono_on (integrableOn_const (hs := (hball _).ne))
          (h φ).norm.integrableOn measurableSet_closedBall fun z hz => ?_).trans
          (setIntegral_le_integral (h φ).norm (Eventually.of_forall fun _ => norm_nonneg _))
        have hr : ∀ n, ψ n z = ((c n * (unitCutoff E) (((2 : ℝ) ^ j n)⁻¹ • z) : ℝ) : ℂ) := fun n => by
          simp [hψ, hχ]
        have hsum : Summable fun n => c n * (unitCutoff E) (((2 : ℝ) ^ j n)⁻¹ • z) := by
          refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (unitCutoff E).nonneg)
            (fun n => ?_) (hv 0 0)
          have := hbd 0 0 n z
          rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, hr, Complex.norm_real] at this
          exact (le_abs_self _).trans this
        change c k ≤ ‖∑' n, ψ n z‖
        rw [funext hr, ← Complex.ofReal_tsum, Complex.norm_real,
          Real.norm_of_nonneg (tsum_nonneg fun n => mul_nonneg (by positivity) (unitCutoff E).nonneg)]
        refine le_of_eq_of_le ?_ (hsum.le_tsum k fun n _ =>
          mul_nonneg (by positivity) (unitCutoff E).nonneg)
        rw [(unitCutoff E).one_of_mem_closedBall, mul_one]
        rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
        rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
        simpa [unitCutoff] using hz
      refine le_trans ?_ h1
      simp only [c]
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), ← mul_assoc, ← mul_pow]
      norm_num
      exact (hj k).le
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (∫ y, ‖φ y‖ ∂ν) one_lt_two
    exact (key k).not_gt hk
  have hC : 0 ≤ C := by simpa using measureReal_nonneg.trans (hk 0)
  refine ⟨⟨k + 1, ?_, ?_⟩⟩
  · exact (Continuous.rpow_const (by fun_prop) fun z => Or.inl (by positivity)).aestronglyMeasurable
  set w : ℕ → E → ℝ≥0∞ := fun j =>
    (Metric.closedBall (0 : E) (2 ^ j)).indicator fun _ =>
      ENNReal.ofReal ((2 * ((2 : ℝ) ^ j)⁻¹) ^ (k + 1))
  refine lt_of_le_of_lt (lintegral_mono (g := fun z => ∑' j, w j z) fun z => ?_) ?_
  · have hex : ∃ j : ℕ, ‖z‖ ≤ (2 : ℝ) ^ j :=
      (pow_unbounded_of_one_lt ‖z‖ one_lt_two).imp fun _ => le_of_lt
    refine le_trans ?_ (ENNReal.le_tsum (Nat.find hex))
    simp only [w]
    rw [Set.indicator_of_mem (by simpa using Nat.find_spec hex),
      ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0]
      nlinarith [norm_nonneg z]
    · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      have := not_le.1 (Nat.find_min hex (m := i) (by omega))
      rw [hi, pow_succ]
      nlinarith [norm_nonneg z]
  rw [lintegral_tsum fun j => (measurable_const.indicator measurableSet_closedBall).aemeasurable]
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j => ?_)
    (ENNReal.tsum_coe_ne_top_iff_summable (f := fun j : ℕ =>
      (2 ^ (k + 1) * C * (1 / 2) ^ j).toNNReal) |>.2
        ((summable_geometric_two.mul_left _).toNNReal)).lt_top
  rw [lintegral_indicator_const measurableSet_closedBall, ← ofReal_measureReal (hball j).ne,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (mul_le_mul_of_nonneg_left (hk j) (by positivity)).trans (le_of_eq ?_)
  rw [div_pow, one_pow, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_add, mul_one, pow_add]
  field_simp
  ring

/-- An integral against test functions that always converges absolutely is a tempered
distribution. -/
theorem exists_clm_eq_integral_mul_comp {X : Type*} [MeasurableSpace X] (μ : Measure X) {f : X → ℂ}
    (hf : Measurable f) {p : X → E} (hp : Measurable p)
    (h : ∀ φ : 𝓢(E, ℂ), Integrable (fun x => f x * φ (p x)) μ) :
    ∃ T : 𝓢(E, ℂ) →L[ℂ] ℂ, ∀ φ : 𝓢(E, ℂ), T φ = ∫ x, f x * φ (p x) ∂μ := by
  set μ' := μ.withDensity fun x => (‖f x‖₊ : ℝ≥0∞) with hμ'
  set ν := μ'.map p with hν
  have hφ : ∀ φ : 𝓢(E, ℂ), Integrable φ ν ∧ ∫ y, ‖φ y‖ ∂ν = ∫ x, ‖f x * φ (p x)‖ ∂μ := by
    intro φ
    have hm : AEStronglyMeasurable φ ν := φ.continuous.aestronglyMeasurable
    have hi : Integrable φ ν := by
      rw [hν, integrable_map_measure hm hp.aemeasurable, hμ',
        integrable_withDensity_iff_integrable_coe_smul hf.nnnorm]
      refine Integrable.mono (h φ) ?_ (Eventually.of_forall fun x => ?_)
      · exact (Complex.measurable_ofReal.comp hf.norm).mul
          (φ.continuous.measurable.comp hp) |>.aestronglyMeasurable.congr
          (Eventually.of_forall fun x => by simp [Complex.real_smul])
      · simp
    refine ⟨hi, ?_⟩
    rw [hν, integral_map hp.aemeasurable hm.norm, hμ', integral_withDensity_eq_integral_smul
      hf.nnnorm]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp [NNReal.smul_def])
  have : ν.HasTemperateGrowth :=
    Measure.hasTemperateGrowth_of_forall_integrable ν fun φ => (hφ φ).1
  refine ⟨SchwartzMap.mkCLMtoNormedSpace (fun φ => ∫ x, f x * φ (p x) ∂μ)
    (fun φ ψ => by simp only [add_apply, mul_add]; exact integral_add (h φ) (h ψ))
    (fun a φ => by
      simp only [smul_apply, smul_eq_mul, RingHom.id_apply, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring))
    ?_, fun φ => rfl⟩
  set n := ν.integrablePower
  refine ⟨Finset.Iic (n, 0), 2 ^ n * ∫ y : E, (1 + ‖y‖) ^ (-(n : ℝ)) ∂ν, by positivity,
    fun φ => ?_⟩
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← (hφ φ).2]
  refine (integral_mono (g := fun y => (1 + ‖y‖) ^ (-(n : ℝ)) *
      (2 ^ n * ((Finset.Iic (n, 0)).sup fun m => SchwartzMap.seminorm ℂ m.1 m.2) φ))
    (hφ φ).1.norm (ν.integrable_pow_neg_integrablePower.mul_const _) fun y => ?_).trans
    (le_of_eq ?_)
  · simp only
    rw [Real.rpow_neg (by positivity), ← div_eq_inv_mul, le_div_iff₀' (by positivity),
      Real.rpow_natCast]
    simpa using SchwartzMap.one_add_le_sup_seminorm_apply (m := (n, 0)) (k := n) (n := 0)
      le_rfl le_rfl φ y
  · unfold schwartzSeminormFamily
    rw [integral_mul_const]
    ring

end MeasureTheory

end
