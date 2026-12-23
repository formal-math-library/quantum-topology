/-
Smooth cut-off functions of the plane at finitely many points.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Points have capacity zero in the plane

Finitely many points of the plane have smooth cut-off functions that are small in mean square, with
their derivatives.

## Main result

* `FloerAnalysis.GenericCurves.exists_contDiff_eLpNorm_le`
-/

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.GenericCurves

/-- The integral of the square of a function is the square of its norm. -/
theorem integral_norm_sq_eq {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {f : α → F} (hf : MemLp f 2 μ) :
    ∫ x, ‖f x‖ ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by simp) (by simp), ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  simp

/-- The norm of a sum. -/
private theorem eLpNorm_le_add {F : Type*} [NormedAddCommGroup F] {f g h : ℝ × ℝ → F}
    (hf : Continuous f) (hg : Continuous g) (hh : ∀ q, ‖h q‖ ≤ ‖f q‖ + ‖g q‖) {a : ℝ}
    (ha : 0 < a) (hfa : eLpNorm f 2 volume ≤ ENNReal.ofReal (a / 2))
    (hga : eLpNorm g 2 volume ≤ ENNReal.ofReal (a / 2)) :
    eLpNorm h 2 volume ≤ ENNReal.ofReal a := by
  have h1 : eLpNorm h 2 volume ≤ eLpNorm ((fun q => ‖f q‖) + fun q => ‖g q‖) 2 volume :=
    eLpNorm_mono_real hh
  refine h1.trans ((eLpNorm_add_le hf.norm.aestronglyMeasurable hg.norm.aestronglyMeasurable
    one_le_two).trans ?_)
  rw [eLpNorm_norm, eLpNorm_norm, ← add_halves a,
    ENNReal.ofReal_add (half_pos ha).le (half_pos ha).le]
  exact add_le_add hfa hga

/-- A bump function of the plane. -/
private def planeBump : ContDiffBump (0 : ℝ × ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

private theorem fderiv_planeBump {x : ℝ × ℝ} (hx : fderiv ℝ planeBump x ≠ 0) :
    1 / 2 < ‖x‖ ∧ ‖x‖ < 1 := by
  constructor
  · by_contra h
    refine hx (IsLocalMax.fderiv_eq_zero (.of_forall fun y => ?_))
    rw [planeBump.one_of_mem_closedBall (x := x) (by simpa [planeBump] using h)]
    exact planeBump.le_one
  · by_contra h
    refine hx (IsLocalMin.fderiv_eq_zero (.of_forall fun y => ?_))
    rw [planeBump.zero_of_le_dist (x := x) (by simpa [planeBump] using h)]
    exact planeBump.nonneg

private theorem hasFDerivAt_scale {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (z : ℝ × ℝ) (c : ℝ)
    (q : ℝ × ℝ) : HasFDerivAt (fun q => f (c • (q - z))) (c • fderiv ℝ f (c • (q - z))) q := by
  have h1 := (hf (c • (q - z))).hasFDerivAt.comp q
    (((hasFDerivAt_id q).sub_const z).const_smul c)
  rwa [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id] at h1

/-- In the plane the integral of the square of the derivative does not depend on the scale. -/
private theorem integral_scale {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (z : ℝ × ℝ) {c : ℝ}
    (hc : c ≠ 0) : ∫ q, f (c • (q - z)) ^ 2 = (c ^ 2)⁻¹ * ∫ q, f q ^ 2 ∧
      ∫ q, ‖fderiv ℝ (fun q => f (c • (q - z))) q‖ ^ 2 = ∫ q, ‖fderiv ℝ f q‖ ^ 2 := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have h1 (g : ℝ × ℝ → ℝ) : ∫ q, g (c • (q - z)) = (c ^ 2)⁻¹ * ∫ q, g q := by
    rw [integral_sub_right_eq_self (fun q => g (c • q)) z, Measure.integral_comp_smul,
      Module.finrank_prod, Module.finrank_self, abs_of_nonneg (inv_nonneg.2 (sq_nonneg c)),
      smul_eq_mul]
  refine ⟨h1 fun q => f q ^ 2, ?_⟩
  simp_rw [(hasFDerivAt_scale hf z c _).fderiv, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [integral_const_mul, h1 fun q => ‖fderiv ℝ f q‖ ^ 2, mul_inv_cancel_left₀ (pow_ne_zero 2 hc)]

private theorem integrable_norm_fderiv_sq {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : Integrable fun x => ‖fderiv ℝ f x‖ ^ 2 := by
  have h1 : HasCompactSupport fun x => ‖fderiv ℝ f x‖ := (hc.fderiv ℝ).norm
  have h2 : HasCompactSupport fun x => ‖fderiv ℝ f x‖ ^ 2 :=
    h1.comp_left (g := fun l : ℝ => l ^ 2) (by simp)
  exact ((hf.continuous_fderiv (by simp)).norm.pow 2).integrable_of_hasCompactSupport h2

/-- The square of a sum with at most one term other than zero. -/
private theorem norm_sum_sq_le {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι) (f : ι → E)
    (h : ∀ i j, f i ≠ 0 → f j ≠ 0 → i = j) : ‖∑ i ∈ s, f i‖ ^ 2 ≤ ∑ i ∈ s, ‖f i‖ ^ 2 := by
  by_cases h4 : ∃ j ∈ s, f j ≠ 0
  · obtain ⟨j, hj, h4⟩ := h4
    rw [Finset.sum_eq_single_of_mem j hj fun i _ hi => by_contra fun h5 => hi (h i j h5 h4)]
    exact Finset.single_le_sum (f := fun j => ‖f j‖ ^ 2) (fun i _ => sq_nonneg _) hj
  · push Not at h4
    rw [Finset.sum_eq_zero h4, norm_zero, zero_pow two_ne_zero]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _

/-- Means of functions whose derivatives have disjoint supports. -/
private theorem exists_integral_fderiv_le {b : ℕ → ℝ × ℝ → ℝ} (hb : ∀ j, ContDiff ℝ ∞ (b j))
    (hb1 : ∀ j x, b j x ∈ Icc 0 1) (hb2 : ∀ j, ∀ᶠ x in 𝓝 0, b j x = 1)
    (hb0 : ∀ j, ∀ x ∉ closedBall (0 : ℝ × ℝ) 1, b j x = 0)
    (hbd : ∀ x i j, fderiv ℝ (b i) x ≠ 0 → fderiv ℝ (b j) x ≠ 0 → i = j) {E : ℝ}
    (hE : ∀ j, ∫ x, ‖fderiv ℝ (b j) x‖ ^ 2 = E) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∀ x, f x ∈ Icc 0 1) ∧
      (∀ᶠ x in 𝓝 0, f x = 1) ∧ ∫ x, ‖fderiv ℝ f x‖ ^ 2 ≤ ε := by
  obtain ⟨N, hN, hN0⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (E / ε)).and
    (eventually_gt_atTop 0)).exists
  have hN0' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  refine ⟨fun x => (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, b j x,
    contDiff_const.mul (.sum fun j _ => hb j), .intro (isCompact_closedBall 0 1) fun x hx => by
      simp [hb0 _ x hx], fun x => ?_, ?_, ?_⟩
  · refine ⟨mul_nonneg (inv_nonneg.2 hN0'.le) (Finset.sum_nonneg fun j _ => (hb1 j x).1), ?_⟩
    rw [inv_mul_le_iff₀ hN0', mul_one]
    simpa using Finset.sum_le_card_nsmul (Finset.range N) (b · x) 1 fun j _ => (hb1 j x).2
  · filter_upwards [(Finset.range N).eventually_all.2 fun j _ => hb2 j] with x hx
    simp [Finset.sum_congr rfl hx, hN0'.ne']
  have h1 (j) := integrable_norm_fderiv_sq (hb j) (.intro (isCompact_closedBall 0 1) (hb0 j))
  have h2 (x) : ‖fderiv ℝ (fun x => (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, b j x) x‖ ^ 2 ≤
      ((N : ℝ) ^ 2)⁻¹ * ∑ j ∈ Finset.range N, ‖fderiv ℝ (b j) x‖ ^ 2 := by
    rw [fderiv_const_mul (.fun_sum fun j _ => (hb j).differentiable (by simp) x),
      fderiv_fun_sum fun j _ => (hb j).differentiable (by simp) x, norm_smul, norm_inv,
      Real.norm_natCast, mul_pow, inv_pow]
    exact mul_le_mul_of_nonneg_left (norm_sum_sq_le _ _ (hbd x)) (by positivity)
  refine (integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _)
    ((integrable_finsetSum _ fun j _ => h1 j).const_mul _) (.of_forall h2)).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun j _ => h1 j,
    Finset.sum_congr rfl fun j _ => hE j, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    inv_mul_le_iff₀ (by positivity), sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hε).1 hN) hN0'.le

/-- One point. -/
private theorem exists_one (z : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ℝ × ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ q, β q ∈ Icc 0 1) ∧ (∀ᶠ q in 𝓝 z, β q = 1) ∧
      eLpNorm β 2 volume ≤ ENNReal.ofReal ε ∧
        eLpNorm (fderiv ℝ β) 2 volume ≤ ENNReal.ofReal ε := by
  have hb : Differentiable ℝ planeBump := (planeBump.contDiff (n := 1)).differentiable one_ne_zero
  have hb0 (j : ℕ) (x : ℝ × ℝ) (hx : fderiv ℝ (fun x => planeBump ((2 : ℝ) ^ j • (x - 0))) x ≠ 0) :
      1 / 2 < 2 ^ j * ‖x‖ ∧ 2 ^ j * ‖x‖ < 1 := by
    rw [(hasFDerivAt_scale hb 0 (2 ^ j) x).fderiv] at hx
    simpa [norm_smul] using fderiv_planeBump (right_ne_zero_of_smul hx)
  have hb1 (i j : ℕ) (x : ℝ × ℝ) (hij : i < j) (h : 1 / 2 < 2 ^ i * ‖x‖) : 1 < 2 ^ j * ‖x‖ := by
    have h1 : (2 : ℝ) ^ (i + 1) * ‖x‖ ≤ 2 ^ j * ‖x‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hij) (norm_nonneg x)
    rw [pow_succ] at h1
    linarith
  obtain ⟨f, hf, hfc, hf1, hf2, hf3⟩ := exists_integral_fderiv_le
    (b := fun j x => planeBump ((2 : ℝ) ^ j • (x - 0)))
    (fun j => planeBump.contDiff.comp (by fun_prop))
    (fun j x => ⟨planeBump.nonneg, planeBump.le_one⟩)
    (fun j => ((by fun_prop : Continuous fun x : ℝ × ℝ => (2 : ℝ) ^ j • (x - 0)).tendsto' 0 0
      (by simp)).eventually planeBump.eventuallyEq_one)
    (fun j x hx => planeBump.zero_of_le_dist (by
      rw [mem_closedBall_zero_iff, not_le] at hx
      rw [sub_zero, dist_zero_right, norm_smul, norm_pow, Real.norm_ofNat]
      exact hx.le.trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ one_le_two))))
    (fun x i j hi hj => by
      have h1 := hb0 i x hi
      have h2 := hb0 j x hj
      rcases lt_trichotomy i j with h | h | h
      · linarith [hb1 i j x h h1.1]
      · exact h
      · linarith [hb1 j i x h h2.1])
    (fun j => (integral_scale hb 0 (pow_ne_zero j two_ne_zero)).2) (pow_pos hε 2)
  obtain ⟨c, hc1, hc⟩ : ∃ c : ℝ, 1 ≤ c ∧ (∫ x, f x ^ 2) ≤ c * ε ^ 2 :=
    ⟨max 1 ((∫ x, f x ^ 2) / ε ^ 2), le_max_left _ _,
      (div_le_iff₀ (pow_pos hε 2)).1 (le_max_right _ _)⟩
  have hc0 : 0 < c := by linarith
  have h1 : Continuous fun q => c • (q - z) := by fun_prop
  have h2 : ContDiff ℝ ∞ fun q => f (c • (q - z)) := hf.comp (by fun_prop)
  have h3 : HasCompactSupport fun q => f (c • (q - z)) := hfc.comp_homeomorph
    ((Homeomorph.subRight z).trans (Homeomorph.smulOfNeZero c hc0.ne'))
  have h4 {F : Type} [NormedAddCommGroup F] {f : ℝ × ℝ → F} (hf : MemLp f 2 volume)
      (h : ∫ x, ‖f x‖ ^ 2 ≤ ε ^ 2) : eLpNorm f 2 volume ≤ ENNReal.ofReal ε := by
    rw [integral_norm_sq_eq hf] at h
    exact (ENNReal.le_ofReal_iff_toReal_le hf.2.ne hε.le).2 (le_of_sq_le_sq h hε.le)
  refine ⟨fun q => f (c • (q - z)), h2, fun q => hf1 _,
    (h1.tendsto' z 0 (by simp)).eventually hf2, h4 (h2.continuous.memLp_of_hasCompactSupport h3) ?_,
    h4 ((h2.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (h3.fderiv ℝ)) ?_⟩
  · simp only [Real.norm_eq_abs, sq_abs]
    rw [(integral_scale (hf.differentiable (by simp)) z hc0.ne').1, inv_mul_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hc1 (mul_pos hc0 (pow_pos hε 2)).le]
  · rwa [(integral_scale (hf.differentiable (by simp)) z hc0.ne').2]

/-- **Points have capacity zero**: finitely many points have smooth cut-off functions that are small
in mean square, with their derivatives. -/
theorem exists_contDiff_eLpNorm_le {Z : Set (ℝ × ℝ)} (hZ : Z.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ℝ × ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ q, β q ∈ Icc 0 1) ∧ (∀ z ∈ Z, ∀ᶠ q in 𝓝 z, β q = 1) ∧
      eLpNorm β 2 volume ≤ ENNReal.ofReal ε ∧
        eLpNorm (fderiv ℝ β) 2 volume ≤ ENNReal.ofReal ε := by
  induction Z, hZ using Set.Finite.induction_on generalizing ε with
  | empty =>
    obtain ⟨β, hβ, hβ1, -, h1⟩ := exists_one 0 hε
    exact ⟨β, hβ, hβ1, by simp, h1⟩
  | @insert z Z _ _ ih =>
    obtain ⟨β, hβ, hβ1, hβZ, h1, h2⟩ := ih (half_pos hε)
    obtain ⟨γ, hγ, hγ1, hγz, h3, h4⟩ := exists_one z (half_pos hε)
    have h5 (q) : fderiv ℝ (fun q => β q + γ q - β q * γ q) q =
        (1 - γ q) • fderiv ℝ β q + (1 - β q) • fderiv ℝ γ q := by
      have h5 := (hβ.differentiable (by simp) q).hasFDerivAt
      have h6 := (hγ.differentiable (by simp) q).hasFDerivAt
      refine ((h5.add h6).sub (h5.mul h6)).fderiv.trans ?_
      module
    refine ⟨fun q => β q + γ q - β q * γ q, (hβ.add hγ).sub (hβ.mul hγ), fun q => ?_, ?_,
      eLpNorm_le_add hβ.continuous hγ.continuous (fun q => ?_) hε h1 h3,
      eLpNorm_le_add (hβ.continuous_fderiv (by simp)) (hγ.continuous_fderiv (by simp))
        (fun q => ?_) hε h2 h4⟩
    · have h7 := hβ1 q
      have h8 := hγ1 q
      exact ⟨by nlinarith [h7.1, h8.1, h7.2], by nlinarith [h7.1, h8.1, h7.2, h8.2]⟩
    · rintro w (rfl | hw)
      · exact hγz.mono fun q hq => by simp [hq]
      · exact (hβZ w hw).mono fun q hq => by simp [hq]
    · have h7 := hβ1 q
      have h8 := hγ1 q
      rw [Real.norm_of_nonneg (by nlinarith [h7.1, h8.1, h7.2]), Real.norm_of_nonneg h7.1,
        Real.norm_of_nonneg h8.1]
      nlinarith [h7.1, h8.1]
    · have h7 := hβ1 q
      have h8 := hγ1 q
      rw [h5]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [h8.2]),
        Real.norm_of_nonneg (by linarith [h7.2])]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (by linarith [h8.1]))
        (mul_le_of_le_one_left (norm_nonneg _) (by linarith [h7.1]))

end FloerAnalysis.GenericCurves
