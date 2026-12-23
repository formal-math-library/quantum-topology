/-
Tests of Borel summation and of resurgence of formal power series.
-/
import Canon.Analysis.BorelSummation
import Canon.Lemmas.Analysis.ContinuationAlong
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Homotopy.Lifting

/-!
# Tests of Borel summation

* A series with `aₙ = O(Cⁿ n!)` has a transform holomorphic near `0`, and no other series has one.
  The Laplace transform of its terms gives the series back; multiplication by `τ` becomes
  integration; `∑ cⁿ τⁿ` goes to `exp (cζ)` and Euler's series to `1 / (1 + ζ)`.
* Sums along a ray are unique; the series `a + b τ` has sum `a + b τ`.
* The geometric series `∑ cⁿ τⁿ` has the Borel sum `1 / (1 - cτ)` exactly for `Re (cτ) < 1`; at
  `cτ = 1 + i` only the upper lateral sum exists and it is `i`.
* Lateral sums concern all small directions: at `-i` there is an upper one but no sum in the
  direction `π / 3`, at `2 + i` it is the reverse; a series whose transform has poles in the
  directions `arctan (1 / (2k + 1) π)`, counted from `i`, has no upper lateral sum at `i` although
  the sums in other arbitrarily small directions agree.
* The lower lateral sums of the series with conjugate coefficients are the conjugates of the upper
  lateral sums.
* The series with Borel transform `e^ζ cos (e^ζ) - sin (e^ζ)` has a sum at `1` although its integral
  does not converge absolutely.
* Euler's series `∑ (-1)ⁿ n! τⁿ` has a sum at `1` and none at `-1`, where the lateral sums differ
  by `2πi / e`; it is resurgent.
* The series with Borel transform `log (1 + ζ)`, whose continuation is many-valued, is resurgent,
  and so is the one with Borel transform `1 / (1 + e^ζ)`, whose singular set is infinite;
  `∑ (n!)² τⁿ` and the series with Borel transform `∑ₖ ζ^(2^k)` are not, nor is the one with Borel
  transform `1 / (1 + e^(1 / (1 - ζ)))`, whose poles accumulate, nor the one with Borel transform
  `1 / (1 + ζ log (1 + ζ))`, where the poles of different sheets do.
-/

namespace PowerSeries.BorelSummationSanity

open Filter MeasureTheory

open scoped ComplexConjugate Nat Topology unitInterval

/-- The series `∑ cⁿ τⁿ`. -/
noncomputable def geometric (c : ℂ) : PowerSeries ℂ := mk fun n => c ^ n

/-- Euler's series `∑ (-1)ⁿ n! τⁿ`. -/
noncomputable def euler : PowerSeries ℂ := mk fun n => (-1) ^ n * (n ! : ℂ)

/-- The series with Borel transform `log (1 + ζ)`. -/
noncomputable def eulerLog : PowerSeries ℂ :=
  mk fun n => if n = 0 then 0 else (-1) ^ (n + 1) * ((n - 1)! : ℂ)

open Classical in
/-- The series with Borel transform `∑ₖ ζ^(2^k)`. -/
noncomputable def lacunary : PowerSeries ℂ :=
  mk fun n => if n ∈ Set.range (fun k : ℕ => 2 ^ k) then (n ! : ℂ) else 0

theorem natCast_factorial_ne_zero (n : ℕ) : (n ! : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr n.factorial_ne_zero

theorem coeff_borelTransform_eq (f : PowerSeries ℂ) (n : ℕ) :
    coeff n (borelTransform f) = coeff n f / (n ! : ℂ) :=
  coeff_mk _ _

theorem coeff_borelTransform_euler (n : ℕ) : coeff n (borelTransform euler) = (-1) ^ n := by
  rw [coeff_borelTransform_eq, euler, coeff_mk, mul_div_assoc,
    div_self (natCast_factorial_ne_zero n), mul_one]

theorem hasFPowerSeriesAt_borelSeries_iff {f : PowerSeries ℂ} {g : ℂ → ℂ} :
    HasFPowerSeriesAt g (borelSeries f) 0 ↔
      ∀ᶠ z in 𝓝 0, HasSum (fun n => coeff n f / (n ! : ℂ) * z ^ n) (g z) := by
  rw [hasFPowerSeriesAt_iff]
  simp only [borelSeries, FormalMultilinearSeries.coeff_ofScalars, coeff_borelTransform_eq,
    zero_add, smul_eq_mul, mul_comm]

theorem isGevreyOne_iff_radius_pos (f : PowerSeries ℂ) :
    IsGevreyOne f ↔ 0 < (borelSeries f).radius := by
  have hn : ∀ n, ‖borelSeries f n‖ = ‖coeff n f‖ / (n ! : ℝ) := fun n => by
    rw [borelSeries, FormalMultilinearSeries.ofScalars_norm, coeff_borelTransform_eq, norm_div,
      Complex.norm_natCast]
  constructor
  · rintro ⟨C, hC⟩
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (by simpa using hC 0)
    set r : NNReal := ⟨1 / (C + 1), by positivity⟩ with hr
    refine lt_of_lt_of_le ?_ ((borelSeries f).le_radius_of_bound (r := r) C fun n => ?_)
    · have : (0 : ℝ) < (r : ℝ) := by
        show (0 : ℝ) < 1 / (C + 1)
        positivity
      exact_mod_cast this
    · have h1 : ‖coeff n f‖ / (n ! : ℝ) ≤ C ^ (n + 1) :=
        (div_le_iff₀ (by exact_mod_cast n.factorial_pos)).mpr (hC n)
      have h2 : (C / (C + 1)) ^ n ≤ 1 :=
        pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
      calc ‖borelSeries f n‖ * (r : ℝ) ^ n
          ≤ C ^ (n + 1) * (1 / (C + 1)) ^ n := by
            rw [hn]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = C * (C / (C + 1)) ^ n := by
            rw [pow_succ, div_pow, div_pow, one_pow]; ring
        _ ≤ C := mul_le_of_le_one_right hC0 h2
  · intro h
    obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
    obtain ⟨C, hC, hbound⟩ := (borelSeries f).norm_mul_pow_le_of_lt_radius hr
    refine ⟨max C (1 / r), fun n => ?_⟩
    have h1 := hbound n
    rw [hn] at h1
    have h2 : ‖coeff n f‖ / (n ! : ℝ) ≤ C * (1 / (r : ℝ)) ^ n := by
      rw [div_pow, one_pow, mul_one_div, le_div_iff₀ (pow_pos hr0' n)]; exact h1
    rw [← div_le_iff₀ (by exact_mod_cast n.factorial_pos : (0 : ℝ) < n !)]
    refine h2.trans ?_
    rw [pow_succ, mul_comm C]
    gcongr
    · exact le_max_right _ _
    · exact le_max_left _ _

/-- A series is Gevrey of order 1 exactly when `aₙ = O(Cⁿ n!)` for some `C`. -/
theorem isGevreyOne_iff_isBigO (f : PowerSeries ℂ) :
    IsGevreyOne f ↔ ∃ C : ℝ, (fun n => coeff n f) =O[atTop] fun n => C ^ n * (n ! : ℝ) := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, .of_bound C (Eventually.of_forall fun n => (hC n).trans ?_)⟩
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (by simpa using hC 0)
    rw [Real.norm_of_nonneg (by positivity), pow_succ', mul_assoc]
  · rintro ⟨C, hC⟩
    obtain ⟨D, hD, hCD⟩ : ∃ D : ℝ, 0 < D ∧ |C| ≤ D := ⟨|C| + 1, by positivity, by simp⟩
    have h1 : (fun n => coeff n f) =O[atTop] fun n => D ^ n * (n ! : ℝ) := by
      refine hC.trans (.of_bound 1 (Eventually.of_forall fun n => ?_))
      rw [one_mul, norm_mul, norm_mul, norm_pow, norm_pow, Real.norm_eq_abs C,
        Real.norm_of_nonneg hD.le]
      gcongr
    obtain ⟨K, hK⟩ := (Asymptotics.isBigO_nat_atTop_iff fun n hn => absurd hn
      (by positivity)).mp h1
    refine ⟨max K D, fun n => (hK n).trans ?_⟩
    rw [Real.norm_of_nonneg (by positivity), ← mul_assoc, pow_succ']
    gcongr
    · exact le_max_left _ _
    · exact le_max_right _ _

/-- For `|aₙ| ≤ A Cⁿ n!` the transform converges to a holomorphic function on `|ζ| < 1 / C`. -/
theorem exists_analyticOnNhd_borelTransform {f : PowerSeries ℂ} {A C : ℝ} (hC : 0 < C)
    (hf : ∀ n, ‖coeff n f‖ ≤ A * C ^ n * (n ! : ℝ)) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (Metric.ball 0 C⁻¹) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) C⁻¹,
        HasSum (fun n => coeff n (borelTransform f) * z ^ n) (g z) := by
  set p := FormalMultilinearSeries.ofScalars ℂ fun n => coeff n (borelTransform f) with hp
  have hrad : ENNReal.ofReal C⁻¹ ≤ p.radius := by
    refine p.le_radius_of_bound (r := C⁻¹.toNNReal) A fun n => ?_
    rw [hp, FormalMultilinearSeries.ofScalars_norm, coeff_borelTransform_eq, norm_div,
      Complex.norm_natCast, Real.coe_toNNReal _ (inv_nonneg.mpr hC.le), inv_pow, ← div_eq_mul_inv,
      div_le_iff₀ (by positivity), div_le_iff₀ (by exact_mod_cast n.factorial_pos)]
    exact hf n
  have hon := p.hasFPowerSeriesOnBall ((ENNReal.ofReal_pos.mpr (inv_pos.mpr hC)).trans_le hrad)
  have hball : Metric.ball (0 : ℂ) C⁻¹ ⊆ Metric.eball 0 p.radius := by
    rw [← Metric.eball_ofReal]
    exact Metric.eball_subset_eball hrad
  refine ⟨p.sum, fun z hz => hon.analyticAt_of_mem (hball hz), fun z hz => ?_⟩
  simpa [hp, mul_comm] using hon.hasSum (hball hz)

/-- A series is Gevrey of order 1 exactly when its transform converges near `0` to a holomorphic
function. -/
theorem isGevreyOne_iff_exists_analyticAt (f : PowerSeries ℂ) :
    IsGevreyOne f ↔ ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ z in 𝓝 0, HasSum (fun n => coeff n (borelTransform f) * z ^ n) (g z) := by
  rw [isGevreyOne_iff_radius_pos]
  simp only [coeff_borelTransform_eq, ← hasFPowerSeriesAt_borelSeries_iff]
  exact ⟨fun h => ⟨_, ((borelSeries f).hasFPowerSeriesOnBall h).analyticAt,
    ((borelSeries f).hasFPowerSeriesOnBall h).hasFPowerSeriesAt⟩, fun ⟨_, _, h⟩ => h.radius_pos⟩

/-- Term by term, the Laplace transform gives the series back. -/
theorem integral_exp_neg_mul_borelTransform (f : PowerSeries ℂ) (n : ℕ) (τ : ℂ) :
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-t) * (coeff n (borelTransform f) * (t * τ) ^ n) =
      coeff n f * τ ^ n := by
  have h : ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-t) * (t : ℂ) ^ n = (n ! : ℂ) := by
    rw [← Complex.Gamma_nat_eq_factorial, Complex.Gamma_eq_integral (by simp; positivity)]
    simp [Complex.GammaIntegral]
  have h2 : ∀ t : ℝ, Complex.exp (-t) * (coeff n f / (n ! : ℂ) * (t * τ) ^ n) =
      Complex.exp (-t) * (t : ℂ) ^ n * (coeff n f / (n ! : ℂ) * τ ^ n) := fun t => by
    rw [mul_pow]; ring
  simp only [coeff_borelTransform_eq, h2]
  rw [integral_mul_const, h]
  field_simp [natCast_factorial_ne_zero n]

/-- Multiplication by `τ` becomes integration from `0`. -/
theorem borelTransform_X_mul (f : PowerSeries ℂ) :
    constantCoeff (borelTransform (X * f)) = 0 ∧
      derivative ℂ (borelTransform (X * f)) = borelTransform f := by
  refine ⟨by rw [← coeff_zero_eq_constantCoeff_apply, coeff_borelTransform_eq]; simp, ?_⟩
  ext n
  rw [coeff_derivative, coeff_borelTransform_eq, coeff_borelTransform_eq, coeff_succ_X_mul,
    Nat.factorial_succ]
  have := natCast_factorial_ne_zero n
  have h2 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  push_cast
  field_simp

/-- The transform of `∑ cⁿ τⁿ` is `exp (cζ)`. -/
theorem borelTransform_geometric (c : ℂ) : borelTransform (geometric c) = rescale c (exp ℂ) := by
  ext n
  rw [coeff_borelTransform_eq, geometric, coeff_mk, coeff_rescale, coeff_exp, div_eq_mul_inv]
  simp

/-- The transform of Euler's series is `1 / (1 + ζ)`. -/
theorem borelTransform_euler : borelTransform euler = (1 + X)⁻¹ := by
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp), mul_add, mul_one]
  ext n
  cases n with
  | zero => simpa using coeff_borelTransform_euler 0
  | succ n => simp [coeff_borelTransform_euler, coeff_succ_mul_X, coeff_one, pow_succ]

theorem norm_circle (θ : ℝ) : ‖(Circle.exp θ : ℂ)‖ = 1 := Circle.norm_coe _

/-- Continuations of one germ agree on the ray. -/
theorem continuation_eq {f : PowerSeries ℂ} {g g' : ℂ → ℂ} {v : ℂ}
    (h : HasFPowerSeriesAt g (borelSeries f) 0) (h' : HasFPowerSeriesAt g' (borelSeries f) 0)
    (S : Set ℝ) (hS : IsPreconnected S) (h0 : (0 : ℝ) ∈ S)
    (hg : ∀ t ∈ S, AnalyticAt ℂ g (t * v)) (hg' : ∀ t ∈ S, AnalyticAt ℂ g' (t * v)) :
    ∀ t ∈ S, g (t * v) = g' (t * v) := by
  have he : g =ᶠ[𝓝 0] g' := by
    filter_upwards [hasFPowerSeriesAt_borelSeries_iff.mp h,
      hasFPowerSeriesAt_borelSeries_iff.mp h'] with z hz hz'
    exact hz.unique hz'
  have hU : IsPreconnected ((fun t : ℝ => (t : ℂ) * v) '' S) :=
    hS.image _ (by fun_prop : Continuous fun t : ℝ => (t : ℂ) * v).continuousOn
  have ha : AnalyticOnNhd ℂ g ((fun t : ℝ => (t : ℂ) * v) '' S) := by
    rintro z ⟨t, ht, rfl⟩; exact hg t ht
  have ha' : AnalyticOnNhd ℂ g' ((fun t : ℝ => (t : ℂ) * v) '' S) := by
    rintro z ⟨t, ht, rfl⟩; exact hg' t ht
  intro t ht
  exact ha.eqOn_of_preconnected_of_eventuallyEq ha' hU ⟨0, h0, by simp⟩ he ⟨t, ht, rfl⟩

theorem hasBorelSumAlong_unique {f : PowerSeries ℂ} {τ : ℂ} {θ : ℝ} {s s' : ℂ}
    (h : HasBorelSumAlong f τ θ s) (h' : HasBorelSumAlong f τ θ s') : s = s' := by
  obtain ⟨g, hg, ha, hs⟩ := h
  obtain ⟨g', hg', ha', hs'⟩ := h'
  refine tendsto_nhds_unique hs (hs'.congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le hR] at ht
  have := continuation_eq (v := (Circle.exp θ : ℂ) * τ) hg' hg (Set.Ici 0) isPreconnected_Ici
    Set.self_mem_Ici (fun t ht => by rw [← mul_assoc]; exact ha' t ht)
    (fun t ht => by rw [← mul_assoc]; exact ha t ht) t ht.1
  rw [← mul_assoc] at this
  simp only [this]

theorem hasFPowerSeriesAt_linear (a b : ℂ) :
    HasFPowerSeriesAt (fun z => a + b * z) (borelSeries (C a + C b * X)) 0 := by
  refine hasFPowerSeriesAt_borelSeries_iff.mpr (Eventually.of_forall fun z => ?_)
  have h : ∀ n ∉ Finset.range 2, coeff n (C a + C b * X) / (n ! : ℂ) * z ^ n = 0 := by
    intro n hn
    have h2 : 2 ≤ n := not_lt.mp fun h => hn (Finset.mem_range.mpr h)
    simp [coeff_C, coeff_C_mul, coeff_X, show n ≠ 0 by omega, show n ≠ 1 by omega]
  have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) h
  simpa [Finset.sum_range_succ, coeff_C, coeff_C_mul, coeff_X] using this

/-- The sum of `a + b τ` is `a + b τ`, in every direction with `cos θ > 0`. -/
theorem hasBorelSumAlong_linear (a b τ : ℂ) (θ : ℝ) (hθ : 0 < Real.cos θ) :
    HasBorelSumAlong (C a + C b * X) τ θ (a + b * τ) := by
  refine ⟨fun z => a + b * z, hasFPowerSeriesAt_linear a b,
    fun t _ => by fun_prop, ?_⟩
  set u : ℂ := (Circle.exp θ : ℂ) with hu
  have hre : u.re = Real.cos θ := by rw [hu, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  let F : ℝ → ℂ := fun t => -(Complex.exp (-(t * u)) * (a + b * τ + b * τ * (t * u)))
  have hF : ∀ t : ℝ, HasDerivAt F (u * Complex.exp (-(t * u)) * (a + b * (t * u * τ))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * u) u t := by
      simpa using (hasDerivAt_id t).ofReal_comp.mul_const u
    have h2 := ((h1.neg.cexp).mul ((h1.const_mul (b * τ)).const_add (a + b * τ))).neg
    refine h2.congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have hint : ∀ R : ℝ, ∫ t in (0 : ℝ)..R,
      u * Complex.exp (-(t * u)) * (a + b * (t * u * τ)) = F R - F 0 := fun R =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
      (by apply Continuous.intervalIntegrable; fun_prop)
  simp only [hint]
  have hlim : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb : ∀ t : ℝ, 0 ≤ t → ‖F t‖ ≤
        ‖a + b * τ‖ * Real.exp (-(t * Real.cos θ)) +
          ‖b * τ‖ * (t * Real.exp (-(t * Real.cos θ))) := by
      intro t ht
      simp only [F, norm_neg, norm_mul, Complex.norm_exp]
      rw [show (-((t : ℂ) * u)).re = -(t * Real.cos θ) by simp [hre]]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_nonneg _)).trans (le_of_eq ?_)
      simp only [norm_mul, Complex.norm_real, hu, norm_circle, Real.norm_eq_abs, abs_of_nonneg ht]
      ring
    have e1 : Tendsto (fun t : ℝ => Real.exp (-(t * Real.cos θ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.atTop_mul_const hθ))
    have e2 : Tendsto (fun t : ℝ => t * Real.exp (-(t * Real.cos θ))) atTop (𝓝 0) := by
      have := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ hθ)
      refine this.congr fun t => ?_
      rw [Real.rpow_one, neg_mul, mul_comm t (Real.cos θ)]
    refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono hb) ?_
    simpa using (e1.const_mul ‖a + b * τ‖).add (e2.const_mul ‖b * τ‖)
  simpa [F] using hlim.sub_const (F 0)

theorem hasBorelSum_linear (a b τ : ℂ) : HasBorelSum (C a + C b * X) τ (a + b * τ) :=
  hasBorelSumAlong_linear a b τ 0 (by simp)

theorem hasFPowerSeriesAt_geometric (c : ℂ) :
    HasFPowerSeriesAt (fun z => Complex.exp (c * z)) (borelSeries (geometric c)) 0 := by
  refine hasFPowerSeriesAt_borelSeries_iff.mpr (Eventually.of_forall fun z => ?_)
  rw [Complex.exp_eq_exp_ℂ]
  refine (NormedSpace.expSeries_div_hasSum_exp (c * z)).congr_fun fun n => ?_
  rw [geometric, coeff_mk, mul_pow]; ring

theorem tendsto_exp_neg_mul {a : ℂ} (h : 0 < a.re) :
    Tendsto (fun R : ℝ => Complex.exp (-(R * a))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Complex.norm_exp, Complex.neg_re, Complex.re_ofReal_mul]
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const h))

theorem not_tendsto_exp_neg_mul {a : ℂ} (ha : a ≠ 0) (h : a.re ≤ 0) (L : ℂ) :
    ¬ Tendsto (fun R : ℝ => Complex.exp (-(R * a))) atTop (𝓝 L) := by
  intro hL
  have hn : 1 ≤ ‖L‖ := by
    refine ge_of_tendsto hL.norm ((eventually_ge_atTop (0 : ℝ)).mono fun R hR => ?_)
    rw [Complex.norm_exp, Complex.neg_re, Complex.re_ofReal_mul]
    exact Real.one_le_exp (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hR h))
  set e : ℝ := 1 / ‖a‖ with he
  have h2 : Tendsto (fun R : ℝ => Complex.exp (-(R * a))) atTop
      (𝓝 (L * Complex.exp (-(e * a)))) := by
    refine ((hL.comp (tendsto_atTop_add_const_right _ (-e) tendsto_id)).mul_const
      (Complex.exp (-(e * a)))).congr fun R => ?_
    simp only [Function.comp, id, ← Complex.exp_add]
    congr 1; push_cast; ring
  have h3 : L * Complex.exp (-(e * a)) = L * 1 := by
    rw [mul_one]; exact tendsto_nhds_unique h2 hL
  have h4 : Complex.exp (-((e : ℂ) * a)) = Complex.exp 0 := by
    rw [Complex.exp_zero]
    exact mul_left_cancel₀ (norm_pos_iff.mp (by linarith)) h3
  obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.mp h4
  have h5 : (1 : ℝ) = |(n : ℝ)| * (2 * Real.pi) := by
    have := congrArg norm hn'
    simpa [he, ha, abs_of_pos Real.pi_pos, Complex.norm_intCast] using this
  rcases eq_or_ne n 0 with rfl | hn0
  · simp at h5
  · have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    nlinarith [Real.pi_gt_three]

/-- The geometric series: a sum exists exactly when `Re (e^{iθ} (1 - cτ)) > 0`. -/
theorem hasBorelSumAlong_geometric_iff (c τ : ℂ) (θ : ℝ) (s : ℂ) (hw : 1 - c * τ ≠ 0) :
    HasBorelSumAlong (geometric c) τ θ s ↔
      0 < ((Circle.exp θ : ℂ) * (1 - c * τ)).re ∧ s = 1 / (1 - c * τ) := by
  set u : ℂ := (Circle.exp θ : ℂ) with hu
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by rw [hu, norm_circle]; norm_num)
  set a : ℂ := u * (1 - c * τ) with ha
  have ha0 : a ≠ 0 := mul_ne_zero hu0 hw
  have hF : ∀ t : ℝ, HasDerivAt (fun t : ℝ => -(Complex.exp (-(t * a)) / (1 - c * τ)))
      (u * Complex.exp (-(t * u)) * Complex.exp (c * (t * u * τ))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * a) a t := by
      simpa using (hasDerivAt_id t).ofReal_comp.mul_const a
    refine (h1.neg.cexp.div_const (1 - c * τ)).neg.congr_deriv ?_
    rw [mul_assoc u, ← Complex.exp_add, ha,
      show -((t : ℂ) * u) + c * (t * u * τ) = -(t * (u * (1 - c * τ))) by ring]
    simp only [Pi.neg_apply]
    field_simp
  have hint : ∀ R : ℝ, ∫ t in (0 : ℝ)..R,
      u * Complex.exp (-(t * u)) * Complex.exp (c * (t * u * τ)) =
        (1 - Complex.exp (-(R * a))) / (1 - c * τ) := fun R => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero]
    ring
  have hsum : 0 < a.re → HasBorelSumAlong (geometric c) τ θ (1 / (1 - c * τ)) := fun hpos => by
    refine ⟨fun z => Complex.exp (c * z), hasFPowerSeriesAt_geometric c, fun t _ => by fun_prop, ?_⟩
    simp only [← hu, hint]
    simpa using ((tendsto_const_nhds (x := (1 : ℂ))).sub (tendsto_exp_neg_mul hpos)).div_const
      (1 - c * τ)
  refine ⟨fun h => ?_, fun h => h.2 ▸ hsum h.1⟩
  rcases lt_or_ge 0 a.re with hpos | hneg
  · exact ⟨hpos, hasBorelSumAlong_unique h (hsum hpos)⟩
  · obtain ⟨g, hg, hga, hgs⟩ := h
    have hlim : Tendsto (fun R : ℝ => (1 - Complex.exp (-(R * a))) / (1 - c * τ)) atTop (𝓝 s) := by
      refine hgs.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun R hR => ?_)
      dsimp only
      rw [← hint R]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hR] at ht
      have := continuation_eq (v := u * τ) hg (hasFPowerSeriesAt_geometric c) (Set.Ici 0)
        isPreconnected_Ici Set.self_mem_Ici
        (fun t ht => by rw [← mul_assoc]; exact hga t ht)
        (fun t _ => by fun_prop) t ht.1
      rw [← mul_assoc] at this
      simp only [← hu, this]
    exfalso
    refine not_tendsto_exp_neg_mul ha0 hneg (1 - s * (1 - c * τ)) ?_
    refine ((hlim.mul_const (1 - c * τ)).const_sub 1).congr fun R => ?_
    field_simp
    ring

/-- The Borel sum continues the geometric series beyond its disc. -/
theorem hasBorelSum_geometric_neg_three : HasBorelSum (geometric 1) (-3) (1 / 4) :=
  (hasBorelSumAlong_geometric_iff 1 (-3) 0 (1 / 4) (by norm_num)).mpr (by norm_num)

/-- Off the singular rays the two lateral sums are the sum. -/
theorem lateralBorelSums_geometric_neg_three :
    HasUpperLateralBorelSum (geometric 1) (-3) (1 / 4) ∧
      HasLowerLateralBorelSum (geometric 1) (-3) (1 / 4) := by
  have h : ∀ᶠ θ in 𝓝 (0 : ℝ), HasBorelSumAlong (geometric 1) (-3) θ (1 / 4) := by
    have hc : ∀ᶠ θ in 𝓝 (0 : ℝ), 0 < Real.cos θ :=
      continuous_const.continuousAt.eventually_lt Real.continuous_cos.continuousAt (by simp)
    filter_upwards [hc] with θ hθ
    refine (hasBorelSumAlong_geometric_iff 1 (-3) θ (1 / 4) (by norm_num)).mpr ⟨?_, by norm_num⟩
    norm_num [Complex.mul_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    exact hθ
  exact ⟨h.filter_mono nhdsWithin_le_nhds, h.filter_mono nhdsWithin_le_nhds⟩

/-- The function `e^ζ cos (e^ζ) - sin (e^ζ)`. -/
noncomputable def waveTransform (z : ℂ) : ℂ :=
  Complex.exp z * Complex.cos (Complex.exp z) - Complex.sin (Complex.exp z)

/-- The series with Borel transform `e^ζ cos (e^ζ) - sin (e^ζ)`. -/
noncomputable def wave : PowerSeries ℂ := mk fun n => iteratedDeriv n waveTransform 0

theorem analyticAt_waveTransform (z : ℂ) : AnalyticAt ℂ waveTransform z := by
  unfold waveTransform
  fun_prop

theorem hasFPowerSeriesAt_wave : HasFPowerSeriesAt waveTransform (borelSeries wave) 0 := by
  have h : borelSeries wave = FormalMultilinearSeries.ofScalars ℂ
      fun n => iteratedDeriv n waveTransform 0 / (n ! : ℂ) := by
    unfold borelSeries
    congr 1
    funext n
    rw [coeff_borelTransform_eq, wave, coeff_mk]
  exact h ▸ (analyticAt_waveTransform 0).hasFPowerSeriesAt

/-- The function `cos (e^t)` is not absolutely integrable on the half line: otherwise so would be
`1 = 2 cos² (e^t) - cos (2 e^t)`. -/
theorem not_integrableOn_cos_exp :
    ¬ IntegrableOn (fun t : ℝ => Real.cos (Real.exp t)) (Set.Ioi 0) := by
  intro h
  have h2 : IntegrableOn (fun t : ℝ => Real.cos (2 * Real.exp t)) (Set.Ioi 0) := by
    have h1 := ((measurePreserving_add_right volume (Real.log 2)).integrableOn_comp_preimage
      (measurableEmbedding_addRight _)).2
        (h.mono_set (Set.Ioi_subset_Ioi (Real.log_nonneg one_le_two)))
    rw [Set.preimage_add_const_Ioi, sub_self] at h1
    refine h1.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp [Real.exp_add, Real.exp_log, mul_comm]
  have h3 : IntegrableOn (fun t : ℝ => Real.cos (Real.exp t) ^ 2) (Set.Ioi 0) := by
    refine h.norm.mono' (by fun_prop) (.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, ← sq_abs]
    nlinarith [abs_nonneg (Real.cos (Real.exp t)), Real.abs_cos_le_one (Real.exp t)]
  have h4 := (h3.const_mul 2).sub h2
  have h5 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioi 0) := by
    refine h4.congr (.of_forall fun t => ?_)
    simp [Real.cos_two_mul]
  simp at h5

/-- The integral of a Borel sum may converge only conditionally: for the transform
`e^ζ cos (e^ζ) - sin (e^ζ)` and `τ = 1` the integrand is the derivative of `e^(-t) sin (e^t)`, which
tends to `0`, and it is not absolutely integrable. -/
theorem hasBorelSum_wave : HasBorelSum wave 1 (-Complex.sin 1) ∧
    ¬ IntegrableOn (fun t : ℝ => Complex.exp (-t) * waveTransform t) (Set.Ioi 0) := by
  have hexp (t : ℝ) : Complex.exp (-t) * waveTransform t =
      Complex.cos (Complex.exp t) - Complex.exp (-t) * Complex.sin (Complex.exp t) := by
    rw [waveTransform, mul_sub, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
      one_mul]
  let F (t : ℝ) : ℂ := Complex.exp (-t) * Complex.sin (Complex.exp t)
  have hF (t : ℝ) : HasDerivAt F (Complex.exp (-t) * waveTransform t) t := by
    refine (((hasDerivAt_id (t : ℂ)).neg.cexp.mul
      (Complex.hasDerivAt_exp t).csin).congr_deriv ?_).comp_ofReal
    rw [waveTransform]
    simp only [Pi.neg_apply, id]
    ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun t => Real.exp (-t)) (fun t => ?_)
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal, ← Complex.ofReal_exp,
      ← Complex.ofReal_sin, Complex.norm_real]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_sin_le_one _)
  refine ⟨⟨waveTransform, hasFPowerSeriesAt_wave, fun t _ => analyticAt_waveTransform _, ?_⟩,
    fun h => ?_⟩
  · have h1 (R : ℝ) : ∫ t in (0 : ℝ)..R, (Circle.exp 0 : ℂ) * Complex.exp (-(t * Circle.exp 0)) *
        waveTransform (t * Circle.exp 0 * 1) = F R - F 0 := by
      simp only [Circle.exp_zero, Circle.coe_one, mul_one, one_mul]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
        (Continuous.intervalIntegrable ?_ _ _)
      unfold waveTransform
      fun_prop
    simp only [h1]
    simpa [F] using hlim.sub_const (F 0)
  · refine not_integrableOn_cos_exp ?_
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi 0) := integrableOn_exp_neg_Ioi 0
    have h2 : IntegrableOn (fun t : ℝ => Real.exp (-t) * Real.sin (Real.exp t)) (Set.Ioi 0) := by
      refine h1.mono' (by fun_prop) (.of_forall fun t => ?_)
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_sin_le_one _)
    refine (h.re.add h2).congr (.of_forall fun t => ?_)
    simp only [Pi.add_apply]
    rw [hexp, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    exact sub_add_cancel _ _

theorem re_circle_mul_neg_I (θ : ℝ) :
    ((Circle.exp θ : ℂ) * (1 - 1 * (1 + Complex.I))).re = Real.sin θ := by
  simp [Complex.mul_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- At `cτ = 1 + i` the upper lateral sum is `i`. -/
theorem hasUpperLateralBorelSum_geometric :
    HasUpperLateralBorelSum (geometric 1) (1 + Complex.I) Complex.I := by
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with θ hθ
  refine (hasBorelSumAlong_geometric_iff _ _ θ _ (by simp)).mpr ⟨?_, by simp⟩
  rw [re_circle_mul_neg_I]; exact Real.sin_pos_of_mem_Ioo hθ

/-- At `cτ = 1 + i` there is neither a sum nor a lower lateral sum. -/
theorem not_hasLowerLateralBorelSum_geometric (s : ℂ) :
    ¬ HasLowerLateralBorelSum (geometric 1) (1 + Complex.I) s ∧
      ¬ HasBorelSum (geometric 1) (1 + Complex.I) s := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨θ, hθ, hsum⟩ :=
      (Filter.Eventually.and (Ioo_mem_nhdsLT (neg_lt_zero.mpr Real.pi_pos)) h).exists
    have h1 := ((hasBorelSumAlong_geometric_iff _ _ θ s (by simp)).mp hsum).1
    rw [re_circle_mul_neg_I] at h1
    exact (Real.sin_neg_of_neg_of_neg_pi_lt hθ.2 hθ.1).not_gt h1
  · have h1 := ((hasBorelSumAlong_geometric_iff _ _ 0 s (by simp)).mp h).1
    rw [re_circle_mul_neg_I] at h1
    simp at h1

theorem hasBorelSumAlong_geometric_one_iff {τ : ℂ} (a b : ℝ) (h : 1 - τ = a + b * Complex.I)
    (h0 : a ≠ 0) (θ : ℝ) (s : ℂ) : HasBorelSumAlong (geometric 1) τ θ s ↔
      0 < a * Real.cos θ - b * Real.sin θ ∧ s = 1 / (1 - τ) := by
  rw [hasBorelSumAlong_geometric_iff, one_mul, h]
  · simp [Complex.mul_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_re, mul_comm (Real.cos θ), mul_comm (Real.sin θ)]
  · rw [one_mul, h]
    exact fun h => h0 (by simpa using congrArg Complex.re h)

theorem cos_lt_sin_pi_div_three : Real.cos (Real.pi / 3) < Real.sin (Real.pi / 3) := by
  rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
  gcongr
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- At `∓i` there are lateral sums, although there is no sum in the direction `±π / 3`. -/
theorem lateralBorelSums_geometric_I :
    (HasUpperLateralBorelSum (geometric 1) (-Complex.I) (1 / (1 + Complex.I)) ∧
      ∀ s, ¬ HasBorelSumAlong (geometric 1) (-Complex.I) (Real.pi / 3) s) ∧
    HasLowerLateralBorelSum (geometric 1) Complex.I (1 / (1 - Complex.I)) ∧
      ∀ s, ¬ HasBorelSumAlong (geometric 1) Complex.I (-(Real.pi / 3)) s := by
  have h : ∀ b : ℝ, ∀ᶠ θ in 𝓝 (0 : ℝ), 0 < 1 * Real.cos θ - b * Real.sin θ := fun b =>
    continuousAt_const.eventually_lt (by fun_prop) (by simp)
  have h₁ := hasBorelSumAlong_geometric_one_iff (τ := -Complex.I) 1 1 (by simp) one_ne_zero
  have h₂ := hasBorelSumAlong_geometric_one_iff (τ := Complex.I) 1 (-1) (by simp [sub_eq_add_neg])
    one_ne_zero
  refine ⟨⟨?_, fun s hs => ?_⟩, ?_, fun s hs => ?_⟩
  · filter_upwards [(h 1).filter_mono nhdsWithin_le_nhds] with θ hθ
    exact (h₁ θ _).mpr ⟨hθ, by simp⟩
  · linarith [((h₁ _ s).mp hs).1, cos_lt_sin_pi_div_three]
  · filter_upwards [(h (-1)).filter_mono nhdsWithin_le_nhds] with θ hθ
    exact (h₂ θ _).mpr ⟨hθ, rfl⟩
  · have := ((h₂ _ s).mp hs).1
    rw [Real.cos_neg, Real.sin_neg] at this
    linarith [cos_lt_sin_pi_div_three]

/-- At `2 ± i` there is a sum in the direction `±π / 3`, but no lateral sum. -/
theorem not_lateralBorelSums_geometric_two_add_I :
    (HasBorelSumAlong (geometric 1) (2 + Complex.I) (Real.pi / 3) (1 / (-1 - Complex.I)) ∧
      ∀ s, ¬ HasUpperLateralBorelSum (geometric 1) (2 + Complex.I) s) ∧
    HasBorelSumAlong (geometric 1) (2 - Complex.I) (-(Real.pi / 3)) (1 / (-1 + Complex.I)) ∧
      ∀ s, ¬ HasLowerLateralBorelSum (geometric 1) (2 - Complex.I) s := by
  have h : ∀ b : ℝ, ∀ᶠ θ in 𝓝 (0 : ℝ), (-1) * Real.cos θ - b * Real.sin θ < 0 := fun b =>
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp)
  have h₁ := hasBorelSumAlong_geometric_one_iff (τ := 2 + Complex.I) (-1) (-1) (by push_cast; ring)
    (neg_ne_zero.mpr one_ne_zero)
  have h₂ := hasBorelSumAlong_geometric_one_iff (τ := 2 - Complex.I) (-1) 1 (by push_cast; ring)
    (neg_ne_zero.mpr one_ne_zero)
  refine ⟨⟨(h₁ _ _).mpr ⟨?_, by ring⟩, fun s hs => ?_⟩, (h₂ _ _).mpr ⟨?_, by ring⟩,
    fun s hs => ?_⟩
  · linarith [cos_lt_sin_pi_div_three]
  · obtain ⟨θ, hθ, hs⟩ := (((h (-1)).filter_mono nhdsWithin_le_nhds).and hs).exists
    exact hθ.not_gt ((h₁ θ s).mp hs).1
  · rw [Real.cos_neg, Real.sin_neg]
    linarith [cos_lt_sin_pi_div_three]
  · obtain ⟨θ, hθ, hs⟩ := (((h 1).filter_mono nhdsWithin_le_nhds).and hs).exists
    exact hθ.not_gt ((h₂ θ s).mp hs).1

/-- The function `-(1 + (1 + i) e^(ζ + 1)) / (1 + e^(ζ + 1))²`, with poles `-1 + (2k + 1) π i`. -/
noncomputable def fenceTransform (z : ℂ) : ℂ :=
  -(1 + (1 + Complex.I) * Complex.exp (z + 1)) / (1 + Complex.exp (z + 1)) ^ 2

/-- The series with Borel transform `fenceTransform`. -/
noncomputable def fence : PowerSeries ℂ := mk fun n => iteratedDeriv n fenceTransform 0

theorem analyticAt_fenceTransform {z : ℂ} (h : 1 + Complex.exp (z + 1) ≠ 0) :
    AnalyticAt ℂ fenceTransform z := by
  unfold fenceTransform
  exact AnalyticAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 2 h)

theorem one_add_exp_ne_zero {z : ℂ} (h : z.re = -1 → Complex.exp (z + 1) = 1) :
    1 + Complex.exp (z + 1) ≠ 0 := by
  intro h0
  have h1 : Complex.exp (z + 1) = -1 := by linear_combination h0
  have h2 := congrArg norm h1
  rw [Complex.norm_exp, norm_neg, norm_one, Real.exp_eq_one_iff, Complex.add_re,
    Complex.one_re] at h2
  rw [h (by linarith)] at h1
  norm_num at h1

theorem hasFPowerSeriesAt_fence : HasFPowerSeriesAt fenceTransform (borelSeries fence) 0 := by
  have h : borelSeries fence = FormalMultilinearSeries.ofScalars ℂ
      fun n => iteratedDeriv n fenceTransform 0 / (n ! : ℂ) := by
    unfold borelSeries
    congr 1
    funext n
    rw [coeff_borelTransform_eq, fence, coeff_mk]
  exact h ▸ (analyticAt_fenceTransform (one_add_exp_ne_zero (by simp))).hasFPowerSeriesAt

theorem re_mul_circle_mul_I (t θ : ℝ) :
    ((t : ℂ) * (Circle.exp θ : ℂ) * Complex.I).re = -(t * Real.sin θ) := by
  simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, Complex.mul_re]

/-- Along a ray that meets no pole the sum is `-1 / (1 + e)`. -/
theorem hasBorelSumAlong_fence {θ : ℝ} (hc : 0 < Real.cos θ) (hs : 0 < Real.sin θ) {m : ℤ}
    (h : Real.cos θ = m * (2 * Real.pi) * Real.sin θ) :
    HasBorelSumAlong fence Complex.I θ (-(1 + Complex.exp 1)⁻¹) := by
  set u : ℂ := (Circle.exp θ : ℂ) with hu
  have hu' : u = Real.cos θ + Real.sin θ * Complex.I := by
    rw [hu, Circle.coe_exp, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hne : ∀ t : ℝ, 1 + Complex.exp (t * u * Complex.I + 1) ≠ 0 := fun t =>
    one_add_exp_ne_zero fun ht => by
      rw [hu, re_mul_circle_mul_I, neg_inj] at ht
      refine Complex.exp_eq_one_iff.mpr ⟨m, ?_⟩
      have ht' : (t : ℂ) * (Real.sin θ : ℂ) = 1 := by exact_mod_cast ht
      have h' : (Real.cos θ : ℂ) = m * (2 * Real.pi) * (Real.sin θ : ℂ) := by exact_mod_cast h
      rw [hu', h']
      linear_combination ((m : ℂ) * (2 * Real.pi) * Complex.I - 1) * ht' +
        (t : ℂ) * (Real.sin θ : ℂ) * Complex.I_sq
  refine ⟨fenceTransform, hasFPowerSeriesAt_fence,
    fun t _ => analyticAt_fenceTransform (hne t), ?_⟩
  have hF : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => Complex.exp (-(t * u)) * (1 + Complex.exp (t * u * Complex.I + 1))⁻¹)
      (u * Complex.exp (-(t * u)) * fenceTransform (t * u * Complex.I)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * u) u t := by
      simpa using (hasDerivAt_id t).ofReal_comp.mul_const u
    refine (h1.neg.cexp.mul
      ((((h1.mul_const Complex.I).add_const 1).cexp.const_add 1).inv (hne t))).congr_deriv ?_
    have := hne t
    simp only [fenceTransform, Pi.neg_apply, Pi.inv_apply]
    field_simp
    ring
  have h1 : Tendsto (fun R : ℝ => (1 + Complex.exp (R * u * Complex.I + 1))⁻¹) atTop
      (𝓝 (1 + 0)⁻¹) := by
    refine Tendsto.inv₀ (tendsto_const_nhds.add ?_) (by simp)
    have := (tendsto_exp_neg_mul (a := -(u * Complex.I)) (by
      simpa [hu', -Complex.ofReal_sin, -Complex.ofReal_cos] using hs)).mul_const
      (Complex.exp 1)
    rw [zero_mul] at this
    refine this.congr fun R => ?_
    rw [← Complex.exp_add]; congr 1; ring
  have h2 := ((tendsto_exp_neg_mul (a := u) (by
    simpa [hu', -Complex.ofReal_sin, -Complex.ofReal_cos] using hc)).mul h1).sub_const
    (1 + Complex.exp 1)⁻¹
  rw [zero_mul, zero_sub] at h2
  refine h2.congr fun R => ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    (Continuous.intervalIntegrable (by
      refine Continuous.mul (by fun_prop) (continuous_iff_continuousAt.mpr fun t => ?_)
      exact (analyticAt_fenceTransform (hne t)).continuousAt.comp
        (f := fun t : ℝ => (t : ℂ) * u * Complex.I) (by fun_prop)) _ _)]
  simp

/-- Along a ray that meets a pole there is no sum. -/
theorem not_hasBorelSumAlong_fence {θ : ℝ} (hs : 0 < Real.sin θ) {m : ℤ}
    (h : Real.cos θ = (2 * m + 1) * Real.pi * Real.sin θ) (s : ℂ) :
    ¬ HasBorelSumAlong fence Complex.I θ s := by
  rintro ⟨g, hg, ha, -⟩
  set u : ℂ := (Circle.exp θ : ℂ) with hu
  have hu' : u = Real.cos θ + Real.sin θ * Complex.I := by
    rw [hu, Circle.coe_exp, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  set r : ℝ := (Real.sin θ)⁻¹ with hr
  have he : Complex.exp (r * (u * Complex.I) + 1) = -1 := by
    have hr' : (r : ℂ) * (Real.sin θ : ℂ) = 1 := by
      exact_mod_cast inv_mul_cancel₀ hs.ne'
    have h' : (Real.cos θ : ℂ) = (2 * m + 1) * Real.pi * (Real.sin θ : ℂ) := by exact_mod_cast h
    rw [show (r : ℂ) * (u * Complex.I) + 1 = m * (2 * Real.pi * Complex.I) + Real.pi * Complex.I by
      rw [hu', h']
      linear_combination ((2 * m + 1) * Real.pi * Complex.I - 1) * hr' +
        (r : ℂ) * (Real.sin θ : ℂ) * Complex.I_sq, Complex.exp_add, Complex.exp_pi_mul_I,
      Complex.exp_int_mul_two_pi_mul_I, one_mul]
  have hr0 : 0 < r := inv_pos.mpr hs
  have hne : ∀ t ∈ Set.Ico 0 r, 1 + Complex.exp (t * (u * Complex.I) + 1) ≠ 0 := fun t ht =>
    one_add_exp_ne_zero fun h => absurd ht.2 (by
      rw [← mul_assoc, hu, re_mul_circle_mul_I, neg_inj] at h
      rw [eq_inv_of_mul_eq_one_left h]; exact lt_irrefl _)
  have heq := continuation_eq (v := u * Complex.I) hg hasFPowerSeriesAt_fence (Set.Ico 0 r)
    isPreconnected_Ico ⟨le_rfl, hr0⟩ (fun t ht => by rw [← mul_assoc]; exact ha t ht.1)
    fun t ht => analyticAt_fenceTransform (hne t ht)
  have hga : ContinuousAt (fun t : ℝ => g (t * (u * Complex.I))) r := by
    have := (ha r hr0.le).continuousAt
    rw [mul_assoc] at this
    exact this.comp (f := fun t : ℝ => (t : ℂ) * (u * Complex.I)) (by fun_prop)
  have h1 : ContinuousAt (fun t : ℝ => g (t * (u * Complex.I)) *
      (1 + Complex.exp (t * (u * Complex.I) + 1)) ^ 2) r := hga.mul (by fun_prop)
  have h2 : ContinuousAt (fun t : ℝ => -(1 + (1 + Complex.I) *
      Complex.exp (t * (u * Complex.I) + 1))) r := by fun_prop
  have h3 := tendsto_nhds_unique (h2.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio r)))
    ((h1.tendsto.mono_left nhdsWithin_le_nhds).congr' (by
      filter_upwards [Ioo_mem_nhdsLT hr0] with t ht
      rw [heq t ⟨ht.1.le, ht.2⟩, fenceTransform, div_mul_cancel₀]
      exact pow_ne_zero 2 (hne t ⟨ht.1.le, ht.2⟩)))
  simp [he] at h3

theorem tendsto_arctan_inv : Tendsto (fun n : ℕ => Real.arctan (n * Real.pi)⁻¹) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h := (Real.continuous_arctan.tendsto 0).comp (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos))
    rwa [Real.arctan_zero] at h
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact Real.arctan_pos.mpr (by positivity)

theorem cos_arctan_inv {x : ℝ} (hx : 0 < x) :
    Real.cos (Real.arctan x⁻¹) = x * Real.sin (Real.arctan x⁻¹) := by
  rw [Real.cos_arctan, Real.sin_arctan]
  field_simp

/-- In some arbitrarily small directions the sums agree, in others there is none. -/
theorem not_hasUpperLateralBorelSum_fence :
    (∃ᶠ θ in 𝓝[>] (0 : ℝ), HasBorelSumAlong fence Complex.I θ (-(1 + Complex.exp 1)⁻¹)) ∧
      ∀ s, ¬ HasUpperLateralBorelSum fence Complex.I s := by
  have h : ∀ n : ℕ, 0 < n → 0 < Real.sin (Real.arctan (n * Real.pi)⁻¹) := fun n hn =>
    Real.sin_pos_of_pos_of_lt_pi (Real.arctan_pos.mpr (by positivity))
      ((Real.arctan_lt_pi_div_two _).trans (by linarith [Real.pi_pos]))
  have h2 : ∀ k : ℕ, Tendsto (fun n : ℕ => Real.arctan ((2 * n + k : ℕ) * Real.pi)⁻¹) atTop
      (𝓝[>] 0) := fun k =>
    tendsto_arctan_inv.comp (tendsto_atTop_mono (g := fun n => 2 * n + k) (f := id)
      (fun n => by simp only [id]; omega) tendsto_id)
  refine ⟨(h2 2).frequently (Frequently.of_forall fun n => ?_), fun s hs => ?_⟩
  · refine hasBorelSumAlong_fence (Real.cos_arctan_pos _) (h _ (Nat.succ_pos _)) (m := n + 1)
      ((cos_arctan_inv (by positivity)).trans ?_)
    push_cast
    ring
  · obtain ⟨n, hn⟩ := ((h2 1).eventually hs).exists
    refine not_hasBorelSumAlong_fence (h _ (Nat.succ_pos _)) (m := n)
      ((cos_arctan_inv (by positivity)).trans ?_) s hn
    push_cast
    rfl

/-- A Borel sum of the series with conjugate coefficients is the conjugate of a Borel sum. -/
theorem hasBorelSumAlong_conj {f : PowerSeries ℂ} {τ : ℂ} {θ : ℝ} {s : ℂ}
    (h : HasBorelSumAlong f τ θ s) :
    HasBorelSumAlong (map (starRingEnd ℂ) f) (conj τ) (-θ) (conj s) := by
  obtain ⟨g, hg, ha, hl⟩ := h
  have hu : (Circle.exp (-θ) : ℂ) = conj (Circle.exp θ : ℂ) := by
    rw [Circle.exp_neg, Circle.coe_inv_eq_conj]
  have hc : ∀ t : ℝ, conj (t * (Circle.exp (-θ) : ℂ) * conj τ) = t * Circle.exp θ * τ := fun t => by
    simp only [hu, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  refine ⟨conj ∘ g ∘ conj, ?_, fun t ht => ?_, ?_⟩
  · rw [hasFPowerSeriesAt_borelSeries_iff] at hg ⊢
    filter_upwards [(Complex.continuous_conj.tendsto' 0 0 (map_zero _)).eventually hg] with z hz
    simpa using Complex.hasSum_conj'.mpr hz
  · have := ha t ht
    rw [Complex.analyticAt_iff_eventually_differentiableAt] at this ⊢
    filter_upwards [(Complex.continuous_conj.tendsto' _ _ (hc t)).eventually this] with z hz
    exact differentiableAt_conj_conj_iff.mpr hz
  · refine ((Complex.continuous_conj.tendsto s).comp hl).congr fun R => ?_
    simp only [Function.comp_apply, intervalIntegral, map_sub, ← integral_conj, map_mul,
      ← Complex.exp_conj, map_neg, Complex.conj_ofReal, Complex.conj_conj, hu]

theorem eventually_nhdsLT_zero_iff {p : ℝ → Prop} :
    (∀ᶠ θ in 𝓝[<] 0, p θ) ↔ ∀ᶠ θ in 𝓝[>] 0, p (-θ) := by
  have h₁ := tendsto_neg_nhdsGT (a := (0 : ℝ))
  have h₂ := tendsto_neg_nhdsLT (a := (0 : ℝ))
  rw [neg_zero] at h₁ h₂
  exact ⟨h₁.eventually, fun h => (h₂.eventually h).mono fun θ hθ => neg_neg θ ▸ hθ⟩

/-- The lower lateral sums of the conjugate series are the conjugate upper lateral sums. -/
theorem hasLowerLateralBorelSum_conj {f : PowerSeries ℂ} {τ s : ℂ} :
    HasLowerLateralBorelSum (map (starRingEnd ℂ) f) (conj τ) (conj s) ↔
      HasUpperLateralBorelSum f τ s := by
  have hf : map (starRingEnd ℂ) (map (starRingEnd ℂ) f) = f := by
    ext n
    simp
  rw [HasLowerLateralBorelSum, eventually_nhdsLT_zero_iff]
  refine eventually_congr (Eventually.of_forall fun θ => ⟨fun h => ?_, hasBorelSumAlong_conj⟩)
  simpa [hf] using hasBorelSumAlong_conj h

/-- The same for the lower lateral sums of the conjugate series. -/
theorem not_hasLowerLateralBorelSum_fence :
    (∃ᶠ θ in 𝓝[<] (0 : ℝ), HasBorelSumAlong (map (starRingEnd ℂ) fence) (-Complex.I) θ
        (-(1 + Complex.exp 1)⁻¹)) ∧
      ∀ s, ¬ HasLowerLateralBorelSum (map (starRingEnd ℂ) fence) (-Complex.I) s := by
  refine ⟨fun h => ?_, fun s hs => ?_⟩
  · refine not_hasUpperLateralBorelSum_fence.1 ((eventually_nhdsLT_zero_iff.mp h).mono ?_)
    refine fun θ hθ hs => hθ ?_
    simpa [← Complex.exp_conj] using hasBorelSumAlong_conj hs
  · refine not_hasUpperLateralBorelSum_fence.2 (conj s) (hasLowerLateralBorelSum_conj.mp ?_)
    simpa using hs

theorem hasFPowerSeriesAt_euler :
    HasFPowerSeriesAt (fun z => (1 + z)⁻¹) (borelSeries euler) 0 := by
  refine hasFPowerSeriesAt_borelSeries_iff.mpr ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
  rw [show 1 + z = 1 - -z by ring]
  refine (hasSum_geometric_of_norm_lt_one (ξ := -z) (by simpa using hz)).congr_fun fun n => ?_
  rw [← coeff_borelTransform_eq, coeff_borelTransform_euler, neg_pow z]

theorem isGevreyOne_euler : IsGevreyOne euler :=
  ⟨1, fun n => by simp [euler]⟩

/-- Euler's divergent series has a Borel sum at `1`. -/
theorem exists_hasBorelSum_euler : ∃ s, HasBorelSum euler 1 s := by
  let w : ℝ → ℂ := fun t => Complex.exp (-(t : ℂ)) * (1 + (t : ℂ))⁻¹
  have hne : ∀ t : ℝ, 0 ≤ t → (1 + (t : ℂ)) ≠ 0 := fun t ht h => by
    have := congrArg Complex.re h
    simp at this; linarith
  have hcont : ContinuousOn w (Set.Ioi 0) := fun t ht =>
    ((by fun_prop : Continuous fun t : ℝ => Complex.exp (-(t : ℂ))).continuousAt.mul
      ((by fun_prop : Continuous fun t : ℝ => (1 + (t : ℂ))).continuousAt.inv₀
        (hne t (le_of_lt ht)))).continuousWithinAt
  have hint : IntegrableOn w (Set.Ioi 0) := by
    refine Integrable.mono' (exp_neg_integrableOn_Ioi 0 one_pos)
      (hcont.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_))
    have ht0 : 0 < t := ht
    rw [norm_mul, norm_inv, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, neg_one_mul]
    refine mul_le_of_le_one_right (Real.exp_nonneg _) (inv_le_one_of_one_le₀ ?_)
    rw [show (1 + (t : ℂ)) = ((1 + t : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  refine ⟨∫ t in Set.Ioi (0 : ℝ), w t, fun z => (1 + z)⁻¹, hasFPowerSeriesAt_euler,
    fun t ht => ?_, ?_⟩
  · simp only [Circle.exp_zero, Circle.coe_one, mul_one]
    exact (analyticAt_const.add analyticAt_id).inv (hne t ht)
  · simpa [w] using intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id

/-- The singularity of the transform at `-1` leaves no sum at `-1`. -/
theorem not_hasBorelSum_euler_neg_one (s : ℂ) : ¬ HasBorelSum euler (-1) s := by
  rintro ⟨g, hg, hga, -⟩
  simp only [Circle.exp_zero, Circle.coe_one, mul_one] at hga
  have hpre := continuation_eq (v := -1) hg hasFPowerSeriesAt_euler (Set.Ico 0 1) isPreconnected_Ico
    (by simp) (fun t ht => hga t ht.1) fun t ht => by
      refine (analyticAt_const.add analyticAt_id).inv fun h => ?_
      have := congrArg Complex.re h
      simp at this; linarith [ht.2]
  have hc : ContinuousAt (fun t : ℝ => g (t * -1) * (1 + (t : ℂ) * -1)) 1 :=
    ((hga 1 zero_le_one).continuousAt.comp (f := fun t : ℝ => (t : ℂ) * -1) (by fun_prop)).mul
      (by fun_prop)
  have h1 : Tendsto (fun t : ℝ => g (t * -1) * (1 + (t : ℂ) * -1)) (𝓝[<] 1) (𝓝 0) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t : ℝ => g (t * -1) * (1 + (t : ℂ) * -1)) (𝓝[<] 1) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
    rw [hpre t ⟨ht.1.le, ht.2⟩, inv_mul_cancel₀]
    intro h
    have := congrArg Complex.re h
    simp at this; linarith [ht.2]
  exact zero_ne_one (tendsto_nhds_unique h1 h2)

/-- At the singular ray of Euler's series both lateral sums exist; the upper one exceeds the
lower one by `2πi / e`. -/
theorem exists_lateralBorelSums_euler_neg_one :
    ∃ s₁ s₂ : ℂ, HasUpperLateralBorelSum euler (-1) s₁ ∧ HasLowerLateralBorelSum euler (-1) s₂ ∧
      s₁ - s₂ = 2 * Real.pi * Complex.I * Complex.exp (-1) := by
  let F : ℂ → ℂ := fun ζ => Complex.exp (-ζ) / (1 - ζ)
  let E : ℂ → ℂ := fun ζ => -dslope (fun z : ℂ => Complex.exp (-z)) 1 ζ
  have hE : Differentiable ℂ E := by
    have h : DifferentiableOn ℂ (dslope (fun z : ℂ => Complex.exp (-z)) 1) Set.univ :=
      (Complex.differentiableOn_dslope (Filter.univ_mem)).mpr
        (Differentiable.differentiableOn (by fun_prop))
    exact (differentiableOn_univ.mp h).neg
  obtain ⟨P, hP⟩ := hE.isExactOn_univ
  have hEF : ∀ ζ : ℂ, ζ ≠ 1 → E ζ + Complex.exp (-1) / (1 - ζ) = F ζ := fun ζ hζ => by
    have h1 : ζ - 1 ≠ 0 := sub_ne_zero.mpr hζ
    have h2 : 1 - ζ ≠ 0 := sub_ne_zero.mpr hζ.symm
    simp only [E, F, dslope_of_ne _ hζ, slope_def_field]
    field_simp
    ring
  let G : ℂ → ℂ := fun ζ => P ζ - Complex.exp (-1) * Complex.log (1 - ζ)
  let H : ℂ → ℂ := fun ζ => P ζ - Complex.exp (-1) * Complex.log (ζ - 1)
  have hG : ∀ ζ : ℂ, 1 - ζ ∈ Complex.slitPlane → HasDerivAt G (F ζ) ζ := fun ζ hζ => by
    refine ((hP ζ trivial).sub
      ((((hasDerivAt_id ζ).const_sub 1).clog hζ).const_mul (Complex.exp (-1)))).congr_deriv ?_
    rw [← hEF ζ (fun h => Complex.slitPlane_ne_zero hζ (by rw [h, sub_self]))]
    simp only [id]; ring
  have hH : ∀ ζ : ℂ, ζ - 1 ∈ Complex.slitPlane → HasDerivAt H (F ζ) ζ := fun ζ hζ => by
    have hne : ζ ≠ 1 := fun h => Complex.slitPlane_ne_zero hζ (by rw [h, sub_self])
    refine ((hP ζ trivial).sub
      ((((hasDerivAt_id ζ).sub_const 1).clog hζ).const_mul (Complex.exp (-1)))).congr_deriv ?_
    rw [← hEF ζ hne, show 1 - ζ = -(ζ - 1) by ring, div_neg, id]; ring
  have hnorm : ∀ ζ : ℂ, 2 ≤ ζ.re → ‖F ζ‖ ≤ Real.exp (-ζ.re) := fun ζ hζ => by
    simp only [F]
    rw [norm_div, Complex.norm_exp, Complex.neg_re]
    refine div_le_self (Real.exp_nonneg _) (le_trans ?_ (Complex.abs_re_le_norm _))
    rw [Complex.sub_re, Complex.one_re, abs_sub_comm, le_abs]
    left; linarith
  have hreal : ∀ R : ℝ, 2 ≤ R → (R : ℂ) - 1 ∈ Complex.slitPlane := fun R hR =>
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  -- the limit of `H` along the positive axis
  have hcont : ContinuousOn (fun t : ℝ => F t) (Set.Ici 2) := fun t ht =>
    (((Complex.continuous_exp.comp Complex.continuous_ofReal.neg).continuousAt).div
      (continuous_const.sub Complex.continuous_ofReal).continuousAt
      (by
        intro h
        have := congrArg Complex.re h
        simp at this
        linarith [Set.mem_Ici.mp ht])).continuousWithinAt
  have hint : IntegrableOn (fun t : ℝ => F t) (Set.Ioi 2) := by
    refine Integrable.mono' (exp_neg_integrableOn_Ioi 2 one_pos)
      ((hcont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_))
    simpa using hnorm t (by simpa using ht.le)
  obtain ⟨L, hL⟩ : ∃ L, Tendsto (fun R : ℝ => H R) atTop (𝓝 L) := by
    refine ⟨(∫ t in Set.Ioi (2 : ℝ), F t) + H (2 : ℝ), ((intervalIntegral_tendsto_integral_Ioi 2
      hint tendsto_id).add_const (H (2 : ℝ))).congr' ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
    rw [id, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => H t)
      (fun t ht => (hH _ (hreal t (Set.uIcc_of_le hR ▸ ht).1)).comp_ofReal)
      ((hcont.mono (by rw [Set.uIcc_of_le hR]; exact Set.Icc_subset_Ici_self)).intervalIntegrable)]
    ring
  -- turning the ray does not change the limit
  have harc : ∀ θ : ℝ, |θ| < Real.pi / 2 →
      Tendsto (fun R : ℝ => H ((R : ℂ) * (Circle.exp θ : ℂ))) atTop (𝓝 L) := by
    intro θ hθ
    set c : ℝ := Real.cos θ with hc
    have hc0 : 0 < c := Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp hθ).1, (abs_lt.mp hθ).2⟩
    have hdiff : Tendsto (fun R : ℝ => H ((R : ℂ) * (Circle.exp θ : ℂ)) - H R) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ((eventually_ge_atTop (2 / c)).mono fun R hR => ?_)
        (show Tendsto (fun R : ℝ => |θ| * (R * Real.exp (-(R * c)))) atTop (𝓝 0) by
          have := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc0).const_mul |θ|
          rw [mul_zero] at this
          refine this.congr fun R => ?_
          rw [Real.rpow_one, neg_mul, mul_comm c])
      have hR2 : 2 ≤ R * c := (div_le_iff₀ hc0).mp hR
      have hR0 : 0 ≤ R := le_trans (by positivity) hR
      have hre : ∀ ψ ∈ Set.uIcc 0 θ, R * c ≤ ((R : ℂ) * (Circle.exp ψ : ℂ)).re := by
        intro ψ hpsi
        rw [Complex.re_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs ψ,
          hc, ← Real.cos_abs θ]
        refine mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg ψ)
          (by linarith [Real.pi_pos]) ?_) hR0
        rcases Set.mem_uIcc.mp hpsi with h | h
        · rw [abs_of_nonneg h.1, abs_of_nonneg (h.1.trans h.2)]; exact h.2
        · rw [abs_of_nonpos h.2, abs_of_nonpos (h.1.trans h.2)]; linarith [h.1]
      have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun ψ : ℝ => H ((R : ℂ) * Complex.exp (ψ * Complex.I)))
        (f' := fun ψ : ℝ => F ((R : ℂ) * Complex.exp (ψ * Complex.I)) *
          ((R : ℂ) * (Complex.exp (ψ * Complex.I) * Complex.I)))
        (s := Set.uIcc 0 θ) (C := R * Real.exp (-(R * c)))
        (fun ψ hpsi => by
          have h1 : HasDerivAt (fun ψ : ℝ => (ψ : ℂ) * Complex.I) Complex.I ψ := by
            simpa using (hasDerivAt_id ψ).ofReal_comp.mul_const Complex.I
          have h2 := h1.cexp.const_mul (R : ℂ)
          have h3 := hre ψ hpsi
          rw [Circle.coe_exp] at h3
          exact ((hH _ (Complex.mem_slitPlane_iff.mpr
            (Or.inl (by rw [Complex.sub_re, Complex.one_re]; linarith)))).comp
              ψ h2).hasDerivWithinAt)
        (fun ψ hpsi => by
          have h3 := hre ψ hpsi
          rw [Circle.coe_exp] at h3
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR0, mul_one, mul_one, mul_comm]
          exact mul_le_mul_of_nonneg_left ((hnorm _ (hR2.trans h3)).trans
            (Real.exp_le_exp.mpr (by linarith))) hR0)
        (convex_uIcc 0 θ) Set.left_mem_uIcc Set.right_mem_uIcc
      simpa [Circle.coe_exp, Real.norm_eq_abs, mul_comm, mul_left_comm, mul_assoc] using key
    simpa using hdiff.add hL
  set A : ℂ := Complex.exp (-1) * (Real.pi * Complex.I) with hA
  have hside : ∀ θ : ℝ, |θ| < Real.pi / 2 → θ ≠ 0 →
      HasBorelSumAlong euler (-1) θ (L + (if 0 < θ then A else -A) - G 0) := by
    intro θ hθ hθ0
    have hsin : Real.sin θ ≠ 0 := fun h => hθ0 <|
      (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [(abs_lt.mp hθ).1, Real.pi_pos])
        (by linarith [(abs_lt.mp hθ).2, Real.pi_pos])).mp h
    have him : ∀ t : ℝ, ((t : ℂ) * (Circle.exp θ : ℂ)).im = t * Real.sin θ := fun t => by
      rw [Complex.im_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    have hslit : ∀ t : ℝ, 1 - (t : ℂ) * (Circle.exp θ : ℂ) ∈ Complex.slitPlane := fun t => by
      rcases eq_or_ne t 0 with rfl | ht
      · simp
      · exact Complex.mem_slitPlane_iff.mpr
          (Or.inr (by rw [Complex.sub_im, him]; simpa using mul_ne_zero ht hsin))
    refine ⟨fun z => (1 + z)⁻¹, hasFPowerSeriesAt_euler, fun t _ => ?_, ?_⟩
    · refine (analyticAt_const.add analyticAt_id).inv ?_
      have := Complex.slitPlane_ne_zero (hslit t)
      simpa [← sub_eq_add_neg] using this
    have hFcont : Continuous fun t : ℝ =>
        (Circle.exp θ : ℂ) * F ((t : ℂ) * (Circle.exp θ : ℂ)) :=
      continuous_const.mul ((by fun_prop :
        Continuous fun t : ℝ => Complex.exp (-((t : ℂ) * (Circle.exp θ : ℂ)))).div
        (by fun_prop) fun t => Complex.slitPlane_ne_zero (hslit t))
    have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => G ((t : ℂ) * (Circle.exp θ : ℂ)))
        ((Circle.exp θ : ℂ) * F ((t : ℂ) * (Circle.exp θ : ℂ))) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * (Circle.exp θ : ℂ)) (Circle.exp θ : ℂ) t := by
        simpa using (hasDerivAt_id t).ofReal_comp.mul_const (Circle.exp θ : ℂ)
      exact ((hG _ (hslit t)).comp t h1).congr_deriv (mul_comm _ _)
    refine ((((harc θ hθ).add_const (if 0 < θ then A else -A)).sub_const (G 0)).congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [intervalIntegral.integral_congr (g := fun t : ℝ =>
      (Circle.exp θ : ℂ) * F ((t : ℂ) * (Circle.exp θ : ℂ)))
      (fun t _ => by simp only [F, mul_neg_one, ← sub_eq_add_neg, div_eq_mul_inv, mul_assoc]),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
        (hFcont.intervalIntegrable 0 R)]
    have hlog : Complex.log (1 - (R : ℂ) * (Circle.exp θ : ℂ)) =
        Complex.log ((R : ℂ) * (Circle.exp θ : ℂ) - 1) -
          (if 0 < θ then (Real.pi : ℂ) * Complex.I else -(Real.pi * Complex.I)) := by
      have hy : ((R : ℂ) * (Circle.exp θ : ℂ) - 1).im = R * Real.sin θ := by
        rw [Complex.sub_im, him]; simp
      rw [show 1 - (R : ℂ) * (Circle.exp θ : ℂ) = -((R : ℂ) * (Circle.exp θ : ℂ) - 1) by ring]
      simp only [Complex.log, norm_neg]
      split_ifs with h
      · have hpos : 0 < Real.sin θ :=
          Real.sin_pos_of_mem_Ioo ⟨h, by linarith [(abs_lt.mp hθ).2, Real.pi_pos]⟩
        rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos (hy ▸ mul_pos hR hpos)]
        push_cast; ring
      · have hneg : Real.sin θ < 0 :=
          Real.sin_neg_of_neg_of_neg_pi_lt (lt_of_le_of_ne (not_lt.mp h) hθ0)
            (by linarith [(abs_lt.mp hθ).1, Real.pi_pos])
        rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg (hy ▸ mul_neg_of_pos_of_neg hR hneg)]
        push_cast; ring
    simp only [G, H, Complex.ofReal_zero, zero_mul, hlog, hA]
    split_ifs <;> ring
  refine ⟨L + A - G 0, L + -A - G 0, ?_, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 2)] with θ hθ
    simpa [hθ.1] using hside θ (by rw [abs_of_pos hθ.1]; exact hθ.2) hθ.1.ne'
  · filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : -(Real.pi / 2) < (0 : ℝ))]
      with θ hθ
    simpa [hθ.2.not_gt] using
      hside θ (by rw [abs_of_neg hθ.2]; linarith [hθ.1]) hθ.2.ne
  · rw [hA]; ring

/-- The two lateral sums differ at a singular ray. -/
theorem lateralBorelSums_euler_neg_one_ne {s₁ s₂ : ℂ}
    (h₁ : HasUpperLateralBorelSum euler (-1) s₁) (h₂ : HasLowerLateralBorelSum euler (-1) s₂) :
    s₁ ≠ s₂ := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_lateralBorelSums_euler_neg_one
  obtain ⟨θ, hθ₁, hθ₂⟩ := (h₁.and ha).exists
  obtain ⟨ψ, hpsi₁, hpsi₂⟩ := (h₂.and hb).exists
  rw [hasBorelSumAlong_unique hθ₁ hθ₂, hasBorelSumAlong_unique hpsi₁ hpsi₂, ← sub_ne_zero, hab]
  simp [Real.pi_ne_zero]

theorem isDiscrete_neg_one : IsDiscrete ({-1} : Set ℂ) :=
  IsDiscrete.of_nhdsWithin fun x hx => by
    rw [Set.mem_singleton_iff.mp hx, nhdsWithin_singleton]

theorem avoids_neg_one {γ : C(I, ℂ)} (h0 : γ 0 = 0)
    (h : ∀ t, t ≠ 0 → γ t ∉ ({-1} : Set ℂ)) (t : I) : 1 + γ t ≠ 0 := by
  intro hc
  rcases eq_or_ne t 0 with rfl | ht
  · simp [h0] at hc
  · exact h t ht (Set.mem_singleton_iff.mpr (by linear_combination hc))

theorem isResurgent_euler : IsResurgent euler :=
  ⟨(isGevreyOne_iff_radius_pos _).mp isGevreyOne_euler, {-1}, isClosed_singleton,
    isDiscrete_neg_one, fun γ h0 hγ =>
      ⟨fun _ z => (1 + z)⁻¹, by rw [h0]; exact hasFPowerSeriesAt_euler,
        fun t => (analyticAt_const.add analyticAt_id).inv (avoids_neg_one h0 hγ t),
        fun _ => Eventually.of_forall fun _ => EventuallyEq.rfl⟩⟩

theorem isResurgent_eulerLog : IsResurgent eulerLog := by
  refine ⟨(isGevreyOne_iff_radius_pos _).mp ⟨1, fun n => ?_⟩, {-1}, isClosed_singleton,
    isDiscrete_neg_one, fun γ h0 hγ => ?_⟩
  · rw [eulerLog, coeff_mk]
    split_ifs with h
    · simp [h]
    · simpa using (Nat.cast_le (α := ℝ)).mpr (Nat.factorial_le (Nat.sub_le n 1))
  have hne := avoids_neg_one h0 hγ
  let δ : C(I, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨1 + γ t, hne t⟩, by fun_prop⟩
  have hδ : δ 0 = ⟨Complex.exp 0, Complex.exp_ne_zero 0⟩ := Subtype.ext (by simp [δ, h0])
  let L := Complex.isCoveringMap_exp.liftPath δ 0 hδ
  have hL : ∀ t, Complex.exp (L t) = 1 + γ t := fun t =>
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftPath_lifts δ 0 hδ) t)
  have hL0 : L 0 = 0 := Complex.isCoveringMap_exp.liftPath_zero δ 0 hδ
  refine ⟨Complex.logAlong γ L, ?_, Complex.analyticAt_logAlong hL,
    Complex.logAlong_eventuallyEq hL⟩
  rw [h0]
  refine hasFPowerSeriesAt_borelSeries_iff.mpr ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
  simp only [Complex.logAlong, hL0, h0, add_zero, div_one, zero_add]
  refine (Complex.hasSum_taylorSeries_log (by simpa using hz)).congr_fun fun n => ?_
  rw [eulerLog, coeff_mk]
  rcases n with - | n
  · simp
  · rw [if_neg n.succ_ne_zero, Nat.factorial_succ, Nat.succ_sub_one, Nat.cast_mul]
    field_simp [natCast_factorial_ne_zero n]

theorem not_isGevreyOne_factorial_sq : ¬ IsGevreyOne (mk fun n => (n ! : ℂ) ^ 2) := by
  rintro ⟨C, hC⟩
  have hb : ∀ n : ℕ, (n ! : ℝ) ≤ C ^ (n + 1) := fun n => by
    have h := hC n
    rw [coeff_mk, norm_pow, Complex.norm_natCast, sq] at h
    exact le_of_mul_le_mul_right h (by exact_mod_cast n.factorial_pos)
  obtain ⟨n, hn⟩ := (((FloorSemiring.tendsto_pow_div_factorial_atTop C).const_mul C).eventually
    (eventually_lt_nhds (show C * 0 < 1 by norm_num))).exists
  rw [← mul_div_assoc, div_lt_one (by exact_mod_cast n.factorial_pos), ← pow_succ'] at hn
  linarith [hb n]

/-- The transform of `∑ (n!)² τⁿ` converges to no holomorphic function near `0`. -/
theorem not_exists_analyticAt_factorial_sq : ¬ ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ z in 𝓝 0,
    HasSum (fun n => coeff n (borelTransform (mk fun n => (n ! : ℂ) ^ 2)) * z ^ n) (g z) := fun h =>
  not_isGevreyOne_factorial_sq ((isGevreyOne_iff_exists_analyticAt _).mpr h)

theorem not_isResurgent_factorial_sq : ¬ IsResurgent (mk fun n => (n ! : ℂ) ^ 2) := fun h =>
  not_isGevreyOne_factorial_sq ((isGevreyOne_iff_radius_pos _).mpr h.1)

/-- A continuation along a path agrees, before the end, with a function analytic there. -/
theorem continuation_eq_before_one {f : PowerSeries ℂ} {γ : C(I, ℂ)} (h0 : γ 0 = 0) {h : ℂ → ℂ}
    (hh : HasFPowerSeriesAt h (borelSeries f) 0) (hha : ∀ t : I, t < 1 → AnalyticAt ℂ h (γ t))
    {g : I → ℂ → ℂ} (hg : HasFPowerSeriesAt (g 0) (borelSeries f) (γ 0))
    (hga : ∀ t, AnalyticAt ℂ (g t) (γ t))
    (hgc : ∀ t, ∀ᶠ s in 𝓝 t, g s =ᶠ[𝓝 (γ s)] g t) :
    ∀ t : I, t < 1 → g t =ᶠ[𝓝 (γ t)] h := by
  have : PreconnectedSpace (Set.Iio (1 : I)) :=
    Subtype.preconnectedSpace isPreconnected_Iio
  let P : Set.Iio (1 : I) → Prop := fun t => g t =ᶠ[𝓝 (γ t)] h
  have hloc : IsLocallyConstant P := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    obtain ⟨r, hr, hball⟩ := (hga t).exists_ball_analyticOnNhd
    obtain ⟨r', hr', hball'⟩ := (hha t t.2).exists_ball_analyticOnNhd
    have hv : Continuous fun s : Set.Iio (1 : I) => γ s := γ.continuous.comp continuous_subtype_val
    have e1 : ∀ᶠ s : Set.Iio (1 : I) in 𝓝 t, g s =ᶠ[𝓝 (γ s)] g t :=
      (continuous_subtype_val.tendsto t).eventually (hgc t)
    have e2 : ∀ᶠ s : Set.Iio (1 : I) in 𝓝 t, γ s ∈ Metric.ball (γ t) (min r r') :=
      (hv.tendsto t).eventually_mem (Metric.ball_mem_nhds _ (lt_min hr hr'))
    filter_upwards [e1, e2] with s hs1 hs2
    have hU := fun z (hz : z ∈ Metric.ball (γ (t : I)) (min r r')) =>
      And.intro (hball z (Metric.ball_subset_ball (min_le_left _ _) hz))
        (hball' z (Metric.ball_subset_ball (min_le_right _ _) hz))
    have key : ∀ x ∈ Metric.ball (γ (t : I)) (min r r'), g t =ᶠ[𝓝 x] h →
        ∀ y ∈ Metric.ball (γ (t : I)) (min r r'), g t =ᶠ[𝓝 y] h := fun x hx he y hy =>
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy)
        (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z hz => (hU z hz).1)
          (fun z hz => (hU z hz).2) (convex_ball _ _).isPreconnected hx he)
    refine propext ⟨fun hP => ?_, fun hP => ?_⟩
    · exact key _ hs2 (hs1.symm.trans hP) _ (Metric.mem_ball_self (lt_min hr hr'))
    · exact hs1.trans (key _ (Metric.mem_ball_self (lt_min hr hr')) hP _ hs2)
  have hzero : P ⟨0, Set.mem_Iio.mpr zero_lt_one⟩ := by
    show g 0 =ᶠ[𝓝 (γ 0)] h
    rw [h0] at hg ⊢
    filter_upwards [hasFPowerSeriesAt_borelSeries_iff.mp hg,
      hasFPowerSeriesAt_borelSeries_iff.mp hh] with z hz hz'
    exact hz.unique hz'
  intro t ht
  exact Eq.mp (hloc.apply_eq_of_preconnectedSpace ⟨0, Set.mem_Iio.mpr zero_lt_one⟩ ⟨t, ht⟩) hzero

/-- The sum `∑ₖ z^(2^k)`. -/
noncomputable def lacunarySum (z : ℂ) : ℂ := ∑' k : ℕ, z ^ (2 ^ k)

theorem hasSum_lacunary {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => coeff n lacunary / (n ! : ℂ) * z ^ n) (lacunarySum z) := by
  have hinj : Function.Injective fun k : ℕ => 2 ^ k := Nat.pow_right_injective le_rfl
  have hs : Summable fun k : ℕ => z ^ (2 ^ k) :=
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).comp_injective hinj).of_norm_bounded
      fun k => by simp
  refine (hinj.hasSum_iff fun n hn => ?_).mp (hs.hasSum.congr_fun fun k => ?_)
  · rw [lacunary, coeff_mk, if_neg hn]; simp
  · simp only [Function.comp, lacunary, coeff_mk, Set.mem_range, exists_apply_eq_apply, if_true,
      div_self (natCast_factorial_ne_zero _), one_mul]

theorem isGevreyOne_lacunary : IsGevreyOne lacunary :=
  ⟨1, fun n => by rw [lacunary, coeff_mk]; split_ifs <;> simp⟩

theorem analyticAt_lacunarySum {z : ℂ} (hz : ‖z‖ < 1) : AnalyticAt ℂ lacunarySum z := by
  set p := borelSeries lacunary with hp
  have hrad : (1 : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_bound (r := 1) 1 fun n => ?_
    rw [hp, borelSeries, FormalMultilinearSeries.ofScalars_norm, coeff_borelTransform_eq, lacunary,
      coeff_mk]
    split_ifs <;> simp [div_self_le_one]
  have hpos : 0 < p.radius := zero_lt_one.trans_le hrad
  have hon := p.hasFPowerSeriesOnBall hpos
  have hmem : z ∈ Metric.eball (0 : ℂ) p.radius := by
    refine lt_of_lt_of_le ?_ hrad
    simpa [edist_zero_right, ← ofReal_norm] using hz
  refine (hon.analyticAt_of_mem hmem).congr ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : ℂ) 1 by simpa using hz)]
    with w hw
  have hw' : ‖w‖ < 1 := by simpa using hw
  rw [FormalMultilinearSeries.sum]
  refine Eq.trans (tsum_congr fun n => ?_) (hasSum_lacunary hw').tsum_eq
  rw [hp, borelSeries, FormalMultilinearSeries.ofScalars_apply_eq, coeff_borelTransform_eq,
    smul_eq_mul]

theorem hasFPowerSeriesAt_lacunarySum :
    HasFPowerSeriesAt lacunarySum (borelSeries lacunary) 0 :=
  hasFPowerSeriesAt_borelSeries_iff.mpr <| by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
    exact hasSum_lacunary (by simpa using hz)

/-- A series whose transform has the unit circle as natural boundary is not resurgent. -/
theorem not_isResurgent_lacunary : ¬ IsResurgent lacunary := by
  rintro ⟨-, Ω, hcl, hdis, hcont⟩
  have hfin : (Ω ∩ Metric.closedBall (0 : ℂ) 1).Finite :=
    ((isCompact_closedBall (0 : ℂ) 1).inter_left hcl).finite (hdis.mono Set.inter_subset_left)
  let root : ℕ → ℂ := fun m => Complex.exp (2 * Real.pi * Complex.I / (2 ^ m : ℕ))
  have hroot : ∀ m, IsPrimitiveRoot (root m) (2 ^ m) := fun m =>
    Complex.isPrimitiveRoot_exp _ (by positivity)
  have hinj : Function.Injective root := fun a b hab =>
    Nat.pow_right_injective le_rfl ((hroot a).unique (hab ▸ hroot b))
  obtain ⟨p, ⟨m, rfl⟩, hp⟩ := (Set.infinite_range_of_injective hinj).exists_notMem_finite
    (hfin.image fun w => w / (‖w‖ : ℂ))
  set p := root m with hpdef
  have hpn : ‖p‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (hroot m).pow_eq_one (by positivity)
  let γ : C(I, ℂ) := ⟨fun s => ((s : ℝ) : ℂ) * p, by fun_prop⟩
  have h0 : γ 0 = 0 := by simp [γ]
  have hav : ∀ t, t ≠ 0 → γ t ∉ Ω := fun t ht hmem => by
    have hpos : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 (fun h => ht (Subtype.ext h.symm))
    refine hp ⟨γ t, ⟨hmem, ?_⟩, ?_⟩
    · simpa [γ, hpn, abs_of_pos hpos] using t.2.2
    · simp [γ, hpn, abs_of_pos hpos, hpos.ne']
  obtain ⟨g, hg, hga, hgc⟩ := hcont γ h0 hav
  have hlt : ∀ t : I, t < 1 → ‖γ t‖ < 1 := fun t ht => by
    simpa [γ, hpn, abs_of_nonneg t.2.1] using (show (t : ℝ) < 1 from ht)
  have heq := continuation_eq_before_one h0 hasFPowerSeriesAt_lacunarySum
    (fun t ht => analyticAt_lacunarySum (hlt t ht)) hg hga hgc
  have : (𝓝[<] (1 : I)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, Set.mem_Iio.mpr zero_lt_one⟩
  have hval : Tendsto (fun t : I => (lacunarySum (γ t)).re) (𝓝[<] 1) (𝓝 (g 1 (γ 1)).re) := by
    refine (Complex.continuous_re.tendsto _).comp (((hga 1).continuousAt.tendsto.comp
      (γ.continuous.tendsto 1)).mono_left nhdsWithin_le_nhds |>.congr' ?_)
    filter_upwards [nhdsWithin_le_nhds (hgc 1), self_mem_nhdsWithin] with t h1 h2
    exact (h1.symm.trans (heq t h2)).eq_of_nhds
  obtain ⟨M, hM⟩ := exists_nat_gt ((g 1 (γ 1)).re + m)
  have hcont' : Tendsto (fun t : I => ∑ k ∈ Finset.range M, (t : ℝ) ^ 2 ^ (k + m) - m)
      (𝓝[<] 1) (𝓝 ((M : ℝ) - m)) := by
    have : Continuous fun t : I => ∑ k ∈ Finset.range M, (t : ℝ) ^ 2 ^ (k + m) - m := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  have hle : ((M : ℝ) - m) ≤ (g 1 (γ 1)).re := by
    refine le_of_tendsto_of_tendsto hcont' hval ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hz := hlt t ht
    have hs : HasSum (fun k : ℕ => (γ t ^ 2 ^ k).re) (lacunarySum (γ t)).re := by
      have hS : Summable fun k : ℕ => γ t ^ 2 ^ k :=
        ((summable_geometric_of_lt_one (norm_nonneg (γ t)) hz).comp_injective
          (Nat.pow_right_injective le_rfl)).of_norm_bounded fun k => by simp
      exact Complex.hasSum_re hS.hasSum
    have htail : ∀ k, (γ t ^ 2 ^ (k + m)).re = (t : ℝ) ^ 2 ^ (k + m) := fun k => by
      have h1 : p ^ 2 ^ (k + m) = 1 := by
        rw [add_comm, pow_add, pow_mul, (hroot m).pow_eq_one, one_pow]
      simp only [γ, ContinuousMap.coe_mk, mul_pow, h1, mul_one, ← Complex.ofReal_pow,
        Complex.ofReal_re]
    have hge := sum_le_hasSum (Finset.range M)
      (fun k _ => by rw [htail]; exact pow_nonneg t.2.1 _) ((hasSum_nat_add_iff' m).mpr hs)
    simp only [htail] at hge
    have hhead : -(m : ℝ) ≤ ∑ k ∈ Finset.range m, (γ t ^ 2 ^ k).re := by
      have : ∀ k ∈ Finset.range m, (-1 : ℝ) ≤ (γ t ^ 2 ^ k).re := fun k _ => by
        have h1 := (abs_le.mp (Complex.abs_re_le_norm (γ t ^ 2 ^ k))).1
        have h2 : ‖γ t ^ 2 ^ k‖ ≤ 1 := by
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz.le
        linarith
      simpa using Finset.sum_le_sum this
    linarith
  linarith

/-- The series with Borel transform `1 / (1 + e^ζ)`. -/
noncomputable def tower : PowerSeries ℂ :=
  mk fun n => iteratedDeriv n (fun z : ℂ => (1 + Complex.exp z)⁻¹) 0

theorem one_add_exp_zero_ne_zero : (1 : ℂ) + Complex.exp 0 ≠ 0 := by
  norm_num [Complex.exp_zero]

theorem analyticAt_towerTransform {z : ℂ} (h : 1 + Complex.exp z ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ => (1 + Complex.exp z)⁻¹) z :=
  (analyticAt_const.add analyticAt_cexp).inv h

theorem hasFPowerSeriesAt_tower :
    HasFPowerSeriesAt (fun z : ℂ => (1 + Complex.exp z)⁻¹) (borelSeries tower) 0 := by
  have h : borelSeries tower = FormalMultilinearSeries.ofScalars ℂ
      fun n => iteratedDeriv n (fun z : ℂ => (1 + Complex.exp z)⁻¹) 0 / (n ! : ℂ) := by
    unfold borelSeries
    congr 1
    funext n
    rw [coeff_borelTransform_eq, tower, coeff_mk]
  exact h ▸ (analyticAt_towerTransform one_add_exp_zero_ne_zero).hasFPowerSeriesAt

/-- A series whose transform has an infinite tower of poles, at `(2k + 1) π i`, is resurgent. -/
theorem isResurgent_tower : IsResurgent tower := by
  refine ⟨hasFPowerSeriesAt_tower.radius_pos, {z | 1 + Complex.exp z = 0},
    isClosed_eq (by fun_prop) continuous_const, ?_, fun γ h0 hγ => ?_⟩
  · refine IsDiscrete.of_nhdsWithin fun x hx => le_pure_iff.mpr ?_
    refine mem_nhdsWithin.mpr ⟨Metric.ball x 1, Metric.isOpen_ball, Metric.mem_ball_self one_pos,
      ?_⟩
    rintro y ⟨hy, hy'⟩
    have e : Complex.exp y = Complex.exp x := by
      have h1 : 1 + Complex.exp x = 0 := hx
      have h2 : 1 + Complex.exp y = 0 := hy'
      linear_combination h2 - h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
    rcases eq_or_ne n 0 with rfl | hn0
    · simpa using hn
    · exfalso
      rw [Metric.mem_ball, dist_eq_norm, hn, add_sub_cancel_left] at hy
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      simp [abs_of_pos Real.pi_pos, Complex.norm_intCast] at hy
      nlinarith [Real.pi_gt_three]
  · have hne : ∀ t, 1 + Complex.exp (γ t) ≠ 0 := by
      intro t
      rcases eq_or_ne t 0 with rfl | ht
      · rw [h0]; exact one_add_exp_zero_ne_zero
      · exact hγ t ht
    exact ⟨fun _ z => (1 + Complex.exp z)⁻¹, by rw [h0]; exact hasFPowerSeriesAt_tower,
      fun t => analyticAt_towerTransform (hne t),
      fun _ => Eventually.of_forall fun _ => EventuallyEq.rfl⟩

/-- No finite set of singular points serves the tower of poles. -/
theorem infinite_of_continuesAlong_tower {Ω : Set ℂ}
    (hΩ : ∀ γ : C(I, ℂ), γ 0 = 0 → (∀ t, t ≠ 0 → γ t ∉ Ω) → ContinuesAlong (borelSeries tower) γ) :
    Ω.Infinite := by
  intro hfin
  have hinj : Function.Injective fun k : ℕ => ((2 * k + 1) * Real.pi : ℝ) * Complex.I := by
    intro a b hab
    have h := congrArg Complex.im hab
    simp [Real.pi_ne_zero] at h
    exact h
  obtain ⟨p, ⟨k, rfl⟩, hp⟩ := (Set.infinite_range_of_injective hinj).exists_notMem_finite hfin
  set c : ℝ := (2 * k + 1) * Real.pi with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨a, -, ha⟩ := (Set.Ioi_infinite (0 : ℝ)).exists_notMem_finite
    ((hfin.image fun w : ℂ => w.re / (w.im / c * (1 - w.im / c))).insert 0)
  rw [Set.mem_insert_iff, not_or] at ha
  let γ : C(I, ℂ) :=
    ⟨fun s => ((a * ((s : ℝ) * (1 - s)) : ℝ) : ℂ) + ((c * s : ℝ) : ℂ) * Complex.I, by fun_prop⟩
  have hre : ∀ t : I, (γ t).re = a * ((t : ℝ) * (1 - t)) := fun t => by simp [γ]
  have him : ∀ t : I, (γ t).im = c * t := fun t => by simp [γ]
  have h0 : γ 0 = 0 := by simp [γ]
  have h1 : γ 1 = (c : ℂ) * Complex.I := by simp [γ]
  have hint : ∀ t : I, t ≠ 0 → t ≠ 1 → (t : ℝ) * (1 - t) ≠ 0 := fun t ht ht' =>
    mul_ne_zero (fun h => ht (Subtype.ext h)) fun h =>
      ht' (Subtype.ext (show (t : ℝ) = 1 by linarith))
  have hav : ∀ t, t ≠ 0 → γ t ∉ Ω := fun t ht hmem => by
    rcases eq_or_ne t 1 with rfl | ht'
    · exact hp (by simpa [h1, hc] using hmem)
    · refine ha.2 ⟨γ t, hmem, ?_⟩
      simp only [hre, him, mul_div_cancel_left₀ _ hc0.ne']
      field_simp [hint t ht ht']
      rw [mul_assoc, mul_div_assoc, div_self (hint t ht ht'), mul_one]
  obtain ⟨g, hg, hga, hgc⟩ := hΩ γ h0 hav
  have hne : ∀ t : I, t < 1 → 1 + Complex.exp (γ t) ≠ 0 := by
    intro t ht h
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [h0] at h; exact one_add_exp_zero_ne_zero h
    · have e : Complex.exp (γ t) = Complex.exp (Real.pi * Complex.I) := by
        rw [Complex.exp_pi_mul_I]; linear_combination h
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
      have h2 := congrArg Complex.re hn
      rw [hre] at h2
      simp [ha.1, hint t ht0 ht.ne] at h2
  have heq := continuation_eq_before_one h0 hasFPowerSeriesAt_tower
    (fun t ht => analyticAt_towerTransform (hne t ht)) hg hga hgc
  have : (𝓝[<] (1 : I)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, Set.mem_Iio.mpr zero_lt_one⟩
  have hlim : Tendsto (fun t : I => (1 + Complex.exp (γ t)) * g 1 (γ t)) (𝓝[<] 1)
      (𝓝 ((1 + Complex.exp (γ 1)) * g 1 (γ 1))) :=
    (((continuousAt_const.add Complex.continuous_exp.continuousAt).mul
      (hga 1).continuousAt).comp γ.continuous.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have hone : ∀ᶠ t : I in 𝓝[<] 1, (1 + Complex.exp (γ t)) * g 1 (γ t) = 1 := by
    filter_upwards [nhdsWithin_le_nhds (hgc 1), self_mem_nhdsWithin] with t h2 h3
    rw [(h2.symm.trans (heq t h3)).eq_of_nhds]
    exact mul_inv_cancel₀ (hne t h3)
  have h2 : (1 + Complex.exp (γ 1)) * g 1 (γ 1) = 1 :=
    tendsto_nhds_unique hlim (tendsto_nhds_of_eventually_eq hone)
  have h3 : 1 + Complex.exp (γ 1) = 0 := by
    rw [h1, hc]
    have : Complex.exp (((((2 * k + 1 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
      push_cast
      rw [show (2 * (k : ℂ) + 1) * Real.pi * Complex.I =
        k * (2 * Real.pi * Complex.I) + Real.pi * Complex.I by ring, Complex.exp_add,
        Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]
    push_cast at this ⊢
    rw [this]; ring
  rw [h3, zero_mul] at h2
  exact zero_ne_one h2

/-- The series with Borel transform `1 / (1 + e^(1 / (1 - ζ)))`. -/
noncomputable def cluster : PowerSeries ℂ :=
  mk fun n => iteratedDeriv n (fun z : ℂ => (1 + Complex.exp (1 - z)⁻¹)⁻¹) 0

theorem analyticAt_clusterTransform {z : ℂ} (hz : z ≠ 1) (h : 1 + Complex.exp (1 - z)⁻¹ ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ => (1 + Complex.exp (1 - z)⁻¹)⁻¹) z :=
  (analyticAt_const.add (((analyticAt_const.sub analyticAt_id).inv
    (sub_ne_zero.mpr hz.symm)).cexp)).inv h

theorem one_add_exp_ne_zero_of_re_lt_one {z : ℂ} (hz : z.re < 1) :
    1 + Complex.exp (1 - z)⁻¹ ≠ 0 := fun h => by
  have h1 : 0 < (1 - z).re := by simpa using hz
  have h2 : 0 < ((1 - z)⁻¹).re := by
    rw [Complex.inv_re]
    exact div_pos h1 (Complex.normSq_pos.mpr fun h0 => by simp [h0] at h1)
  have h3 := congrArg norm (eq_neg_of_add_eq_zero_right h)
  rw [norm_neg, norm_one, Complex.norm_exp] at h3
  exact h2.ne' (Real.exp_eq_one_iff _ |>.mp h3)

theorem hasFPowerSeriesAt_cluster :
    HasFPowerSeriesAt (fun z : ℂ => (1 + Complex.exp (1 - z)⁻¹)⁻¹) (borelSeries cluster) 0 := by
  have h : borelSeries cluster = FormalMultilinearSeries.ofScalars ℂ
      fun n => iteratedDeriv n (fun z : ℂ => (1 + Complex.exp (1 - z)⁻¹)⁻¹) 0 / (n ! : ℂ) := by
    unfold borelSeries
    congr 1
    funext n
    rw [coeff_borelTransform_eq, cluster, coeff_mk]
  exact h ▸ (analyticAt_clusterTransform zero_ne_one
    (one_add_exp_ne_zero_of_re_lt_one (by simp))).hasFPowerSeriesAt

/-- A countable set of singular points of that transform contains its poles
`1 + i / ((2k + 1) π)`. -/
theorem mem_of_continuesAlong_cluster {Ω : Set ℂ} (hc : Ω.Countable)
    (hΩ : ∀ γ : C(I, ℂ), γ 0 = 0 → (∀ t, t ≠ 0 → γ t ∉ Ω) →
      ContinuesAlong (borelSeries cluster) γ) (k : ℕ) :
    1 + (((2 * k + 1) * Real.pi)⁻¹ : ℝ) * Complex.I ∈ Ω := by
  by_contra hp
  set c : ℝ := ((2 * k + 1) * Real.pi)⁻¹ with hcdef
  have hc0 : 0 < c := by positivity
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a ∉ (fun w : ℂ => (w.im - c * w.re) / (w.re * (1 - w.re))) '' Ω := by
    by_contra! h
    exact Cardinal.not_countable_real ((hc.image _).mono fun a _ => h a)
  let γ : C(I, ℂ) :=
    ⟨fun s => ((s : ℝ) : ℂ) + ((c * s + a * ((s : ℝ) * (1 - s)) : ℝ) : ℂ) * Complex.I, by fun_prop⟩
  have hre : ∀ t : I, (γ t).re = t := fun t => by simp [γ]
  have him : ∀ t : I, (γ t).im = c * t + a * ((t : ℝ) * (1 - t)) := fun t => by simp [γ]
  have h0 : γ 0 = 0 := by simp [γ]
  have h1 : γ 1 = 1 + (c : ℂ) * Complex.I := by simp [γ]
  have hav : ∀ t, t ≠ 0 → γ t ∉ Ω := fun t ht hmem => by
    rcases eq_or_ne t 1 with rfl | ht'
    · exact hp (h1 ▸ hmem)
    · refine ha ⟨γ t, hmem, ?_⟩
      have hint : (t : ℝ) * (1 - t) ≠ 0 := mul_ne_zero (fun h => ht (Subtype.ext h))
        fun h => ht' (Subtype.ext (show (t : ℝ) = 1 by linarith))
      simp only [hre, him, add_sub_cancel_left, mul_div_cancel_right₀ _ hint]
  obtain ⟨g, hg, hga, hgc⟩ := hΩ γ h0 hav
  have hlt : ∀ t : I, t < 1 → (γ t).re < 1 := fun t ht => (hre t).trans_lt ht
  have heq := continuation_eq_before_one h0 hasFPowerSeriesAt_cluster
    (fun t ht => analyticAt_clusterTransform (fun h => by simpa [h] using hlt t ht)
      (one_add_exp_ne_zero_of_re_lt_one (hlt t ht))) hg hga hgc
  have hne1 : 1 - γ 1 ≠ 0 := by simp [h1, hc0.ne']
  have : (𝓝[<] (1 : I)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, Set.mem_Iio.mpr zero_lt_one⟩
  have hlim : Tendsto (fun t : I => (1 + Complex.exp (1 - γ t)⁻¹) * g 1 (γ t)) (𝓝[<] 1)
      (𝓝 ((1 + Complex.exp (1 - γ 1)⁻¹) * g 1 (γ 1))) := by
    have hcont : ContinuousAt (fun z : ℂ => (1 + Complex.exp (1 - z)⁻¹) * g 1 z) (γ 1) :=
      (continuousAt_const.add (((continuousAt_const.sub continuousAt_id).inv₀ hne1).cexp)).mul
        (hga 1).continuousAt
    exact (hcont.comp γ.continuous.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have hone : ∀ᶠ t : I in 𝓝[<] 1, (1 + Complex.exp (1 - γ t)⁻¹) * g 1 (γ t) = 1 := by
    filter_upwards [nhdsWithin_le_nhds (hgc 1), self_mem_nhdsWithin] with t h2 h3
    rw [(h2.symm.trans (heq t h3)).eq_of_nhds]
    exact mul_inv_cancel₀ (one_add_exp_ne_zero_of_re_lt_one (hlt t h3))
  have h2 : (1 + Complex.exp (1 - γ 1)⁻¹) * g 1 (γ 1) = 1 :=
    tendsto_nhds_unique hlim (tendsto_nhds_of_eventually_eq hone)
  have h3 : 1 + Complex.exp (1 - γ 1)⁻¹ = 0 := by
    have e : (1 - γ 1)⁻¹ = k * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
      rw [h1, hcdef]
      push_cast
      have hk : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (2 * k).succ_ne_zero
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      rw [sub_add_cancel_left, ← neg_inv, mul_inv, inv_inv, Complex.inv_I]
      ring
    rw [e, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul,
      add_neg_cancel]
  rw [h3, zero_mul] at h2
  exact zero_ne_one h2

theorem finite_inter_closedBall {Ω : Set ℂ} (hcl : IsClosed Ω) (hdis : IsDiscrete Ω) (r : ℝ) :
    (Ω ∩ Metric.closedBall (0 : ℂ) r).Finite :=
  ((isCompact_closedBall (0 : ℂ) r).inter_left hcl).finite (hdis.mono Set.inter_subset_left)

theorem countable_of_isClosed {Ω : Set ℂ} (hcl : IsClosed Ω) (hdis : IsDiscrete Ω) :
    Ω.Countable := by
  refine (Set.countable_iUnion fun n : ℕ =>
    (finite_inter_closedBall hcl hdis n).countable).mono fun z hz => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
  exact Set.mem_iUnion.mpr ⟨n, hz, by simpa using hn⟩

/-- A series whose transform has poles that accumulate at a point is not resurgent: its singular
points are countable and form a closed set, but not a discrete one. -/
theorem not_isResurgent_cluster : ¬ IsResurgent cluster := by
  rintro ⟨-, Ω, hcl, hdis, hcont⟩
  have hfin := finite_inter_closedBall hcl hdis
  have hcount := countable_of_isClosed hcl hdis
  refine (Set.infinite_range_of_injective (f := fun k : ℕ =>
    1 + (((2 * k + 1) * Real.pi)⁻¹ : ℝ) * Complex.I) fun a b hab => ?_) ((hfin 2).subset ?_)
  · have h := congrArg Complex.im hab
    simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, add_right_inj,
      inv_inj, mul_eq_mul_right_iff, Real.pi_ne_zero, or_false] at h
    exact_mod_cast (by linarith : (a : ℝ) = b)
  · rintro _ ⟨k, rfl⟩
    refine ⟨mem_of_continuesAlong_cluster hcount hcont k, ?_⟩
    have h1 : ((2 * (k : ℝ) + 1) * Real.pi)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    have h2 := norm_add_le (1 : ℂ) ((((2 * (k : ℝ) + 1) * Real.pi)⁻¹ : ℝ) * Complex.I)
    rw [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at h2
    rw [mem_closedBall_zero_iff]
    linarith

/-- The series with Borel transform `1 / (1 + ζ log (1 + ζ))`. -/
noncomputable def spiral : PowerSeries ℂ :=
  mk fun n => iteratedDeriv n (fun z : ℂ => (1 + z * Complex.log (1 + z))⁻¹) 0

theorem hasFPowerSeriesAt_spiral :
    HasFPowerSeriesAt (fun z : ℂ => (1 + z * Complex.log (1 + z))⁻¹) (borelSeries spiral) 0 := by
  have h : borelSeries spiral = FormalMultilinearSeries.ofScalars ℂ
      fun n => iteratedDeriv n (fun z : ℂ => (1 + z * Complex.log (1 + z))⁻¹) 0 / (n ! : ℂ) := by
    unfold borelSeries
    congr 1
    funext n
    rw [coeff_borelTransform_eq, spiral, coeff_mk]
  refine h ▸ AnalyticAt.hasFPowerSeriesAt ((analyticAt_const.add (analyticAt_id.mul
    ((analyticAt_const.add analyticAt_id).clog ?_))).inv ?_) <;> simp

/-- A countable set of singular points of that transform contains the poles on all its sheets. -/
theorem mem_of_continuesAlong_spiral {Ω : Set ℂ} (hc : Ω.Countable)
    (hΩ : ∀ γ : C(I, ℂ), γ 0 = 0 → (∀ t, t ≠ 0 → γ t ∉ Ω) →
      ContinuesAlong (borelSeries spiral) γ) {w : ℂ} (hw : w ≠ 0)
    (h : Complex.exp (-w⁻¹) = 1 + w) : w ∈ Ω := by
  by_contra hp
  have hb : -w⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hw)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a ∉ (fun l : ℂ => (l / -w⁻¹).im / ((l / -w⁻¹).re *
      (1 - (l / -w⁻¹).re))) '' {l | Complex.exp l - 1 ∈ Ω} := by
    by_contra! h
    exact Cardinal.not_countable_real ((((hc.preimage_of_injOn (f := fun z : ℂ => z - 1)
      sub_left_injective.injOn).preimage_cexp).image _).mono fun a _ => h a)
  let L : C(I, ℂ) := ⟨fun s => (((s : ℝ) : ℂ) + ((a * ((s : ℝ) * (1 - s)) : ℝ) : ℂ) * Complex.I) *
    -w⁻¹, by fun_prop⟩
  let γ : C(I, ℂ) := ⟨fun s => Complex.exp (L s) - 1, by fun_prop⟩
  have hL0 : L 0 = 0 := by simp [L]
  have hL1 : L 1 = -w⁻¹ := by simp [L]
  have hL : ∀ t, Complex.exp (L t) = 1 + γ t := fun t => (add_sub_cancel _ _).symm
  have h0 : γ 0 = 0 := by simp [γ, hL0]
  have h1 : γ 1 = w := by simp [γ, hL1, h]
  have hav : ∀ t, t ≠ 0 → γ t ∉ Ω := fun t ht hmem => by
    rcases eq_or_ne t 1 with rfl | ht'
    · exact hp (h1 ▸ hmem)
    · refine ha ⟨L t, hmem, ?_⟩
      have hint : (t : ℝ) * (1 - t) ≠ 0 := mul_ne_zero (fun h => ht (Subtype.ext h))
        fun h => ht' (Subtype.ext (show (t : ℝ) = 1 by linarith))
      have e : L t / -w⁻¹ = ((t : ℝ) : ℂ) + ((a * ((t : ℝ) * (1 - t)) : ℝ) : ℂ) * Complex.I :=
        mul_div_cancel_right₀ _ hb
      have hre : (L t / -w⁻¹).re = t := by simp [e]
      have him : (L t / -w⁻¹).im = a * ((t : ℝ) * (1 - t)) := by simp [e]
      simp only [hre, him, mul_div_cancel_right₀ _ hint]
  obtain ⟨g, hg, hga, hgc⟩ := hΩ γ h0 hav
  have key := Complex.continuation_unique (γ := γ)
    (g := fun t z => g t z * (1 + z * Complex.logAlong γ L t z)) (h := fun _ _ => 1)
    (fun t => (hga t).mul (analyticAt_const.add (analyticAt_id.mul
      (Complex.analyticAt_logAlong hL t)))) (fun t => analyticAt_const)
    (fun t => by
      filter_upwards [hgc t, Complex.logAlong_eventuallyEq hL t] with s h2 h3
      filter_upwards [h2, h3] with z h4 h5
      rw [h4, h5])
    (fun t => Eventually.of_forall fun s => EventuallyEq.rfl)
    (by
      rw [h0] at hg ⊢
      have hne : ∀ᶠ z : ℂ in 𝓝 0, 1 + z * Complex.log (1 + z) ≠ 0 :=
        ContinuousAt.eventually_ne (continuousAt_const.add (continuousAt_id.mul
          ((continuousAt_const.add continuousAt_id).clog (by simp)))) (by simp)
      filter_upwards [hasFPowerSeriesAt_borelSeries_iff.mp hg,
        hasFPowerSeriesAt_borelSeries_iff.mp hasFPowerSeriesAt_spiral, hne] with z h2 h3 h4
      rw [h2.unique h3, Complex.logAlong, hL0, h0, zero_add, add_zero, div_one,
        inv_mul_cancel₀ h4]) 1
  have h2 : g 1 (γ 1) * (1 + γ 1 * Complex.logAlong γ L 1 (γ 1)) = 1 := key.self_of_nhds
  rw [Complex.logAlong_self hL, h1, hL1, mul_neg, mul_inv_cancel₀ hw, add_neg_cancel,
    mul_zero] at h2
  exact zero_ne_one h2

/-- On the sheets over `0` the transform has poles as near to `0` as one likes. -/
theorem exists_exp_eq_one_add {U : Set ℂ} (hU : U ∈ 𝓝 0) :
    ∃ w ∈ U, w ≠ 0 ∧ Complex.exp (-w⁻¹) = 1 + w := by
  have hF : HasStrictDerivAt (fun z : ℂ => z / (1 + z * Complex.log (1 + z))) 1 0 := by
    have h1 : HasStrictDerivAt (fun z : ℂ => 1 + z * Complex.log (1 + z)) 0 0 := by
      have h2 : HasStrictDerivAt (fun z : ℂ => Complex.log (1 + z)) 1 0 := by
        simpa using ((hasStrictDerivAt_id (0 : ℂ)).const_add 1).clog (by simp)
      simpa using ((hasStrictDerivAt_id (0 : ℂ)).mul h2).const_add 1
    exact ((hasStrictDerivAt_id (0 : ℂ)).fun_div h1 (by simp)).congr_deriv (by simp)
  have hU' : (fun z : ℂ => z / (1 + z * Complex.log (1 + z))) '' (U ∩ Metric.ball 0 1) ∈
      𝓝 (0 : ℂ) := by
    have := image_mem_map (m := fun z : ℂ => z / (1 + z * Complex.log (1 + z)))
      (inter_mem hU (Metric.ball_mem_nhds (0 : ℂ) one_pos))
    rw [hF.map_nhds_eq one_ne_zero] at this
    simpa using this
  have ht : Tendsto (fun n : ℕ => ((n : ℂ) * -(2 * Real.pi * Complex.I))⁻¹) atTop (𝓝 0) := by
    simp_rw [mul_inv]
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).mul_const (-(2 * Real.pi * Complex.I))⁻¹
  obtain ⟨n, ⟨w, ⟨hw, hw1⟩, hwn⟩, hn⟩ :=
    ((ht.eventually_mem hU').and (eventually_ne_atTop 0)).exists
  have hn' : (n : ℂ) * -(2 * Real.pi * Complex.I) ≠ 0 := by simp [hn, Real.pi_ne_zero]
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp only [zero_div] at hwn
    exact inv_ne_zero hn' hwn.symm
  refine ⟨w, hw, hw0, ?_⟩
  have h1w : 1 + w ≠ 0 := fun h => by
    rw [eq_neg_of_add_eq_zero_right h] at hw1
    simp at hw1
  have e : -w⁻¹ = Complex.log (1 + w) + n * (2 * Real.pi * Complex.I) := by
    have h2 := congrArg Inv.inv hwn
    simp only [inv_div, inv_inv] at h2
    rw [div_eq_iff hw0] at h2
    field_simp
    linear_combination -h2
  rw [e, Complex.exp_add, Complex.exp_log h1w, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- The transform `1 / (1 + ζ log (1 + ζ))` has poles that accumulate at `0`, one on each sheet,
while no sheet is singular at `0`: its singular points form a discrete set, but not a closed one,
and the series is not resurgent. -/
theorem not_isResurgent_spiral : ¬ IsResurgent spiral := by
  rintro ⟨-, Ω, hcl, hdis, hcont⟩
  have hmem {w : ℂ} (hw : w ≠ 0) (h : Complex.exp (-w⁻¹) = 1 + w) : w ∈ Ω :=
    mem_of_continuesAlong_spiral (countable_of_isClosed hcl hdis) hcont hw h
  have h0 : (0 : ℂ) ∈ Ω := hcl.closure_subset <| mem_closure_iff_nhds.mpr fun U hU =>
    let ⟨w, hw, hw0, h⟩ := exists_exp_eq_one_add hU
    ⟨w, hw, hmem hw0 h⟩
  obtain ⟨U, hU, hUΩ⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (hdis.nhdsWithin 0 h0 ▸ mem_pure.mpr rfl : ({0} : Set ℂ) ∈ 𝓝[Ω] 0)
  obtain ⟨w, hw, hw0, h⟩ := exists_exp_eq_one_add hU
  exact hw0 (hUΩ ⟨hw, hmem hw0 h⟩)

end PowerSeries.BorelSummationSanity
