import Canon.ChernSimons.SeifertEigenvalue
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-!
# The eigenvalue integral of `U(2)` for a small coupling

The integrand of the trivial connection is a Gaussian times the square of the difference of the two
eigenvalues and a power series in that difference.  The first terms of the series give the first
terms of the integral as the coupling goes to zero (`tendsto_eigenvalueIntegral`).
-/

open Filter Asymptotics Complex Finset MeasureTheory
open scoped Topology Real

namespace ChernSimons.LoopExpansion

/-- Near the origin `f z = exp (a z² + b z⁴)` up to terms of order more than four. -/
def HasExponents (f : ℂ → ℂ) (a b : ℂ) : Prop :=
  (fun z => f z * exp (-(a * z ^ 2 + b * z ^ 4)) - 1) =o[𝓝[≠] 0] fun z => z ^ 4

theorem tendsto_pow_four : Tendsto (fun z : ℂ => z ^ 4) (𝓝[≠] 0) (𝓝 0) := by
  have : Tendsto (fun z : ℂ => z ^ 4) (𝓝 0) (𝓝 (0 ^ 4)) := (continuous_pow 4).tendsto 0
  rw [zero_pow (by norm_num)] at this
  exact this.mono_left nhdsWithin_le_nhds

theorem HasExponents.tendsto {f : ℂ → ℂ} {a b : ℂ} (h : HasExponents f a b) :
    Tendsto (fun z => f z * exp (-(a * z ^ 2 + b * z ^ 4))) (𝓝[≠] 0) (𝓝 1) := by
  have := (h.trans_tendsto tendsto_pow_four).add_const 1
  simpa using this

theorem HasExponents.mul {f g : ℂ → ℂ} {a b c d : ℂ} (hf : HasExponents f a b)
    (hg : HasExponents g c d) : HasExponents (fun z => f z * g z) (a + c) (b + d) := by
  have h := (hf.tendsto.isBigO_one ℂ).mul_isLittleO hg
  simp only [one_mul] at h
  refine (h.add hf).congr_left fun z => ?_
  rw [show -((a + c) * z ^ 2 + (b + d) * z ^ 4) =
    -(a * z ^ 2 + b * z ^ 4) + -(c * z ^ 2 + d * z ^ 4) by ring, exp_add]
  ring

theorem HasExponents.inv {f : ℂ → ℂ} {a b : ℂ} (hf : HasExponents f a b) :
    HasExponents (fun z => (f z)⁻¹) (-a) (-b) := by
  have h := ((hf.tendsto.inv₀ one_ne_zero).isBigO_one ℂ).mul_isLittleO hf
  simp only [one_mul] at h
  refine (h.neg_left).congr' ?_ EventuallyEq.rfl
  filter_upwards [hf.tendsto.eventually_ne one_ne_zero] with z hz
  have h0 : f z ≠ 0 := left_ne_zero_of_mul hz
  rw [mul_sub, inv_mul_cancel₀ hz, mul_one, neg_sub, mul_inv, ← exp_neg]
  congr 3
  ring

theorem hasExponents_one : HasExponents (fun _ => 1) 0 0 := by
  simp [HasExponents]

theorem HasExponents.prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {a b : ι → ℂ}
    (h : ∀ i ∈ s, HasExponents (f i) (a i) (b i)) :
    HasExponents (fun z => ∏ i ∈ s, f i z) (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasExponents_one
  | insert i s hi ih =>
    simp only [prod_insert hi, sum_insert hi]
    exact (h i (mem_insert_self i s)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem HasExponents.comp_mul {f : ℂ → ℂ} {a b : ℂ} (hf : HasExponents f a b) {c : ℂ}
    (hc : c ≠ 0) : HasExponents (fun z => f (c * z)) (a * c ^ 2) (b * c ^ 4) := by
  have ht : Tendsto (fun z : ℂ => c * z) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun z : ℂ => c * z) (𝓝 0) (𝓝 (c * 0)) := (continuous_const_mul c).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact mul_ne_zero hc hz
  refine ((hf.comp_tendsto ht).trans_isBigO ?_).congr_left fun z => ?_
  · simp only [Function.comp_def, mul_pow]
    exact (isBigO_refl _ _).const_mul_left _
  · simp only [Function.comp_def]
    congr 3
    ring

/-- Away from the origin `dslope sinh 0` is the quotient `sinh w / w`. -/
theorem dslope_sinh_of_ne {w : ℂ} (hw : w ≠ 0) : dslope sinh 0 w = sinh w / w := by
  rw [dslope_of_ne _ hw, slope_def_field, sinh_zero, sub_zero, sub_zero]

/-- The quotient `sinh w / w`, with the value `1` at the origin, is an entire function. -/
theorem differentiable_dslope_sinh : Differentiable ℂ (dslope sinh 0) := by
  rw [← differentiableOn_univ, differentiableOn_dslope univ_mem]
  exact differentiable_sinh.differentiableOn

/-- `sinh w / w = exp (w² / 6 - w⁴ / 180 + …)`. -/
theorem hasExponents_sinh : HasExponents (dslope sinh 0) (1 / 6) (-1 / 180) := by
  set u : ℂ → ℂ := fun w => -(1 / 6 * w ^ 2 + -1 / 180 * w ^ 4) with hu
  -- the series of the hyperbolic sine and of the exponential
  have hs : (fun w => sinh w - (w + w ^ 3 / 6 + w ^ 5 / 120)) =o[𝓝 0] fun w : ℂ => w ^ 5 := by
    have h := exp_sub_sum_range_succ_isLittleO_pow 5
    have h' : (fun w : ℂ => exp (-w) - ∑ i ∈ range (5 + 1), (-w) ^ i / (i.factorial : ℂ)) =o[𝓝 0]
        fun w : ℂ => w ^ 5 := by
      refine ((h.comp_tendsto (k := fun w : ℂ => -w) (l' := 𝓝 0) ?_).neg_right).congr_right ?_
      · simpa using (continuous_neg (G := ℂ)).tendsto 0
      · intro w
        simp only [Function.comp_def]
        ring
    refine ((h.sub h').const_mul_left (1 / 2)).congr_left fun w => ?_
    simp only [sum_range_succ, sum_range_zero, Nat.factorial, sinh]
    push_cast
    ring
  have hO : ∀ g : ℂ → ℂ, Continuous g → g =O[𝓝 0] fun _ => (1 : ℂ) := fun g hg =>
    (hg.tendsto 0).isBigO_one ℂ
  have hu2 : u =O[𝓝 0] fun w : ℂ => w ^ 2 :=
    ((isBigO_refl (fun w : ℂ => w ^ 2) _).mul (hO (fun w => -(1 / 6) + 1 / 180 * w ^ 2)
      (by fun_prop))).congr (fun w => by simp only [hu]; ring) fun w => mul_one _
  have hu0 : Tendsto u (𝓝 0) (𝓝 0) := by
    have : Continuous u := by fun_prop
    simpa [hu] using this.tendsto 0
  have he : (fun w => exp (u w) - (1 + u w + u w ^ 2 / 2)) =o[𝓝 0] fun w : ℂ => w ^ 4 := by
    refine (((exp_sub_sum_range_succ_isLittleO_pow 2).comp_tendsto hu0).trans_isBigO
      ((hu2.pow 2).congr_right fun w => by ring)).congr_left fun w => ?_
    simp [sum_range_succ]
  -- their product
  have hN : (fun w => sinh w * exp (u w) - w) =o[𝓝 0] fun w : ℂ => w ^ 5 := by
    have h1 := hs.mul_isBigO (hO (fun w => exp (u w)) (by fun_prop))
    have h2 := ((isBigO_refl (fun w : ℂ => w) (𝓝 0)).mul
      (hO (fun w => 1 + w ^ 2 / 6 + w ^ 4 / 120) (by fun_prop))).mul_isLittleO he
    have h3 : (fun w : ℂ => w ^ 7 *
        (1 / 1080 + w ^ 2 / 43200 - w ^ 4 / 194400 + w ^ 6 / 7776000)) =o[𝓝 0] fun w => w ^ 5 :=
      ((isLittleO_pow_pow (by norm_num : 5 < 7)).mul_isBigO (hO _ (by fun_prop))).congr_right
        fun w => mul_one _
    refine (((h1.congr_right fun w => mul_one _).add (h2.congr_right fun w => by ring)).add
      h3).congr_left fun w => ?_
    simp only [hu]
    ring
  refine ((hN.mono nhdsWithin_le_nhds).mul_isBigO (isBigO_refl (fun w : ℂ => w⁻¹) _)).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with w hw
    have hw : w ≠ 0 := hw
    rw [dslope_sinh_of_ne hw]
    simp only [hu]
    field_simp
  · filter_upwards [self_mem_nhdsWithin] with w hw
    have hw : w ≠ 0 := hw
    field_simp

/-- The coefficients of the second and of the fourth power. -/
theorem HasExponents.taylor {f : ℂ → ℂ} {a b : ℂ} (hf : HasExponents f a b) :
    (fun z => f z - (1 + a * z ^ 2 + (b + a ^ 2 / 2) * z ^ 4)) =o[𝓝[≠] 0] fun z => z ^ 4 := by
  have hO : ∀ g : ℂ → ℂ, Continuous g → g =O[𝓝 0] fun _ => (1 : ℂ) := fun g hg =>
    (hg.tendsto 0).isBigO_one ℂ
  set s : ℂ → ℂ := fun z => a * z ^ 2 + b * z ^ 4 with hs
  have hs2 : s =O[𝓝 0] fun z : ℂ => z ^ 2 :=
    ((isBigO_refl (fun z : ℂ => z ^ 2) _).mul (hO (fun z => a + b * z ^ 2)
      (by fun_prop))).congr (fun z => by simp only [hs]; ring) fun z => mul_one _
  have hs0 : Tendsto s (𝓝 0) (𝓝 0) := by
    have : Continuous s := by fun_prop
    simpa [hs] using this.tendsto 0
  have he : (fun z => exp (s z) - (1 + s z + s z ^ 2 / 2)) =o[𝓝 0] fun z : ℂ => z ^ 4 := by
    refine (((exp_sub_sum_range_succ_isLittleO_pow 2).comp_tendsto hs0).trans_isBigO
      ((hs2.pow 2).congr_right fun w => by ring)).congr_left fun w => ?_
    simp [sum_range_succ]
  have h1 := ((hO (fun z => exp (s z)) (by fun_prop)).mono nhdsWithin_le_nhds).mul_isLittleO hf
  have h3 : (fun z : ℂ => z ^ 6 * (a * b + b ^ 2 / 2 * z ^ 2)) =o[𝓝 0] fun z => z ^ 4 :=
    ((isLittleO_pow_pow (by norm_num : 4 < 6)).mul_isBigO (hO _ (by fun_prop))).congr_right
      fun w => mul_one _
  refine (((h1.congr_right fun w => one_mul _).add (he.mono nhdsWithin_le_nhds)).add
    (h3.mono nhdsWithin_le_nhds)).congr_left fun z => ?_
  have : exp (s z) * exp (-(a * z ^ 2 + b * z ^ 4)) = 1 := by
    rw [← exp_add]; simp [hs]
  linear_combination (norm := skip) f z * this
  simp only [hs]
  ring

theorem integrable_gaussian_mul (c : ℝ) (j : ℕ) :
    Integrable fun t : ℝ => Real.exp (-t ^ 2 / 4) * (|t| ^ j * Real.exp (c * |t|)) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 8) (by norm_num) (s := j)
    (by linarith [Nat.cast_nonneg (α := ℝ) j])).norm.const_mul (Real.exp (2 * c ^ 2))
  refine h.mono' (by fun_prop) (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_natCast, norm_mul, norm_pow, Real.norm_eq_abs,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  calc _ = |t| ^ j * Real.exp (-t ^ 2 / 4 + c * |t|) := by rw [Real.exp_add]; ring
    _ ≤ |t| ^ j * Real.exp (2 * c ^ 2 + -(1 / 8) * t ^ 2) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      nlinarith [sq_nonneg (|t| - 4 * c), sq_abs t]
    _ = _ := by rw [Real.exp_add]; ring

theorem integral_gaussian_pow (j : ℕ) : ∫ t : ℝ, Real.exp (-t ^ 2 / 4) * t ^ (2 * j) =
    2 * 4 ^ j * Real.Gamma (j + 1 / 2) := by
  have h := integral_comp_abs (f := fun x : ℝ => x ^ ((2 * j : ℕ) : ℝ) *
    Real.exp (-(1 / 4) * x ^ (2 : ℝ)))
  rw [_root_.integral_rpow_mul_exp_neg_mul_rpow two_pos
    (by linarith [Nat.cast_nonneg (α := ℝ) (2 * j)]) (by norm_num)] at h
  have e : (1 / 4 : ℝ) ^ (-(((2 * j : ℕ) : ℝ) + 1) / 2) = 2 * 4 ^ j := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
      show -(-(((2 * j : ℕ) : ℝ) + 1) / 2) = j + 1 / 2 by push_cast; ring,
      Real.rpow_add (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  rw [e, show (((2 * j : ℕ) : ℝ) + 1) / 2 = j + 1 / 2 by push_cast; ring] at h
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun t => ?_)) (h.trans (by ring))
  simp only [Real.rpow_natCast, Real.rpow_ofNat, sq_abs, pow_mul]
  ring_nf

/-- The first terms of a Gaussian integral of `t² f` as the scale goes to zero. -/
theorem tendsto_integral {f : ℂ → ℂ} {A B ω : ℂ} {C c : ℝ}
    (hf : (fun z => f z - (1 + A * z ^ 2 + B * z ^ 4)) =o[𝓝[≠] 0] fun z => z ^ 4)
    (hω : ω ≠ 0) (hm : Measurable f) (hc : 0 ≤ c)
    (hb : ∀ s : ℝ, s ≠ 0 → ‖f (ω * s)‖ ≤ C * Real.exp (c * |s|)) :
    Tendsto (fun ε : ℝ => ((∫ t : ℝ, (Real.exp (-t ^ 2 / 4) : ℂ) * ((t : ℂ) ^ 2 *
        f (ω * ε * t))) - (Real.sqrt π : ℂ) * (4 + 24 * A * (ω * ε) ^ 2 +
          240 * B * (ω * ε) ^ 4)) / (ω * ε) ^ 4) (𝓝[>] 0) (𝓝 0) := by
  set r : ℂ → ℂ := fun z => (f z - (1 + A * z ^ 2 + B * z ^ 4)) / z ^ 4 with hr
  have hr0 : Tendsto r (𝓝[≠] 0) (𝓝 0) := hf.tendsto_div_nhds_zero
  have hrm : Measurable r := by fun_prop
  -- a bound for the remainder on the line
  obtain ⟨K, hK⟩ : ∃ K, ∀ s : ℝ, s ≠ 0 → ‖r (ω * s)‖ ≤ K * Real.exp (c * |s|) := by
    obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.1 hr0 1 one_pos
    refine ⟨1 + |C| / δ ^ 4 + 1 / δ ^ 4 + ‖A‖ / δ ^ 2 + ‖B‖, fun s hs => ?_⟩
    have h1 : 1 ≤ Real.exp (c * |s|) := Real.one_le_exp (by positivity)
    have hz : ω * s ≠ 0 := mul_ne_zero hω (ofReal_ne_zero.2 hs)
    by_cases hd : ‖ω * s‖ < δ
    · have := h hz (by simpa using hd)
      rw [dist_zero_right] at this
      refine this.le.trans (one_le_mul_of_one_le_of_one_le ?_ h1)
      have : 0 ≤ |C| / δ ^ 4 + 1 / δ ^ 4 + ‖A‖ / δ ^ 2 + ‖B‖ := by positivity
      linarith
    · rw [not_lt] at hd
      have hz0 : 0 < ‖ω * s‖ := norm_pos_iff.2 hz
      calc ‖r (ω * s)‖ ≤ (‖f (ω * s)‖ + (1 + ‖A‖ * ‖ω * s‖ ^ 2 + ‖B‖ * ‖ω * s‖ ^ 4)) /
            ‖ω * s‖ ^ 4 := by
            rw [hr, norm_div, norm_pow]
            gcongr
            refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add
              ((norm_add_le _ _).trans (add_le_add norm_one.le ?_)) ?_))) <;>
            rw [norm_mul, norm_pow]
        _ = ‖f (ω * s)‖ / ‖ω * s‖ ^ 4 + 1 / ‖ω * s‖ ^ 4 + ‖A‖ / ‖ω * s‖ ^ 2 + ‖B‖ := by
            field_simp
            ring
        _ ≤ |C| * Real.exp (c * |s|) / δ ^ 4 + 1 / δ ^ 4 + ‖A‖ / δ ^ 2 + ‖B‖ := by
            gcongr
            exact (hb s hs).trans (by gcongr; exact le_abs_self C)
        _ ≤ _ := by
            have h0 : 0 ≤ 1 / δ ^ 4 + ‖A‖ / δ ^ 2 + ‖B‖ := by positivity
            have h2 := le_mul_of_one_le_right h0 h1
            have h3 : |C| * Real.exp (c * |s|) / δ ^ 4 = |C| / δ ^ 4 * Real.exp (c * |s|) := by ring
            linear_combination h2 + h3 + Real.exp_pos (c * |s|)
  have hK0 : 0 ≤ K := by
    have := (norm_nonneg _).trans (hK 1 one_ne_zero)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  -- the remainder under the integral
  have hbound : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ t : ℝ, ‖(Real.exp (-t ^ 2 / 4) : ℂ) * ((t : ℂ) ^ 6 *
      r (ω * ε * t))‖ ≤ K * (Real.exp (-t ^ 2 / 4) * (|t| ^ 6 * Real.exp (c * |t|))) := by
    intro ε hε hε1 t
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    have h := hK (ε * t) (mul_ne_zero hε.ne' ht)
    rw [norm_mul, norm_mul, norm_pow, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_left_comm K, mul_left_comm K]
    gcongr
    refine (le_of_eq ?_).trans (h.trans ?_)
    · push_cast; rw [mul_assoc]
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hc)) hK0
      rw [abs_mul, abs_of_pos hε]
      exact mul_le_of_le_one_left (abs_nonneg t) hε1.le
  have hmeas : ∀ ε : ℝ, Measurable fun t : ℝ => (Real.exp (-t ^ 2 / 4) : ℂ) * ((t : ℂ) ^ 6 *
      r (ω * ε * t)) := fun ε => by fun_prop
  have hIoo : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1 := Ioo_mem_nhdsGT one_pos
  have hlim : Tendsto (fun ε : ℝ => ∫ t : ℝ, (Real.exp (-t ^ 2 / 4) : ℂ) * ((t : ℂ) ^ 6 *
      r (ω * ε * t))) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ)) (μ := volume)
      (F := fun ε t : ℝ => (Real.exp (-t ^ 2 / 4) : ℂ) * ((t : ℂ) ^ 6 * r (ω * ε * t)))
      (f := fun _ => 0) _ (Eventually.of_forall fun ε => (hmeas ε).aestronglyMeasurable)
      (hIoo.mono fun ε hε => ae_of_all _ (hbound ε hε.1 hε.2))
      ((integrable_gaussian_mul c 6).const_mul K) (ae_of_all _ fun t => ?_)
    · simpa using this
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    have h1 : Tendsto (fun ε : ℝ => ω * ε * t) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun ε : ℝ => ω * ε * t := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact mul_ne_zero (mul_ne_zero hω (ofReal_ne_zero.2 (ne_of_gt hε))) (ofReal_ne_zero.2 ht)
    simpa only [mul_zero, Function.comp_def] using
      ((hr0.comp h1).const_mul ((t : ℂ) ^ 6)).const_mul (Real.exp (-t ^ 2 / 4) : ℂ)
  refine hlim.congr' ?_
  filter_upwards [hIoo] with ε hε
  have hz : ω * ε ≠ 0 := mul_ne_zero hω (ofReal_ne_zero.2 hε.1.ne')
  set G : ℕ → ℝ → ℂ := fun j t => (Real.exp (-t ^ 2 / 4) : ℂ) * (t : ℂ) ^ (2 * j) with hG
  have hi : ∀ j : ℕ, Integrable (G j) :=
    fun j => (integrable_gaussian_mul 0 (2 * j)).mono' (by fun_prop) (ae_of_all _ fun t => by
      rw [hG, norm_mul, norm_pow, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), zero_mul, Real.exp_zero, mul_one])
  have hM : ∀ j : ℕ, ∫ t, G j t = ((2 * 4 ^ j * Real.Gamma (j + 1 / 2) : ℝ) : ℂ) := fun j => by
    rw [← integral_gaussian_pow, ← integral_complex_ofReal]
    simp only [hG, ofReal_mul, ofReal_pow]
  have hr' : Integrable fun t : ℝ => (Real.exp (-t ^ 2 / 4) : ℂ) * ((t : ℂ) ^ 6 * r (ω * ε * t)) :=
    ((integrable_gaussian_mul c 6).const_mul K).mono' (hmeas ε).aestronglyMeasurable
      (ae_of_all _ (hbound ε hε.1 hε.2))
  have e : ∀ t : ℝ, (Real.exp (-t ^ 2 / 4) : ℂ) * ((t : ℂ) ^ 2 * f (ω * ε * t)) =
      (ω * ε) ^ 4 * ((Real.exp (-t ^ 2 / 4) : ℂ) * ((t : ℂ) ^ 6 * r (ω * ε * t))) +
        (G 1 t + A * (ω * ε) ^ 2 * G 2 t + B * (ω * ε) ^ 4 * G 3 t) := by
    intro t
    rcases eq_or_ne t 0 with rfl | ht
    · simp [hG]
    have h := div_mul_cancel₀ (f (ω * ε * t) - (1 + A * (ω * ε * t) ^ 2 + B * (ω * ε * t) ^ 4))
      (pow_ne_zero 4 (mul_ne_zero hz (ofReal_ne_zero.2 ht)))
    simp only [hG, hr]
    linear_combination (-(Real.exp (-t ^ 2 / 4) : ℂ) * (t : ℂ) ^ 2) * h
  have h2 : Integrable fun t => A * (ω * ε) ^ 2 * G 2 t := (hi 2).const_mul _
  have h3 : Integrable fun t => B * (ω * ε) ^ 4 * G 3 t := (hi 3).const_mul _
  have h12 : Integrable fun t => G 1 t + A * (ω * ε) ^ 2 * G 2 t := (hi 1).add h2
  have h123 : Integrable fun t => G 1 t + A * (ω * ε) ^ 2 * G 2 t + B * (ω * ε) ^ 4 * G 3 t :=
    h12.add h3
  rw [eq_div_iff (pow_ne_zero 4 hz), eq_sub_iff_add_eq, mul_comm,
    integral_congr_ae (ae_of_all _ e), integral_add (hr'.const_mul _) h123, integral_add h12 h3,
    integral_add (hi 1) h2, integral_const_mul, integral_const_mul, integral_const_mul, hM, hM, hM,
    Real.Gamma_nat_add_half, Real.Gamma_nat_add_half, Real.Gamma_nat_add_half]
  congr 1
  norm_num [Nat.doubleFactorial]
  ring

/-- A rotation of the plane takes a Gaussian integral of a function of the difference to one over
one variable. -/
theorem integral_difference {F : ℂ → ℂ} (hF : Measurable F) {ω : ℂ} {ε : ℝ} (hε : 0 < ε) :
    ∫ u : Fin 2 → ℝ, exp (-((u 0 : ℂ) ^ 2 + (u 1 : ℂ) ^ 2) / (2 * ε ^ 2)) * F (ω * (u 0 - u 1)) =
      ε ^ 2 * Real.sqrt π * ∫ t : ℝ, (Real.exp (-t ^ 2 / 4) : ℂ) * F (ω * ε * t) := by
  set M : Matrix (Fin 2) (Fin 2) ℝ := !![ε⁻¹, -ε⁻¹; ε⁻¹, ε⁻¹] with hM
  have hdet : M.det = 2 * ε⁻¹ ^ 2 := by rw [hM, Matrix.det_fin_two_of]; ring
  have hdet0 : M.det ≠ 0 := by rw [hdet]; positivity
  set g : Fin 2 → ℝ → ℂ := ![fun t => (Real.exp (-t ^ 2 / 4) : ℂ) * F (ω * ε * t),
    fun t => (Real.exp (-t ^ 2 / 4) : ℂ)] with hg
  have hgm : Measurable fun v : Fin 2 → ℝ => ∏ i, g i (v i) := by
    simp only [Fin.prod_univ_two, hg, Matrix.cons_val_zero, Matrix.cons_val_one]
    fun_prop
  have h := integral_map (μ := volume) (φ := Matrix.toLin' M) (by fun_prop)
    (hgm.aestronglyMeasurable)
  have h1 : ∫ t, g 1 t = 2 * Real.sqrt π := by
    have := integral_gaussian (1 / 4)
    rw [div_div_eq_mul_div, div_one, Real.sqrt_mul Real.pi_pos.le,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    simp only [hg, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [integral_complex_ofReal, ← ofReal_ofNat, ← ofReal_mul, ofReal_inj, mul_comm, ← this]
    exact integral_congr_ae (ae_of_all _ fun t => by ring_nf)
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hdet0, integral_smul_measure,
    integral_fintype_prod_volume_eq_prod, Fin.prod_univ_two, hdet, h1,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity), real_smul] at h
  have hε' : (ε : ℂ) ≠ 0 := ofReal_ne_zero.2 hε.ne'
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun u => ?_)) (h.symm.trans ?_)
  · simp only [Fin.prod_univ_two, hg, Matrix.cons_val_zero, Matrix.cons_val_one, hM,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one]
    rw [mul_right_comm, ← ofReal_mul, ← Real.exp_add]
    congr 1
    · rw [ofReal_exp]
      congr 1
      push_cast
      field_simp
      ring
    · congr 1
      push_cast
      field_simp
      ring
  · change _ = (ε : ℂ) ^ 2 * Real.sqrt π * ∫ t, g 0 t
    generalize ∫ t, g 0 t = J
    push_cast
    field_simp

/-- The factor of the fibres and of the sphere, with its zero of order two at the origin taken
out: a quotient of products of values of the entire function `sinh w / w`. -/
noncomputable def fibreFactor {n : ℕ} (p : Fin n → ℕ) (K : ℕ) (z : ℂ) : ℂ :=
  (∏ m, dslope sinh 0 (1 / (2 * p m) * z)) * (dslope sinh 0 (1 / 2 * z) ^ K)⁻¹

/-- The value at the origin is the limit `1`. -/
theorem fibreFactor_zero {n : ℕ} (p : Fin n → ℕ) (K : ℕ) : fibreFactor p K 0 = 1 := by
  simp [fibreFactor]

/-- The singularity at the origin is removed. -/
theorem analyticAt_fibreFactor {n : ℕ} (p : Fin n → ℕ) (K : ℕ) :
    AnalyticAt ℂ (fibreFactor p K) 0 := by
  have h (c : ℂ) : AnalyticAt ℂ (fun z => dslope sinh 0 (c * z)) 0 :=
    (differentiable_dslope_sinh.comp (differentiable_id.const_mul c)).analyticAt 0
  exact (Finset.analyticAt_fun_prod _ fun m _ => h _).mul (((h _).pow K).inv (by simp))

theorem measurable_fibreFactor {n : ℕ} (p : Fin n → ℕ) (K : ℕ) : Measurable (fibreFactor p K) := by
  have := differentiable_dslope_sinh.continuous.measurable
  unfold fibreFactor
  fun_prop

theorem hasExponents_fibreFactor {n : ℕ} (p : Fin n → ℕ) (hp : ∀ m, p m ≠ 0) (K : ℕ) :
    HasExponents (fibreFactor p K) ((∑ m, ((p m : ℂ) ^ 2)⁻¹ - K) / 24)
      (-(∑ m, ((p m : ℂ) ^ 4)⁻¹ - K) / 2880) := by
  have h1 := HasExponents.prod univ fun m _ => hasExponents_sinh.comp_mul
    (c := 1 / (2 * (p m : ℂ))) (by simp [hp m])
  have h2 := (HasExponents.prod (range K) fun _ _ => hasExponents_sinh.comp_mul
    (c := 1 / 2) (by norm_num)).inv
  simp only [prod_const, card_range, sum_const, nsmul_eq_mul] at h2
  convert h1.mul h2 using 1
  · rfl
  · rw [sub_div, sum_div, sub_eq_add_neg]
    congr 1
    · exact sum_congr rfl fun m _ => by ring
    · ring
  · rw [neg_div, sub_div, sum_div, neg_sub, sub_eq_add_neg, add_comm, ← sum_neg_distrib]
    congr 1
    · exact sum_congr rfl fun m _ => by ring
    · ring

theorem norm_dslope_sinh_le {w : ℂ} (hw : w ≠ 0) : ‖dslope sinh 0 w‖ ≤ Real.exp (3 * ‖w‖) := by
  have h := norm_exp_sub_sum_le_norm_mul_exp (2 * w) 1
  simp only [range_one, sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    norm_mul, norm_ofNat] at h
  have e : sinh w = exp (-w) * (exp (2 * w) - 1) / 2 := by
    rw [sinh, mul_sub, ← exp_add]
    ring_nf
  rw [dslope_sinh_of_ne hw, norm_div, div_le_iff₀ (norm_pos_iff.2 hw), e, norm_div, norm_mul,
    norm_ofNat]
  calc _ ≤ Real.exp ‖w‖ * (2 * ‖w‖ * Real.exp (2 * ‖w‖)) / 2 := by
        gcongr
        exact (norm_exp_le_exp_norm _).trans_eq (by rw [norm_neg])
    _ = Real.exp (‖w‖ + 2 * ‖w‖) * ‖w‖ := by rw [Real.exp_add]; ring
    _ = _ := by ring_nf

theorem abs_re_le_norm_sinh (w : ℂ) : |w.re| ≤ ‖sinh w‖ := by
  have h := abs_norm_sub_norm_le (exp w) (exp (-w))
  rw [norm_exp, norm_exp, neg_re] at h
  have h1 := Real.self_le_sinh_iff.2 (abs_nonneg w.re)
  rw [← Real.abs_sinh, Real.sinh_eq, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h1
  rw [sinh, norm_div, norm_ofNat]
  linarith

/-- On a line off the imaginary axis the factor grows at most exponentially. -/
theorem norm_fibreFactor_le {n : ℕ} (p : Fin n → ℕ) (hp : ∀ m, p m ≠ 0) (K : ℕ) {ω : ℂ}
    (hω : ω.re ≠ 0) (s : ℝ) (hs : s ≠ 0) :
    ‖fibreFactor p K (ω * s)‖ ≤ (‖ω‖ / |ω.re|) ^ K * Real.exp (n * (3 * ‖ω‖) * |s|) := by
  have hω0 : ω ≠ 0 := fun h => hω (by rw [h, zero_re])
  have hz : ω * s ≠ 0 := mul_ne_zero hω0 (ofReal_ne_zero.2 hs)
  rw [fibreFactor, norm_mul, norm_prod, norm_inv, norm_pow, ← inv_pow, mul_comm]
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ K) ?_
    (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  · have hw := abs_re_le_norm_sinh (1 / 2 * (ω * s))
    have hre : (1 / 2 * (ω * s)).re = ω.re * s / 2 := by
      simp [mul_re]
      ring
    rw [hre, abs_div, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at hw
    have h0 : 0 < |ω.re| * |s| / 2 := by positivity
    rw [dslope_sinh_of_ne (mul_ne_zero (by norm_num) hz), norm_div, inv_div,
      div_le_div_iff₀ (h0.trans_le hw) (by positivity)]
    refine (mul_le_mul_of_nonneg_left hw (norm_nonneg ω)).trans_eq' ?_
    rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs]
    norm_num
    ring
  · refine (prod_le_prod (g := fun _ => Real.exp (3 * ‖ω‖ * |s|)) (fun _ _ => norm_nonneg _)
      fun m _ => ?_).trans_eq ?_
    · have hp1 : (1 : ℝ) ≤ p m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (hp m)
      refine (norm_dslope_sinh_le (mul_ne_zero (by simp [hp m]) hz)).trans (Real.exp_le_exp.2 ?_)
      rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, mul_assoc 3]
      refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) ?_) (by norm_num)
      rw [norm_div, norm_mul, norm_one, norm_ofNat, norm_natCast]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    · rw [prod_const, card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
      ring_nf

theorem eigenvalueFactor_eq {n K : ℕ} (hn : n = K + 2) (p : Fin n → ℕ) (hp : ∀ m, p m ≠ 0) (z : ℂ) :
    (∏ m, 2 * sinh (z / (2 * (p m : ℂ)))) / (2 * sinh (z / 2)) ^ ((n : ℤ) - 2) =
      z ^ 2 / (∏ m, p m : ℕ) * fibreFactor p K z := by
  have hK : (n : ℤ) - 2 = K := by omega
  rw [hK, zpow_natCast]
  rcases eq_or_ne z 0 with rfl | hz
  · rw [prod_eq_zero (mem_univ (⟨0, by omega⟩ : Fin n)) (by simp)]
    simp
  have h : ∀ c : ℂ, c ≠ 0 → 2 * sinh (z / (2 * c)) =
      z / c * dslope sinh 0 (1 / (2 * c) * z) := fun c hc => by
    rw [dslope_sinh_of_ne (by simp [hc, hz]), one_div_mul_eq_div]
    field_simp
  have h1 := h 1 one_ne_zero
  rw [mul_one, div_one] at h1
  have hzn : z ^ n = z ^ 2 * z ^ K := by rw [hn, pow_add, mul_comm]
  rw [fibreFactor, h1, prod_congr rfl fun m _ => h (p m) (Nat.cast_ne_zero.2 (hp m)),
    prod_mul_distrib, prod_div_distrib, prod_const, card_univ, Fintype.card_fin, mul_pow, hzn,
    Nat.cast_prod, div_eq_mul_inv _ (_ * _), mul_inv]
  linear_combination (z ^ 2 / (∏ m, (p m : ℂ)) *
    (∏ m, dslope sinh 0 (1 / (2 * (p m : ℂ)) * z)) * (dslope sinh 0 (1 / 2 * z) ^ K)⁻¹) *
      mul_inv_cancel₀ (pow_ne_zero K hz)

/-- **The expansion about the Gaussian ensemble.**  The first terms of the eigenvalue integral of
`U(2)` for the trivial connection as the coupling goes to zero along the square of a line. -/
theorem tendsto_eigenvalueIntegral {n : ℕ} (hn : 2 ≤ n) (p : Fin n → ℕ) (hp : ∀ m, p m ≠ 0) (l : ℕ)
    {ω : ℂ} (hω : ω.re ≠ 0) :
    let π₁ : ℂ := ∑ m, ((p m : ℂ) ^ 2)⁻¹
    let π₂ : ℂ := ∑ m, ((p m : ℂ) ^ 4)⁻¹
    let a₁ : ℂ := (π₁ + 2 - n) / 24
    let a₂ : ℂ := (16 + 5 * n ^ 2 - 18 * n - 10 * n * π₁ + 20 * π₁ + 5 * π₁ ^ 2 - 2 * π₂) / 5760
    Tendsto (fun ε : ℝ => (((∏ m, p m : ℕ) : ℂ) / (4 * π * (ω * ε) ^ 4) *
        rotatedContourIntegral (N := 2) ω (seifertEigenvalueIntegrand p ((ω * ε) ^ 2) l 0) -
          (1 + 6 * a₁ * (ω * ε) ^ 2 + 60 * a₂ * (ω * ε) ^ 4)) / (ω * ε) ^ 4) (𝓝[>] 0) (𝓝 0) := by
  intro π₁ π₂ a₁ a₂
  obtain ⟨K, hK⟩ : ∃ K, n = K + 2 := ⟨n - 2, by omega⟩
  have hω0 : ω ≠ 0 := fun h => hω (by rw [h, zero_re])
  have h := (tendsto_integral (hasExponents_fibreFactor p hp K).taylor hω0
    (measurable_fibreFactor p K) (by positivity)
    fun s hs => norm_fibreFactor_le p hp K hω s hs).mul_const (1 / (4 * (Real.sqrt π : ℂ)))
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : 0 < ε := hε
  have hP : ((∏ m, p m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (prod_ne_zero_iff.2 fun m _ => hp m)
  have hz : ω * ε ≠ 0 := mul_ne_zero hω0 (ofReal_ne_zero.2 hε.ne')
  have hs : (Real.sqrt π : ℂ) ^ 2 = π := by
    rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hs0 : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hI : rotatedContourIntegral (N := 2) ω (seifertEigenvalueIntegrand p ((ω * ε) ^ 2) l 0) =
      (ω * ε) ^ 4 * Real.sqrt π / (∏ m, p m : ℕ) *
        ∫ t : ℝ, (Real.exp (-t ^ 2 / 4) : ℂ) * ((t : ℂ) ^ 2 * fibreFactor p K (ω * ε * t)) := by
    have h := integral_difference (F := fun z => z ^ 2 / (∏ m, p m : ℕ) * fibreFactor p K z)
      (by have := measurable_fibreFactor p K; fun_prop) (ω := ω) hε
    have h0 : (Finset.Ioi (0 : Fin 2)) = {1} := by decide
    have h1 : (Finset.Ioi (1 : Fin 2)) = ∅ := by decide
    have hε' : (ε : ℂ) ≠ 0 := ofReal_ne_zero.2 hε.ne'
    have e : ∀ u : Fin 2 → ℝ, seifertEigenvalueIntegrand p ((ω * ε) ^ 2) l 0
        (fun i => ω * (u i : ℂ)) = exp (-((u 0 : ℂ) ^ 2 + (u 1 : ℂ) ^ 2) / (2 * ε ^ 2)) *
          ((ω * (u 0 - u 1)) ^ 2 / (∏ m, p m : ℕ) * fibreFactor p K (ω * (u 0 - u 1))) := by
      intro u
      rw [← eigenvalueFactor_eq hK p hp, seifertEigenvalueIntegrand, Fin.prod_univ_two, h0, h1,
        prod_singleton, prod_empty, mul_one, Fin.sum_univ_two]
      simp only [Pi.zero_apply, Int.cast_zero, zero_mul, sum_const_zero, mul_zero, sub_zero,
        ← mul_sub]
      congr 2
      field_simp
    rw [rotatedContourIntegral, integral_congr_ae (ae_of_all _ e), h]
    have e' : ∀ t : ℝ, (Real.exp (-t ^ 2 / 4) : ℂ) * ((ω * ε * t) ^ 2 / (∏ m, p m : ℕ) *
        fibreFactor p K (ω * ε * t)) = (ω * ε) ^ 2 / (∏ m, p m : ℕ) *
          ((Real.exp (-t ^ 2 / 4) : ℂ) * ((t : ℂ) ^ 2 * fibreFactor p K (ω * ε * t))) :=
      fun t => by ring
    rw [integral_congr_ae (ae_of_all _ e'), integral_const_mul]
    ring
  have hKn : (n : ℂ) = K + 2 := by rw [hK]; push_cast; ring
  simp only [a₁, a₂, π₁, π₂]
  rw [hI, ← hs, hKn]
  generalize ∫ t : ℝ, (Real.exp (-t ^ 2 / 4) : ℂ) * ((t : ℂ) ^ 2 * fibreFactor p K (ω * ε * t)) = J
  generalize ∑ m, ((p m : ℂ) ^ 2)⁻¹ = s₁
  generalize ∑ m, ((p m : ℂ) ^ 4)⁻¹ = s₂
  generalize ω * (ε : ℂ) = z at hz ⊢
  field_simp
  ring

end ChernSimons.LoopExpansion
