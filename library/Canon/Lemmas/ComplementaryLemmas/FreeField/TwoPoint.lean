import Canon.Lemmas.ComplementaryLemmas.FreeField.MassShell
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Probability.Moments.ComplexMGF

/-!
# The two-point function of the free scalar field at spacelike vectors

The two-point function of a scalar field of mass `m` is the Fourier transform of the Lorentz
invariant measure on the mass shell. Regularised with `e^{-ε p₀}` it is an honest function. At a
spacelike vector `ξ` it is a value of the Laplace transform of the measure, holomorphic in the right
half plane: the two sides are holomorphic in a common strip and agree on its real points by Lorentz
invariance. So the limit `ε → 0` exists at spacelike vectors and is real and even.
-/

open MeasureTheory Complex ProbabilityTheory

noncomputable section

namespace ComplementaryLemmas.FreeField

variable {k : ℕ} {m : ℝ}

/-- The supremum norm of a vector of the forward cone is its time coordinate. -/
theorem norm_eq_time {p : Fin (k + 1) → ℝ} (hp : p ∈ Lorentz.futureCone (k + 1)) : ‖p‖ = p 0 := by
  rw [mem_futureCone_succ] at hp
  have h₀ : 0 ≤ p 0 := (Real.sqrt_nonneg _).trans hp.le
  refine le_antisymm ((pi_norm_le_iff_of_nonneg h₀).2 fun i => ?_)
    ((le_abs_self _).trans (norm_le_pi_norm p 0))
  refine Fin.cases (abs_of_nonneg h₀).le (fun j => ?_) i
  refine (Real.abs_le_sqrt ?_).trans hp.le
  exact Finset.single_le_sum (f := fun j : Fin k => p j.succ ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ j)

/-- Exponential decay makes functions integrable for measures of temperate growth. -/
theorem integrable_exp_neg_norm {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (μ : Measure E) [μ.HasTemperateGrowth] {c : ℝ}
    (hc : 0 < c) : Integrable (fun p => Real.exp (-(c * ‖p‖))) μ := by
  have h := integrable_of_le_of_pow_mul_le (μ := μ) (f := fun p : E => Real.exp (-(c * ‖p‖)))
    (C₁ := 1) (C₂ := (0 + μ.integrablePower).factorial / c ^ (0 + μ.integrablePower)) (k := 0)
    (fun p => ?_) (fun p => ?_) (by fun_prop)
  · simpa using h
  · rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_nonpos]
    positivity
  · set N := 0 + μ.integrablePower
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.exp_pos _) (by positivity), ← mul_pow, mul_comm ‖p‖]
    have := Real.pow_div_factorial_le_exp (c * ‖p‖) (by positivity) N
    rw [div_le_iff₀ (by positivity)] at this
    linarith

/-- Exponentials of the energy are integrable on the mass shell. -/
theorem integrable_exp_neg_time (hm : 0 < m) {c : ℝ} (hc : 0 < c) :
    Integrable (fun p : Fin (k + 1) → ℝ => Real.exp (-(c * p 0))) (shellMeasure (k + 1) m) :=
  (integrable_exp_neg_norm (shellMeasure (k + 1) m) hc).congr
    ((ae_shellMeasure hm).mono fun p hp => by simp only [norm_eq_time hp.1])

/-- The Laplace transform `s ↦ ∫ e^{-s p₀} dμ(p)` of the measure on the mass shell. -/
def laplace (k : ℕ) (m : ℝ) : ℂ → ℂ := complexMGF (fun p => -p 0) (shellMeasure (k + 1) m)

/-- The Laplace transform of the measure on the mass shell is holomorphic in the right half
plane. -/
theorem analyticAt_laplace (hm : 0 < m) {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ (laplace k m) s := by
  have h : Set.Ioi (0 : ℝ) ⊆ integrableExpSet (fun p : Fin (k + 1) → ℝ => -p 0)
      (shellMeasure (k + 1) m) := fun c hc =>
    (integrable_exp_neg_time hm hc).congr (ae_of_all _ fun p => by simp only [mul_neg])
  exact analyticAt_complexMGF (mem_interior.2 ⟨_, h, isOpen_Ioi, hs⟩)

/-- The Laplace transform is real at real points. -/
theorem laplace_ofReal (s : ℝ) : (laplace k m s).im = 0 := by
  rw [laplace, complexMGF_ofReal, ofReal_im]

/-- For a vector `η` of the forward cone the integral of `e^{-⟨p, η⟩}` over the mass shell depends
on `⟨η, η⟩` only. -/
theorem integral_exp_neg_pairing {η : Fin (k + 1) → ℝ} (hη : η ∈ Lorentz.futureCone (k + 1)) :
    ∫ p, exp (-(Minkowski.pairing (k + 1) p η : ℂ)) ∂shellMeasure (k + 1) m =
      laplace k m (√(Lorentz.minkowskiForm (k + 1) η) : ℝ) := by
  obtain ⟨L, hL, hLη⟩ := exists_orthochronous hη
  have h (p : Fin (k + 1) → ℝ) : Minkowski.pairing (k + 1) p η =
      √(Lorentz.minkowskiForm (k + 1) η) * L p 0 := by
    rw [← pairing_map hL.1 p η, hLη, map_smul, pairing_timeVector, smul_eq_mul]
  refine Eq.trans ?_ ((measurePreserving_shellMeasure m hL).integral_comp
    L.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding _)
  simp only [h, ofReal_mul, ofReal_neg, mul_neg]

/-- The principal square root of a number `w` in the right half plane has real part at least
`√(re w)`. -/
theorem sqrt_re_le {w : ℂ} (hw : 0 < w.re) : √w.re ≤ (w ^ (2⁻¹ : ℂ)).re := by
  have h₀ : w ≠ 0 := fun h => by simp [h] at hw
  have h₁ : 0 ≤ (w ^ (2⁻¹ : ℂ)).re := by
    rw [cpow_def_of_ne_zero h₀, exp_re]
    refine mul_nonneg (Real.exp_nonneg _) (Real.cos_nonneg_of_mem_Icc ?_)
    have h₂ : (log w * 2⁻¹).im = arg w / 2 := by
      rw [← log_im, div_eq_mul_inv]
      simp
    rw [h₂]
    constructor <;> linarith [neg_pi_lt_arg w, arg_le_pi w]
  have h₂ : w.re = (w ^ (2⁻¹ : ℂ)).re ^ 2 - (w ^ (2⁻¹ : ℂ)).im ^ 2 := by
    have h₃ := congrArg re (cpow_nat_inv_pow w two_ne_zero)
    rw [sq, mul_re] at h₃
    push_cast at h₃
    rw [← h₃]
    ring
  exact Real.sqrt_le_iff.2 ⟨h₁, by linarith [sq_nonneg (w ^ (2⁻¹ : ℂ)).im]⟩

/-- The momenta on the mass shell pair with a vector `ξ` to at most a multiple of their energy. -/
theorem abs_pairing_le {p : Fin (k + 1) → ℝ} (hp : p ∈ Lorentz.futureCone (k + 1))
    (ξ : Fin (k + 1) → ℝ) : |Minkowski.pairing (k + 1) p ξ| ≤
      (|ξ 0| + √(∑ i : Fin k, ξ i.succ ^ 2)) * p 0 := by
  have hp₁ := (mem_futureCone_succ p).1 hp
  have h₁ := mul_le_pairing hp₁.le ξ
  have h₂ := mul_le_pairing hp₁.le (-ξ)
  have hp₀ : 0 ≤ p 0 := (Real.sqrt_nonneg _).trans hp₁.le
  simp only [Pi.neg_apply, neg_sq, map_neg] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (neg_abs_le (ξ 0)) hp₀
  have h₄ := mul_le_mul_of_nonneg_right (le_abs_self (ξ 0)) hp₀
  rw [abs_le]
  constructor <;> linarith

/-- The regularised two-point function `ξ ↦ ∫ e^{-ε p₀ + i⟨p, ξ⟩} dμ(p)` of the scalar field. -/
def twoPoint (m ε : ℝ) (ξ : Fin (k + 1) → ℝ) : ℂ :=
  ∫ p, exp (-(ε * p 0) + I * Minkowski.pairing (k + 1) p ξ) ∂shellMeasure (k + 1) m

/-- The vectors `ε e₀ + x ξ` with `x` small lie in the forward cone. -/
theorem smul_timeVector_add_mem {ε x : ℝ} {ξ : Fin (k + 1) → ℝ}
    (hx : |x| * (|ξ 0| + √(∑ i : Fin k, ξ i.succ ^ 2)) < ε) :
    ε • timeVector k + x • ξ ∈ Lorentz.futureCone (k + 1) := by
  rw [mem_futureCone_succ]
  have h₁ : √(∑ i : Fin k, (ε • timeVector k + x • ξ) i.succ ^ 2) =
      |x| * √(∑ i : Fin k, ξ i.succ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg x), Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp [timeVector, mul_pow]
  have h₂ : (ε • timeVector k + x • ξ) 0 = ε + x * ξ 0 := by simp [timeVector]
  have h₃ : -(|x| * |ξ 0|) ≤ x * ξ 0 := by
    rw [← abs_mul]
    exact neg_abs_le _
  rw [h₁, h₂]
  linarith

/-- The Minkowski square of `ε e₀ + x ξ`. -/
theorem form_smul_timeVector_add (ε x : ℝ) (ξ : Fin (k + 1) → ℝ) :
    Lorentz.minkowskiForm (k + 1) (ε • timeVector k + x • ξ) =
      ε ^ 2 + 2 * ε * x * ξ 0 + x ^ 2 * Lorentz.minkowskiForm (k + 1) ξ := by
  have h : Minkowski.pairing (k + 1) (timeVector k) (timeVector k) = 1 := by
    rw [pairing_timeVector]
    simp [timeVector]
  rw [← pairing_self, ← pairing_self]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h,
    pairing_comm (timeVector k) ξ, pairing_timeVector]
  ring

/-- At a spacelike vector `ξ` the regularised two-point function is the Laplace transform of the
measure on the mass shell at the square root of `⟨ε e₀ - i ξ, ε e₀ - i ξ⟩`. The two sides are
holomorphic in `z = -i` in a strip, and agree for small real `z` by Lorentz invariance. -/
theorem twoPoint_eq_laplace (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) {ξ : Fin (k + 1) → ℝ}
    (hξ : Lorentz.minkowskiForm (k + 1) ξ < 0) : twoPoint m ε ξ =
      laplace k m ((ε ^ 2 - Lorentz.minkowskiForm (k + 1) ξ - 2 * ε * ξ 0 * I) ^ (2⁻¹ : ℂ)) := by
  set μ := shellMeasure (k + 1) m with hμ
  set C := |ξ 0| + √(∑ i : Fin k, ξ i.succ ^ 2) with hC
  have hC₀ : 0 ≤ C := add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  set d : (Fin (k + 1) → ℝ) → ENNReal := fun p => ENNReal.ofReal (Real.exp (-(ε * p 0))) with hd
  have hdm : Measurable d := by fun_prop
  have hdt : ∀ᵐ p ∂μ, d p < ⊤ := ae_of_all _ fun p => ENNReal.ofReal_lt_top
  set X : (Fin (k + 1) → ℝ) → ℝ := fun p => -Minkowski.pairing (k + 1) p ξ with hX
  have hXc : Continuous X := by
    simp only [hX, pairing_apply]
    fun_prop
  set F := complexMGF X (μ.withDensity d) with hF
  have hFz (z : ℂ) : F z = ∫ p, exp (-(ε * p 0) - z * Minkowski.pairing (k + 1) p ξ) ∂μ := by
    rw [hF, complexMGF, integral_withDensity_eq_integral_toReal_smul hdm hdt]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [hd, hX, ENNReal.toReal_ofReal (Real.exp_nonneg _), real_smul, ofReal_exp,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  set δ := ε / (C + 1) with hδ
  have hδ₀ : 0 < δ := by positivity
  have hx {x : ℝ} (h : x ∈ Set.Ioo (-δ) δ) : |x| * C < ε := by
    have h₁ : |x| * (C + 1) < ε := (lt_div_iff₀ (by positivity)).1 (abs_lt.2 h)
    linarith [abs_nonneg x]
  have hint : Set.Ioo (-δ) δ ⊆ interior (integrableExpSet X (μ.withDensity d)) := by
    refine interior_maximal (fun x h => ?_) isOpen_Ioo
    refine (integrable_withDensity_iff_integrable_smul' hdm hdt).2 ?_
    refine (integrable_exp_neg_time hm (sub_pos.2 (hx h))).mono'
      (hdm.ennreal_toReal.smul (by fun_prop)).aestronglyMeasurable ?_
    refine (ae_shellMeasure hm).mono fun p hp => ?_
    rw [smul_eq_mul, hd, ENNReal.toReal_ofReal (Real.exp_nonneg _), ← Real.exp_add,
      Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
    have h₁ : x * X p ≤ |x| * (C * p 0) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, hX, abs_neg]
      exact mul_le_mul_of_nonneg_left (abs_pairing_le hp.1 ξ) (abs_nonneg x)
    linarith
  set w : ℂ → ℂ := fun z => ε ^ 2 + 2 * ε * z * ξ 0 + z ^ 2 * Lorentz.minkowskiForm (k + 1) ξ
    with hw
  have hwre {z : ℂ} (hz : z.re ∈ Set.Ioo (-δ) δ) : 0 < (w z).re := by
    have h₁ := (smul_timeVector_add_mem (hx hz)).1
    rw [form_smul_timeVector_add] at h₁
    have h₂ : (w z).re = ε ^ 2 + 2 * ε * z.re * ξ 0 +
        (z.re ^ 2 - z.im ^ 2) * Lorentz.minkowskiForm (k + 1) ξ := by
      simp [hw, pow_two]
    rw [h₂]
    nlinarith [sq_nonneg z.im]
  have hG : AnalyticOnNhd ℂ (fun z => laplace k m (w z ^ (2⁻¹ : ℂ)))
      {z | z.re ∈ Set.Ioo (-δ) δ} := fun z hz => by
    have h₁ := hwre hz
    have h₂ : AnalyticAt ℂ w z := by fun_prop
    have h₃ : AnalyticAt ℂ (fun z => w z ^ (2⁻¹ : ℂ)) z :=
      AnalyticAt.cpow h₂ analyticAt_const (Or.inl h₁)
    exact AnalyticAt.comp (g := laplace k m)
      (analyticAt_laplace hm ((Real.sqrt_pos.2 h₁).trans_le (sqrt_re_le h₁))) h₃
  have hFG : Set.EqOn F (fun z => laplace k m (w z ^ (2⁻¹ : ℂ))) {z | z.re ∈ Set.Ioo (-δ) δ} := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (analyticOnNhd_complexMGF.mono fun z hz => hint hz) hG
      ((convex_Ioo (-δ) δ).linear_preimage reLm).isPreconnected (z₀ := 0) (by simpa using hδ₀) ?_
    have h_real {x : ℝ} (h : x ∈ Set.Ioo (-δ) δ) : F x = laplace k m (w x ^ (2⁻¹ : ℂ)) := by
      have h₁ := smul_timeVector_add_mem (hx h)
      have h₂ := integral_exp_neg_pairing (m := m) h₁
      rw [form_smul_timeVector_add] at h₂
      rw [hFz]
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)) (h₂.trans ?_)
      · simp only [map_add, map_smul, pairing_timeVector, smul_eq_mul]
        congr 1
        push_cast
        ring
      · congr 1
        have h₃ := h₁.1
        rw [form_smul_timeVector_add] at h₃
        rw [Real.sqrt_eq_rpow, ofReal_cpow h₃.le, hw]
        push_cast
        norm_num
    have h_ev : ∀ᶠ x : ℝ in nhdsWithin 0 {0}ᶜ, F x = laplace k m (w x ^ (2⁻¹ : ℂ)) :=
      nhdsWithin_le_nhds (Filter.mem_of_superset (Ioo_mem_nhds (neg_lt_zero.2 hδ₀) hδ₀)
        fun x h => h_real h)
    refine (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩ : Filter.Tendsto (fun x : ℝ => (x : ℂ))
      (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ)).frequently h_ev.frequently
    · exact (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun x h => by simpa using h
  have h₁ := hFG (show -I ∈ _ by simpa using hδ₀)
  rw [hFz] at h₁
  refine Eq.trans ?_ (h₁.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    congr 1
    ring
  · simp only [hw]
    congr 2
    rw [neg_sq, I_sq]
    ring

end ComplementaryLemmas.FreeField
