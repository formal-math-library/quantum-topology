/-
The symbol of two loops in the plane without its origin.
-/
import Canon.Lemmas.ComplementaryLemmas.KTwo.CotangentProduct
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The symbol of two loops

For two loops `f = exp a` and `g = exp b` in the plane without `0` the number
`exp ((∫ a db - b(0) (a(1) - a(0))) / 2πi)` does not depend on the logarithms `a` and `b`.

## Main results

* `ComplementaryLemmas.loopSymbol_mul_left`, `ComplementaryLemmas.loopSymbol_mul_right`: it is multiplicative in
  both loops.
* `ComplementaryLemmas.loopSymbol_one_sub`: it is `1` for the loops `f` and `1 - f`.
-/

noncomputable section

open Filter Set MeasureTheory Complex
open scoped Topology Real Interval

namespace ComplementaryLemmas

/-- The function `f` on `[0, 1]` is a loop in the plane without `0`, continuously differentiable. -/
def IsLoop (f : ℝ → ℂ) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 f t ∧ f t ≠ 0) ∧ f 0 = f 1

/-- A logarithm along a loop. -/
def loopLog (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  log (f 0) + ∫ s in (0 : ℝ)..t, logDeriv f s

/-- The symbol of two loops. -/
def loopSymbol (f g : ℝ → ℂ) : ℂ :=
  exp ((2 * π * I)⁻¹ * ((∫ t in (0 : ℝ)..1, loopLog f t * logDeriv g t) -
    loopLog g 0 * (loopLog f 1 - loopLog f 0)))

/-- The symbol is not zero. -/
theorem loopSymbol_ne_zero (f g : ℝ → ℂ) : loopSymbol f g ≠ 0 := exp_ne_zero _

variable {f g h : ℝ → ℂ}

/-- Where a function is continuously differentiable and not zero, so it is near that point. -/
theorem eventually_contDiffAt {t : ℝ} (hf : ContDiffAt ℝ 1 f t ∧ f t ≠ 0) :
    ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 1 f s ∧ f s ≠ 0 :=
  (hf.1.eventually (by simp)).and (hf.1.continuousAt.eventually_ne hf.2)

/-- There the logarithmic derivative is continuous. -/
theorem continuousAt_logDeriv {t : ℝ} (hf : ContDiffAt ℝ 1 f t ∧ f t ≠ 0) :
    ContinuousAt (logDeriv f) t :=
  ((hf.1.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).div hf.1.continuousAt hf.2

/-- The logarithmic derivative of a loop is continuous. -/
theorem IsLoop.continuousOn_logDeriv (hf : IsLoop f) : ContinuousOn (logDeriv f) (Icc 0 1) :=
  fun t ht => (continuousAt_logDeriv (hf.1 t ht)).continuousWithinAt

/-- The derivative of the logarithm along a loop. -/
theorem IsLoop.hasDerivAt_loopLog (hf : IsLoop f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (loopLog f) (logDeriv f t) t := by
  refine (intervalIntegral.integral_hasDerivAt_right ?_ ?_
    (continuousAt_logDeriv (hf.1 t ht))).const_add _
  · refine (hf.continuousOn_logDeriv.mono ?_).intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  · obtain ⟨U, hU, hUo, htU⟩ := eventually_nhds_iff.1 (eventually_contDiffAt (hf.1 t ht))
    exact ContinuousOn.stronglyMeasurableAtFilter hUo (fun s hs =>
      (continuousAt_logDeriv (hU s hs)).continuousWithinAt) t htU

/-- It is a logarithm. -/
theorem IsLoop.exp_loopLog (hf : IsLoop f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    exp (loopLog f t) = f t := by
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => exp (-loopLog f s) * f s) 0 s := by
    intro s hs
    convert! (hf.hasDerivAt_loopLog hs).neg.cexp.mul
      ((hf.1 s hs).1.differentiableAt one_ne_zero).hasDerivAt using 1
    rw [logDeriv_apply]
    field_simp [(hf.1 s hs).2]
    ring
  have h2 := constant_of_has_deriv_right_zero
    (fun s hs => (h1 s hs).continuousAt.continuousWithinAt)
    (fun s hs => (h1 s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ht
  have h3 : loopLog f 0 = log (f 0) := by simp [loopLog]
  simp only [exp_neg, h3, exp_log (hf.1 0 (left_mem_Icc.2 zero_le_one)).2,
    inv_mul_cancel₀ (hf.1 0 (left_mem_Icc.2 zero_le_one)).2] at h2
  exact (eq_of_inv_mul_eq_one h2)

/-- The values of a logarithm at the ends of a loop differ by a multiple of `2πi`. -/
theorem IsLoop.exists_winding (hf : IsLoop f) {a : ℝ → ℂ}
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, exp (a t) = f t) : ∃ n : ℤ, a 1 = a 0 + n * (2 * π * I) :=
  exp_eq_exp_iff_exists_int.1 (by
    rw [ha 1 (right_mem_Icc.2 zero_le_one), ha 0 (left_mem_Icc.2 zero_le_one), hf.2])

/-- Two continuous logarithms along a path differ by a constant. -/
theorem exists_eq_add_of_exp_eq {a b : ℝ → ℂ} (ha : ContinuousOn a (Icc 0 1))
    (hb : ContinuousOn b (Icc 0 1)) (h : ∀ t ∈ Icc (0 : ℝ) 1, exp (a t) = exp (b t)) :
    ∃ n : ℤ, ∀ t ∈ Icc (0 : ℝ) 1, a t = b t + n * (2 * π * I) := by
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℤ, a t = b t + n * (2 * π * I) := fun t ht =>
    exp_eq_exp_iff_exists_int.1 (h t ht)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨n, hn⟩ := h1 0 h0
  refine ⟨n, fun t ht => ?_⟩
  have h2 : (fun s => (a s - b s) / (2 * π * I)) t = (fun s => (a s - b s) / (2 * π * I)) 0 :=
    isPreconnected_Icc.constant_of_mapsTo (T := range ((↑) : ℤ → ℂ)) ?_ ((ha.sub hb).div_const _)
      (fun s hs => ?_) ht h0
  · rw [div_left_inj' two_pi_I_ne_zero, hn] at h2
    linear_combination h2
  · exact isClosedEmbedding_intCast.isInducing.isDiscrete_range
  · obtain ⟨m, hm⟩ := h1 s hs
    refine ⟨m, ?_⟩
    simp only [Pi.sub_apply, hm]
    field_simp
    ring

/-- The ends of the interval. -/
theorem zero_mem_Icc : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one

/-- The ends of the interval. -/
theorem one_mem_Icc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one

/-- The logarithm along a loop is continuous. -/
theorem IsLoop.continuousOn_loopLog (hf : IsLoop f) : ContinuousOn (loopLog f) (Icc 0 1) :=
  fun _ ht => (hf.hasDerivAt_loopLog ht).continuousAt.continuousWithinAt

/-- The integral of the logarithmic derivative. -/
theorem integral_logDeriv (f : ℝ → ℂ) :
    ∫ t in (0 : ℝ)..1, logDeriv f t = loopLog f 1 - loopLog f 0 := by
  simp [loopLog]

/-- The symbol does not depend on the logarithms. -/
theorem loopSymbol_eq (hf : IsLoop f) (hg : IsLoop g) {a b : ℝ → ℂ} (ha : ContinuousOn a (Icc 0 1))
    (ha' : ∀ t ∈ Icc (0 : ℝ) 1, exp (a t) = f t) (hb : exp (b 0) = g 0) :
    loopSymbol f g = exp ((2 * π * I)⁻¹ * ((∫ t in (0 : ℝ)..1, a t * logDeriv g t) -
      b 0 * (a 1 - a 0))) := by
  obtain ⟨k, hk⟩ := exists_eq_add_of_exp_eq ha hf.continuousOn_loopLog fun t ht =>
    (ha' t ht).trans (hf.exp_loopLog ht).symm
  obtain ⟨l, hl⟩ : ∃ l : ℤ, b 0 = loopLog g 0 + l * (2 * π * I) :=
    exp_eq_exp_iff_exists_int.1 (hb.trans (hg.exp_loopLog zero_mem_Icc).symm)
  obtain ⟨n, hn⟩ := hf.exists_winding fun t ht => hf.exp_loopLog ht
  obtain ⟨m, hm⟩ := hg.exists_winding fun t ht => hg.exp_loopLog ht
  have h1 : ∫ t in (0 : ℝ)..1, a t * logDeriv g t =
      (∫ t in (0 : ℝ)..1, loopLog f t * logDeriv g t) +
        k * (2 * π * I) * (loopLog g 1 - loopLog g 0) := by
    rw [← integral_logDeriv g, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add]
    · refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      simp only [hk t ht]
      ring
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact hf.continuousOn_loopLog.mul hg.continuousOn_logDeriv
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.mul hg.continuousOn_logDeriv
  rw [loopSymbol, exp_eq_exp_iff_exists_int]
  refine ⟨l * n - k * m, ?_⟩
  rw [h1, hl, hk 1 one_mem_Icc, hk 0 zero_mem_Icc, hn, hm]
  push_cast
  field_simp [two_pi_I_ne_zero]
  ring

/-- A product of loops is a loop. -/
theorem IsLoop.mul (hf : IsLoop f) (hg : IsLoop g) : IsLoop fun t => f t * g t :=
  ⟨fun t ht => ⟨(hf.1 t ht).1.mul (hg.1 t ht).1, mul_ne_zero (hf.1 t ht).2 (hg.1 t ht).2⟩,
    congrArg₂ _ hf.2 hg.2⟩

/-- The logarithmic derivative of a product of loops. -/
theorem IsLoop.logDeriv_mul (hf : IsLoop f) (hg : IsLoop g) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    logDeriv (fun t => f t * g t) t = logDeriv f t + logDeriv g t :=
  _root_.logDeriv_mul t (hf.1 t ht).2 (hg.1 t ht).2 ((hf.1 t ht).1.differentiableAt one_ne_zero)
    ((hg.1 t ht).1.differentiableAt one_ne_zero)

/-- The product of the logarithm along a loop and a logarithmic derivative is integrable. -/
theorem IsLoop.intervalIntegrable (hf : IsLoop f) (hg : IsLoop g) :
    IntervalIntegrable (fun t => loopLog f t * logDeriv g t) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le zero_le_one]
  exact hf.continuousOn_loopLog.mul hg.continuousOn_logDeriv

/-- The symbol is multiplicative in the first loop. -/
theorem loopSymbol_mul_left (hf : IsLoop f) (hg : IsLoop g) (hh : IsLoop h) :
    loopSymbol (fun t => f t * g t) h = loopSymbol f h * loopSymbol g h := by
  rw [loopSymbol_eq (hf.mul hg) hh (a := fun t => loopLog f t + loopLog g t) (b := loopLog h)
    (hf.continuousOn_loopLog.add hg.continuousOn_loopLog)
    (fun t ht => by rw [exp_add, hf.exp_loopLog ht, hg.exp_loopLog ht])
    (hh.exp_loopLog zero_mem_Icc), loopSymbol, loopSymbol, ← exp_add]
  simp only [add_mul]
  rw [intervalIntegral.integral_add (hf.intervalIntegrable hh) (hg.intervalIntegrable hh)]
  congr 1
  ring

/-- The symbol is multiplicative in the second loop. -/
theorem loopSymbol_mul_right (hf : IsLoop f) (hg : IsLoop g) (hh : IsLoop h) :
    loopSymbol f (fun t => g t * h t) = loopSymbol f g * loopSymbol f h := by
  rw [loopSymbol_eq hf (hg.mul hh) (b := fun t => loopLog g t + loopLog h t)
    hf.continuousOn_loopLog (fun t ht => hf.exp_loopLog ht)
    (by rw [exp_add, hg.exp_loopLog zero_mem_Icc, hh.exp_loopLog zero_mem_Icc]), loopSymbol,
    loopSymbol, ← exp_add]
  have h1 : ∫ t in (0 : ℝ)..1, loopLog f t * logDeriv (fun t => g t * h t) t =
      ∫ t in (0 : ℝ)..1, (loopLog f t * logDeriv g t + loopLog f t * logDeriv h t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [hg.logDeriv_mul hh ht, mul_add]
  rw [h1, intervalIntegral.integral_add (hf.intervalIntegrable hg) (hf.intervalIntegrable hh)]
  congr 1
  ring

/-- The symbol is antisymmetric. -/
theorem loopSymbol_mul_loopSymbol (hf : IsLoop f) (hg : IsLoop g) :
    loopSymbol f g * loopSymbol g f = 1 := by
  have hi : ∀ {f : ℝ → ℂ}, IsLoop f → IntervalIntegrable (logDeriv f) volume 0 1 := fun hf => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact hf.continuousOn_logDeriv
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1) (u := loopLog f)
    (v := loopLog g) (u' := logDeriv f) (v' := logDeriv g)
    (fun t ht => hf.hasDerivAt_loopLog (by rwa [uIcc_of_le zero_le_one] at ht))
    (fun t ht => hg.hasDerivAt_loopLog (by rwa [uIcc_of_le zero_le_one] at ht)) (hi hf) (hi hg)
  obtain ⟨n, hn⟩ := hf.exists_winding fun t ht => hf.exp_loopLog ht
  obtain ⟨m, hm⟩ := hg.exists_winding fun t ht => hg.exp_loopLog ht
  simp only [mul_comm (logDeriv f _)] at h1
  rw [loopSymbol, loopSymbol, ← exp_add, h1, hn, hm]
  refine exp_eq_one_iff.2 ⟨n * m, ?_⟩
  push_cast
  field_simp [two_pi_I_ne_zero]
  ring

/-- A function `F` outside the integers with `F(z + 1) = C F(z) (1 - exp (2πiz))` whose logarithmic
derivative is `-2πiz exp (2πiz) / (1 - exp (2πiz))`. -/
theorem exists_periodFactor : ∃ (F : ℂ → ℂ) (C : ℂ), C ≠ 0 ∧ ∀ z ∈ integerComplement, F z ≠ 0 ∧
    HasDerivAt F (F z * (-(2 * π * I * z) * exp (2 * π * I * z) / (1 - exp (2 * π * I * z)))) z ∧
      F (z + 1) = C * (F z * (1 - exp (2 * π * I * z))) := by
  obtain ⟨Q, hQ⟩ := exists_hasDerivAt_mul_cot
  have hE : ∀ z ∈ integerComplement, 1 - exp (2 * π * I * z) ≠ 0 := fun z hz h => by
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (sub_eq_zero.1 h).symm
    refine hz ⟨n, mul_left_cancel₀ two_pi_I_ne_zero ?_⟩
    rw [hn]
    ring
  set F : ℂ → ℂ := fun z => exp (π * I * z ^ 2 / 2) * Q z with hF
  have hF0 : ∀ z ∈ integerComplement, F z ≠ 0 := fun z hz => mul_ne_zero (exp_ne_zero _) (hQ z hz).1
  have hF1 : ∀ z ∈ integerComplement, HasDerivAt F
      (F z * (-(2 * π * I * z) * exp (2 * π * I * z) / (1 - exp (2 * π * I * z)))) z := by
    intro z hz
    have h1 : HasDerivAt (fun z : ℂ => exp (π * I * z ^ 2 / 2))
        (exp (π * I * z ^ 2 / 2) * (π * I * (2 * z) / 2)) z := by
      simpa using (((hasDerivAt_pow 2 z).const_mul (π * I : ℂ)).div_const 2).cexp
    convert! h1.mul (hQ z hz).2 using 1
    have h2 := hE z hz
    rw [hF, cot_pi_eq_exp_ratio]
    generalize exp (2 * π * I * z) = E at h2 ⊢
    have h3 : (E + 1) / (I * (1 - E)) = -I * (E + 1) / (1 - E) := by
      rw [div_eq_div_iff (mul_ne_zero I_ne_zero h2) h2]
      linear_combination (E + 1) * (1 - E) * I_mul_I
    rw [h3]
    field_simp
    ring
  have hz1 : ∀ z ∈ integerComplement, z + 1 ∈ integerComplement := fun z hz ⟨n, hn⟩ =>
    hz ⟨n - 1, by push_cast; linear_combination hn⟩
  have hexp : ∀ z : ℂ, exp (2 * π * I * (z + 1)) = exp (2 * π * I * z) := fun z => by
    rw [mul_add, mul_one, exp_add, exp_two_pi_mul_I, mul_one]
  have hG : ∀ z ∈ integerComplement,
      HasDerivAt (fun z => F (z + 1) / (F z * (1 - exp (2 * π * I * z)))) 0 z := fun z hz => by
    have h2 := hE z hz
    have h3 := hF0 z hz
    have h4 : HasDerivAt (fun z : ℂ => 1 - exp (2 * π * I * z))
        (-(exp (2 * π * I * z) * (2 * π * I))) z := by
      simpa using ((hasDerivAt_id z).const_mul (2 * π * I : ℂ)).cexp.const_sub 1
    convert! ((hF1 _ (hz1 z hz)).comp_add_const z 1).fun_div ((hF1 z hz).fun_mul h4)
      (mul_ne_zero h3 h2) using 1
    rw [hexp]
    generalize exp (2 * π * I * z) = E at h2 ⊢
    field_simp
    ring
  obtain ⟨C, hC⟩ := IsOpen.exists_is_const_of_deriv_eq_zero isOpen_compl_range_intCast
    ((countable_range ((↑) : ℤ → ℂ)).isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
    (fun z hz => (hG z hz).differentiableAt.differentiableWithinAt) fun z hz => (hG z hz).deriv
  have hhalf : (1 / 2 : ℂ) ∈ integerComplement := by
    rintro ⟨n, hn⟩
    have h : ((2 * n : ℤ) : ℂ) = (1 : ℤ) := by
      push_cast
      linear_combination 2 * hn
    have := Int.cast_injective h
    omega
  refine ⟨F, C, ?_, fun z hz => ⟨hF0 z hz, hF1 z hz, ?_⟩⟩
  · rw [← hC _ hhalf]
    exact div_ne_zero (hF0 _ (hz1 _ hhalf)) (mul_ne_zero (hF0 _ hhalf) (hE _ hhalf))
  · rw [← hC z hz, div_mul_cancel₀ _ (mul_ne_zero (hF0 z hz) (hE z hz))]

/-- The same for an integer in place of `1`. -/
theorem apply_add_intCast {F : ℂ → ℂ} {C : ℂ} (hC : C ≠ 0) (h : ∀ z ∈ integerComplement,
    F (z + 1) = C * (F z * (1 - exp (2 * π * I * z)))) {z : ℂ} (hz : z ∈ integerComplement)
    (n : ℤ) :
    F (z + n) = C ^ n * (F z * (1 - exp (2 * π * I * z)) ^ n) := by
  have hE : 1 - exp (2 * π * I * z) ≠ 0 := fun h => by
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (sub_eq_zero.1 h).symm
    refine hz ⟨n, mul_left_cancel₀ two_pi_I_ne_zero ?_⟩
    rw [hn]
    ring
  have h1 : ∀ n : ℤ, F (z + n + 1) = C * (F (z + n) * (1 - exp (2 * π * I * z))) := fun n => by
    rw [h (z + n) fun ⟨m, hm⟩ => hz ⟨m - n, by push_cast; linear_combination hm⟩, mul_add, exp_add,
      mul_comm _ (n : ℂ), exp_int_mul_two_pi_mul_I, mul_one]
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have := h1 n
    push_cast at this ih ⊢
    rw [← add_assoc, this, ih, zpow_add_one₀ hC, zpow_add_one₀ hE]
    ring
  | pred n ih =>
    have := h1 (-n - 1)
    push_cast at this ih ⊢
    rw [show z + (-(n : ℂ) - 1) + 1 = z + -n by ring, ih] at this
    rw [zpow_sub_one₀ hC, zpow_sub_one₀ hE]
    generalize 1 - exp (2 * π * I * z) = E at hE this ⊢
    rw [← mul_right_inj' (mul_ne_zero hC hE)]
    linear_combination -this - C ^ (-(n : ℤ)) * (F z * E ^ (-(n : ℤ))) *
      (E * E⁻¹ * mul_inv_cancel₀ hC + mul_inv_cancel₀ hE)

/-- The exponential of an integral, from a function with that logarithmic derivative. -/
theorem exp_integral_eq {u φ : ℝ → ℂ} (hu : ContinuousOn u (Icc 0 1))
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, φ t ≠ 0 ∧ HasDerivAt φ (φ t * u t) t) :
    exp (∫ t in (0 : ℝ)..1, u t) = φ 1 / φ 0 := by
  set v : ℝ → ℂ := IccExtend zero_le_one (domRestrict (Icc 0 1) u)
  have hv : Continuous v := (continuousOn_iff_continuous_domRestrict.1 hu).Icc_extend'
  have hvu : ∀ t ∈ Icc (0 : ℝ) 1, v t = u t := fun t ht => IccExtend_of_mem _ _ ht
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => exp (-∫ s in (0 : ℝ)..t, v s) * φ t) 0 t := fun t ht => by
    convert! (hv.integral_hasStrictDerivAt 0 t).hasDerivAt.neg.cexp.mul (hφ t ht).2 using 1
    rw [hvu t ht]
    ring
  have h2 := constant_of_has_deriv_right_zero
    (fun t ht => (h1 t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h1 t (Ico_subset_Icc_self ht)).hasDerivWithinAt) 1 one_mem_Icc
  rw [← intervalIntegral.integral_congr (f := v) fun t ht =>
    hvu t (by rwa [uIcc_of_le zero_le_one] at ht), eq_div_iff (hφ 0 zero_mem_Icc).1]
  simp only [intervalIntegral.integral_same, neg_zero, exp_zero, one_mul, exp_neg] at h2
  rw [← h2, mul_inv_cancel_left₀ (exp_ne_zero _)]

/-- The symbol of `f` and `1 - f` depends on the winding number of `f` alone. -/
theorem exists_loopSymbol_one_sub : ∃ C : ℂ, ∀ f : ℝ → ℂ, IsLoop f → IsLoop (fun t => 1 - f t) →
    ∀ n : ℤ, loopLog f 1 = loopLog f 0 + n * (2 * π * I) →
      loopSymbol f (fun t => 1 - f t) = C ^ n := by
  obtain ⟨F, C, hC, hF⟩ := exists_periodFactor
  refine ⟨C, fun f hf hg n hn => ?_⟩
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1, exp (2 * π * I * (loopLog f t / (2 * π * I))) = f t :=
    fun t ht => by rw [mul_div_cancel₀ _ two_pi_I_ne_zero, hf.exp_loopLog ht]
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, loopLog f t / (2 * π * I) ∈ integerComplement := by
    rintro t ht ⟨m, hm⟩
    refine (hg.1 t ht).2 (sub_eq_zero.2 ?_)
    rw [← h0 t ht, ← hm, mul_comm, exp_int_mul_two_pi_mul_I]
  have h1 : exp (∫ t in (0 : ℝ)..1, (2 * π * I)⁻¹ *
      (loopLog f t * logDeriv (fun t => 1 - f t) t)) = C ^ n * (1 - f 0) ^ n := by
    rw [exp_integral_eq
      (u := fun t => (2 * π * I)⁻¹ * (loopLog f t * logDeriv (fun t => 1 - f t) t))
      (φ := fun t => F (loopLog f t / (2 * π * I)))
      (continuousOn_const.mul (hf.continuousOn_loopLog.mul hg.continuousOn_logDeriv))
      fun t ht => ⟨(hF _ (hz t ht)).1, ?_⟩]
    · have h2 := apply_add_intCast hC (fun z hz => (hF z hz).2.2) (hz 0 zero_mem_Icc) n
      rw [h0 0 zero_mem_Icc] at h2
      rw [hn, add_div, mul_div_cancel_right₀ _ two_pi_I_ne_zero, h2, mul_left_comm,
        mul_div_cancel_left₀ _ (hF _ (hz 0 zero_mem_Icc)).1]
    · convert! (hF _ (hz t ht)).2.1.scomp t ((hf.hasDerivAt_loopLog ht).div_const (2 * π * I))
        using 1
      have h3 := (hf.1 t ht).2
      have h4 : 1 - f t ≠ 0 := (hg.1 t ht).2
      have h5 : deriv (fun t => 1 - f t) t = -deriv f t := deriv_const_sub 1
      rw [h0 t ht, logDeriv_apply, logDeriv_apply, h5, smul_eq_mul]
      field_simp
  rw [intervalIntegral.integral_const_mul] at h1
  rw [loopSymbol, mul_sub, exp_sub, h1, hn, add_sub_cancel_left, mul_left_comm,
    show (2 * π * I : ℂ)⁻¹ * (n * (2 * π * I)) = n by field_simp [two_pi_I_ne_zero],
    mul_comm _ (n : ℂ), exp_int_mul, hg.exp_loopLog zero_mem_Icc, mul_div_cancel_right₀]
  exact zpow_ne_zero _ (hg.1 0 zero_mem_Icc).2

/-- The winding number by any continuous logarithm. -/
theorem IsLoop.loopLog_sub (hf : IsLoop f) {a : ℝ → ℂ} (ha : ContinuousOn a (Icc 0 1))
    (ha' : ∀ t ∈ Icc (0 : ℝ) 1, exp (a t) = f t) : loopLog f 1 - loopLog f 0 = a 1 - a 0 := by
  obtain ⟨n, hn⟩ := exists_eq_add_of_exp_eq hf.continuousOn_loopLog ha fun t ht =>
    (hf.exp_loopLog ht).trans (ha' t ht).symm
  rw [hn 1 one_mem_Icc, hn 0 zero_mem_Icc, add_sub_add_right_eq_sub]

/-- **The relation of Steinberg**: the symbol of `f` and `1 - f` is `1`. -/
theorem loopSymbol_one_sub (hf : IsLoop f) (hg : IsLoop fun t => 1 - f t) :
    loopSymbol f (fun t => 1 - f t) = 1 := by
  obtain ⟨C, hC⟩ := exists_loopSymbol_one_sub
  obtain ⟨n, hn⟩ := hf.exists_winding fun t ht => hf.exp_loopLog ht
  rw [hC f hf hg n hn]
  refine (congrArg (· ^ n) ?_).trans (one_zpow n)
  set e : ℝ → ℂ := fun t => exp (t * (2 * π * I) - log 2) with he
  have hcont : ∀ t, ContDiffAt ℝ 1 e t := fun t =>
    ((ofRealCLM.contDiff.mul contDiff_const).sub contDiff_const).cexp.contDiffAt
  have he1 : e 0 = e 1 := by
    simp [he, exp_sub]
  have hnorm : ∀ t, ‖e t‖ = 1 / 2 := fun t => by
    change ‖exp (t * (2 * π * I) - log 2)‖ = 1 / 2
    rw [exp_sub, exp_log two_ne_zero, norm_div, norm_exp]
    simp
  have hre : ∀ t, 0 < (1 - e t).re := fun t => by
    have := (re_le_norm (e t)).trans_eq (hnorm t)
    rw [sub_re, one_re]
    linarith
  have hle : IsLoop e := ⟨fun t _ => ⟨hcont t, exp_ne_zero _⟩, he1⟩
  have hle' : IsLoop fun t => 1 - e t := ⟨fun t _ => ⟨contDiffAt_const.sub (hcont t),
    fun h => by simpa [h] using hre t⟩, congrArg _ he1⟩
  have h1 := hC e hle hle' 1 (by
    rw [← sub_eq_iff_eq_add', hle.loopLog_sub (a := fun t => t * (2 * π * I) - log 2)
      (by fun_prop) fun _ _ => rfl]
    push_cast
    ring)
  have h2 := hC (fun t => 1 - e t) hle' (by simpa using hle) 0 (by
    rw [← sub_eq_iff_eq_add', hle'.loopLog_sub (a := fun t => log (1 - e t))
      (fun t _ => ((continuousAt_const.sub (hcont t).continuousAt).clog
        (.inl (hre t))).continuousWithinAt)
      fun t _ => exp_log fun h => by simpa [h] using hre t]
    simp [he1])
  simp only [sub_sub_cancel, zpow_zero, zpow_one] at h1 h2
  exact h1.symm.trans ((mul_one _).symm.trans ((congrArg (_ * ·) h2.symm).trans
    (loopSymbol_mul_loopSymbol hle hle')))

end ComplementaryLemmas

end
