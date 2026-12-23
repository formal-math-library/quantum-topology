/-
The factor of one pair of weights in the summand of a Seifert surgery sum.
-/
import Canon.Lemmas.ChernSimons.RotatedContour
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.Basic

/-!
# The factor of a pair of weights

In the summand of the surgery sum a pair of weights at distance `y` gives the ratio
`∏ m, (-2i) sin (π y / (l p_m)) / sin (π y / l) ^ K`, with two more factors above than below.  It
is meromorphic, has period `l P` up to sign, `P = ∏ m, p_m`, is analytic off the walls `l ℤ` and at
the points of `l P ℤ`, and grows at most exponentially in `|Im y|`.

## Main results

* `ChernSimons.SurgerySplitting.analyticAt_pairRatio`
* `ChernSimons.SurgerySplitting.pairRatio_add_int_mul_period`
* `ChernSimons.SurgerySplitting.exists_norm_pairRatio_le`
* `ChernSimons.SurgerySplitting.exists_norm_pairRatio_line_le`
-/

noncomputable section

open Complex Filter Finset
open scoped Real Topology

namespace ChernSimons.SurgerySplitting

variable {ι : Type*} [Fintype ι]

/-- The factor of a pair of weights at distance `y`. -/
def pairRatio (l : ℕ) (p : ι → ℕ) (K : ℕ) (y : ℂ) : ℂ :=
  (∏ m, -2 * I * sin (π * y / ((l : ℂ) * (p m : ℂ)))) / sin (π * y / (l : ℂ)) ^ K

/-- A distance is off the poles if it is a multiple of `l` only as a multiple of `l P`. -/
def OffPoles (l : ℕ) (p : ι → ℕ) (y : ℂ) : Prop :=
  ∀ t : ℤ, y = (l : ℂ) * t → ((∏ m, p m : ℕ) : ℤ) ∣ t

variable {l K : ℕ} {p : ι → ℕ}

/-- The negative of a distance off the poles is off the poles. -/
theorem OffPoles.neg {y : ℂ} (h : OffPoles l p y) : OffPoles l p (-y) := fun t ht => by
  have := h (-t) (by push_cast; linear_combination -ht)
  exact (dvd_neg).1 this

/-- The factor is meromorphic everywhere. -/
theorem meromorphicAt_pairRatio (l : ℕ) (p : ι → ℕ) (K : ℕ) (y : ℂ) :
    MeromorphicAt (pairRatio l p K) y := by
  have h : ∀ a : ℂ, AnalyticAt ℂ (fun y => sin (π * y / a)) y := fun a =>
    analyticAt_sin.comp ((analyticAt_const.mul analyticAt_id).div_const)
  exact (MeromorphicAt.fun_prod fun m _ => (analyticAt_const.mul (h _)).meromorphicAt).div
    ((h _).meromorphicAt.pow K)

/-- Shifting the argument of the sine by `n π` multiplies it by `(-1) ^ n`. -/
theorem sin_add_intCast_mul_pi (z : ℂ) (n : ℤ) : sin (z + n * π) = (-1) ^ n * sin z := by
  rw [Complex.sin_antiperiodic.add_int_mul_eq]
  congr 1
  rcases n.even_or_odd with h | h
  · simp [Int.negOnePow_even _ h, h.neg_one_zpow]
  · simp [Int.negOnePow_odd _ h, h.neg_one_zpow]

/-- The factor has period `l P` up to a sign. -/
theorem pairRatio_add_int_mul_period (hl : l ≠ 0) (hp : ∀ m, p m ≠ 0) (y : ℂ) (t : ℤ) :
    pairRatio l p K (y + t * ((l : ℂ) * ((∏ m, p m : ℕ) : ℂ))) =
      (∏ m, (-1 : ℂ) ^ (t * (((∏ i, p i) / p m : ℕ) : ℤ))) /
        ((-1 : ℂ) ^ (t * ((∏ i, p i : ℕ) : ℤ))) ^ K * pairRatio l p K y := by
  set P := ∏ i, p i with hP
  have hlc : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl
  have hnum : ∀ m, sin (π * (y + t * ((l : ℂ) * (P : ℂ))) / ((l : ℂ) * (p m : ℂ))) =
      (-1 : ℂ) ^ (t * ((P / p m : ℕ) : ℤ)) * sin (π * y / ((l : ℂ) * (p m : ℂ))) := fun m => by
    have hd : ((P / p m : ℕ) : ℂ) * (p m : ℂ) = (P : ℂ) := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel (hP ▸ dvd_prod_of_mem p (mem_univ m))]
    have hpc : (p m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hp m)
    rw [← sin_add_intCast_mul_pi]
    congr 1
    rw [Int.cast_mul, Int.cast_natCast]
    field_simp
    linear_combination -(t : ℂ) * (l : ℂ) * hd
  have hden : sin (π * (y + t * ((l : ℂ) * (P : ℂ))) / (l : ℂ)) =
      (-1 : ℂ) ^ (t * (P : ℤ)) * sin (π * y / (l : ℂ)) := by
    rw [← sin_add_intCast_mul_pi]
    congr 1
    push_cast
    field_simp
  simp only [pairRatio, hnum, hden, mul_pow]
  rw [div_mul_div_comm, ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun m _ => by ring

/-- The factor is analytic off its poles. -/
theorem analyticAt_pairRatio (hK : K + 2 = Fintype.card ι) (hl : l ≠ 0) (hp : ∀ m, p m ≠ 0)
    {y : ℂ} (hy : OffPoles l p y) : AnalyticAt ℂ (pairRatio l p K) y := by
  have hlc : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  by_cases h : sin (π * y / (l : ℂ)) = 0
  swap
  · refine AnalyticAt.div (Finset.analyticAt_fun_prod _ fun m _ => ?_) ?_ (pow_ne_zero _ h)
    · exact analyticAt_const.mul
        (analyticAt_sin.comp ((analyticAt_const.mul analyticAt_id).div_const))
    · exact (analyticAt_sin.comp ((analyticAt_const.mul analyticAt_id).div_const)).pow K
  obtain ⟨t, ht⟩ := Complex.sin_eq_zero_iff.1 h
  have hyt : y = (l : ℂ) * t := by
    field_simp at ht
    linear_combination ht
  obtain ⟨d, rfl⟩ := hy t hyt
  -- At a multiple of the period it is that at the origin.
  suffices h0 : AnalyticAt ℂ (pairRatio l p K) 0 by
    set c : ℂ := (d : ℂ) * ((l : ℂ) * ((∏ m, p m : ℕ) : ℂ)) with hc
    have hyc : y - c = 0 := by rw [hyt, hc]; push_cast; ring
    have h1 : AnalyticAt ℂ (fun z => pairRatio l p K (z - c)) y :=
      AnalyticAt.fun_comp (by rwa [hyc]) (analyticAt_id.sub analyticAt_const)
    refine ((analyticAt_const (v := (∏ m, (-1 : ℂ) ^ (d * (((∏ i, p i) / p m : ℕ) : ℤ))) /
        ((-1 : ℂ) ^ (d * ((∏ i, p i : ℕ) : ℤ))) ^ K)).mul h1).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.mul_apply]
    rw [← pairRatio_add_int_mul_period hl hp, ← hc, sub_add_cancel]
  have hd : ∀ a : ℂ, AnalyticAt ℂ (dslope (fun z => sin (a * z)) 0) 0 := fun a =>
    ((Complex.differentiableOn_dslope (univ_mem)).2
      (by fun_prop : Differentiable ℂ fun z => sin (a * z)).differentiableOn).analyticAt univ_mem
  have hv : ∀ a : ℂ, dslope (fun z => sin (a * z)) 0 0 = a := fun a => by
    rw [dslope_same]
    have : HasDerivAt (fun z => sin (a * z)) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul a).csin
    exact this.deriv
  have hs : ∀ a z : ℂ, sin (a * z) = z * dslope (fun z => sin (a * z)) 0 z := fun a z => by
    simpa using (sub_smul_dslope (fun z => sin (a * z)) 0 z).symm
  set b : ℂ := π / (l : ℂ) with hb
  have hb0 : dslope (fun z => sin (b * z)) 0 0 ≠ 0 := by rw [hv]; exact div_ne_zero hπ hlc
  refine (((analyticAt_id.pow 2).mul (Finset.analyticAt_fun_prod (univ : Finset ι) fun m _ =>
    (analyticAt_const (v := -2 * I)).mul (hd (π / ((l : ℂ) * (p m : ℂ)))))).div ((hd b).pow K)
      (pow_ne_zero _ hb0)).congr (Eventually.of_forall fun z => ?_)
  simp only [pairRatio, Pi.mul_apply, Pi.pow_apply, Pi.div_apply, id_eq]
  rw [show π * z / (l : ℂ) = b * z by rw [hb]; ring, hs b z]
  have hn : ∀ m, -2 * I * sin (π * z / ((l : ℂ) * (p m : ℂ))) =
      z * (-2 * I * dslope (fun w => sin (π / ((l : ℂ) * (p m : ℂ)) * w)) 0 z) := fun m => by
    rw [show π * z / ((l : ℂ) * (p m : ℂ)) = π / ((l : ℂ) * (p m : ℂ)) * z by ring, hs _ z]
    ring
  simp only [hn, prod_mul_distrib, prod_const, card_univ, ← hK]
  rcases eq_or_ne z 0 with rfl | hz
  · simp [zero_pow (show K + 2 ≠ 0 by omega)]
  · rw [mul_pow]
    field_simp
    ring

/-- The modulus of the sine is at most the exponential of that of the imaginary part. -/
theorem norm_sin_le_exp (z : ℂ) : ‖sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin, norm_div, norm_mul, norm_I, mul_one, Complex.norm_ofNat,
    div_le_iff₀ two_pos]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_exp, norm_exp]
  simp only [neg_mul, neg_re, mul_I_re, neg_neg]
  have h1 := Real.exp_le_exp.2 (le_abs_self z.im)
  have h2 := Real.exp_le_exp.2 (neg_le_abs z.im)
  linarith

/-- The modulus of the sine is at least that of the imaginary part. -/
theorem abs_im_le_norm_sin (z : ℂ) : |z.im| ≤ ‖sin z‖ := by
  have h := RotatedContour.abs_re_le_norm_sinh (z * I)
  rw [sinh_mul_I, norm_mul, norm_I, mul_one, mul_I_re, abs_neg] at h
  exact h

/-- Away from the real axis the factor grows at most exponentially, uniformly in the real part. -/
theorem exists_norm_pairRatio_le (l : ℕ) (p : ι → ℕ) (K : ℕ) (hl : l ≠ 0) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧
      ∀ y : ℂ, 1 ≤ |y.im| → ‖pairRatio l p K y‖ ≤ C * Real.exp (c * |y.im|) := by
  refine ⟨2 ^ Fintype.card ι / (π / l) ^ K, ∑ m, |π / ((l : ℝ) * p m)|, by positivity,
    sum_nonneg fun m _ => abs_nonneg _, fun y hy => ?_⟩
  have hl' : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero hl)
  have hnum : ‖∏ m, -2 * I * sin (π * y / ((l : ℂ) * (p m : ℂ)))‖ ≤
      2 ^ Fintype.card ι * Real.exp ((∑ m, |π / ((l : ℝ) * p m)|) * |y.im|) := by
    rw [norm_prod, sum_mul, Real.exp_sum, ← card_univ, ← prod_const, ← prod_mul_distrib]
    refine prod_le_prod (fun m _ => norm_nonneg _) fun m _ => ?_
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_I, mul_one]
    refine mul_le_mul_of_nonneg_left ((norm_sin_le_exp _).trans (le_of_eq ?_)) two_pos.le
    rw [show π * y / ((l : ℂ) * (p m : ℂ)) = ((π / ((l : ℝ) * p m) : ℝ) : ℂ) * y by
      push_cast; ring, im_ofReal_mul, abs_mul]
  have hden : (π / (l : ℝ)) ^ K ≤ ‖sin (π * y / (l : ℂ)) ^ K‖ := by
    rw [norm_pow]
    refine pow_le_pow_left₀ (by positivity) ((le_trans ?_ (abs_im_le_norm_sin _))) K
    rw [show π * y / (l : ℂ) = ((π / (l : ℝ) : ℝ) : ℂ) * y by push_cast; ring, im_ofReal_mul,
      abs_mul, abs_of_pos (by positivity)]
    exact le_mul_of_one_le_right (by positivity) hy
  rw [pairRatio, norm_div]
  refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans (le_of_eq ?_)
  ring

/-- On a slanted line that meets no pole the factor grows at most exponentially. -/
theorem exists_norm_pairRatio_line_le (hK : K + 2 = Fintype.card ι) (hl : l ≠ 0)
    (hp : ∀ m, p m ≠ 0) {ω y₀ : ℂ} (hω : ω.im ≠ 0) (hy : ∀ v : ℝ, OffPoles l p (y₀ + ω * v)) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧
      ∀ v : ℝ, ‖pairRatio l p K (y₀ + ω * v)‖ ≤ C * Real.exp (c * |v|) := by
  obtain ⟨C, c, hC, hc, hb⟩ := exists_norm_pairRatio_le l p K hl
  set T : ℝ := (1 + |y₀.im|) / |ω.im| with hT
  have hcont : Continuous fun v : ℝ => pairRatio l p K (y₀ + ω * v) := by
    refine continuous_iff_continuousAt.2 fun v => ?_
    exact ContinuousAt.comp (f := fun v : ℝ => y₀ + ω * v)
      (analyticAt_pairRatio hK hl hp (hy v)).continuousAt (by fun_prop)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max B 0 + C * Real.exp (c * |y₀.im|), c * |ω.im|, by positivity, by positivity,
    fun v => ?_⟩
  have h1 : (1 : ℝ) ≤ Real.exp (c * |ω.im| * |v|) := Real.one_le_exp (by positivity)
  rcases le_total |v| T with hv | hv
  · calc _ ≤ max B 0 := (hB v (abs_le.1 hv)).trans (le_max_left _ _)
      _ ≤ max B 0 * Real.exp (c * |ω.im| * |v|) := le_mul_of_one_le_right (le_max_right _ _) h1
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
        exact le_add_of_nonneg_right (by positivity)
  · have him : (y₀ + ω * v).im = y₀.im + ω.im * v := by simp
    have hge : 1 ≤ |(y₀ + ω * v).im| := by
      rw [hT, div_le_iff₀ (abs_pos.2 hω)] at hv
      rw [him]
      have := abs_sub_abs_le_abs_sub (ω.im * v) (-y₀.im)
      rw [abs_neg, sub_neg_eq_add, add_comm (ω.im * v), abs_mul] at this
      linarith
    refine (hb _ hge).trans ?_
    have hle : c * |(y₀ + ω * v).im| ≤ c * |y₀.im| + c * |ω.im| * |v| := by
      rw [him, mul_assoc, ← mul_add]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hc
      rw [abs_mul]
    calc C * Real.exp (c * |(y₀ + ω * v).im|)
        ≤ C * (Real.exp (c * |y₀.im|) * Real.exp (c * |ω.im| * |v|)) := by
          rw [← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hle) hC
      _ ≤ _ := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          exact le_add_of_nonneg_left (le_max_right _ _)

end ChernSimons.SurgerySplitting

end
