/-
A doubly periodic function with simple poles on its period lattice only has zero residue.
-/
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Doubly periodic functions with simple poles on the lattice

If a function with two independent periods is analytic outside the lattice they span and has at
the origin at most a simple pole, then its residue vanishes.  After scaling, the periods are `1`
and `τ`; the integral over a horizontal period is the same on the two lines `± τ.im / 2`, while
for `1 / (exp (2 π i z) - 1)`, which takes off the pole, the two differ by one.

## Main results

* `Complex.residue_eq_zero_of_periodic`: the residue vanishes.
-/

noncomputable section

open Complex Filter Topology Set MeasureTheory

namespace Complex

/-- The kernel `1 / (exp (2 π i z) - 1)` with simple poles at the integers. -/
private def kernel (z : ℂ) : ℂ := (exp (2 * Real.pi * I * z) - 1)⁻¹

private theorem re_two_pi_I_mul (x y : ℝ) :
    (2 * Real.pi * I * (x + y * I)).re = -(2 * Real.pi * y) := by
  simp [mul_re, mul_im]

private theorem periodic_kernel : Function.Periodic kernel 1 := fun z => by
  rw [kernel, kernel, mul_add, mul_one, exp_add, exp_two_pi_mul_I, mul_one]

private theorem exp_sub_one_ne_zero {z : ℂ} (h : ∀ n : ℤ, z ≠ n) :
    exp (2 * Real.pi * I * z) - 1 ≠ 0 := fun e => by
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (sub_eq_zero.1 e)
  exact h n (mul_left_cancel₀ two_pi_I_ne_zero (by rw [hn, mul_comm]))

/-- Below the real axis the kernel has integral zero over a period. -/
private theorem integral_kernel_of_neg {y : ℝ} (hy : y < 0) :
    (∫ x : ℝ in -(1 / 2 : ℝ)..(1 / 2 : ℝ), kernel (x + y * I)) = 0 := by
  set E : ℝ → ℂ := fun x => exp (-(2 * Real.pi * I * (x + y * I))) with hE
  have hlt : ∀ x, ‖E x‖ < 1 := fun x => by
    rw [hE, norm_exp, Real.exp_lt_one_iff, neg_re, re_two_pi_I_mul, neg_neg]
    nlinarith [Real.pi_pos]
  have hslit : ∀ x, 1 - E x ∈ slitPlane := fun x => Or.inl (by
    simp only [sub_re, one_re]
    linarith [re_le_norm (E x), hlt x])
  have hker : ∀ x : ℝ, kernel (x + y * I) = E x / (1 - E x) := fun x => by
    have h1 : (1 : ℂ) - E x ≠ 0 := slitPlane_ne_zero (hslit x)
    simp only [kernel, hE, exp_neg] at h1 ⊢
    field_simp
  have hder : ∀ x : ℝ, HasDerivAt (fun t : ℝ => log (1 - E t) / (2 * Real.pi * I))
      (kernel (x + y * I)) x := fun x => by
    have h1 : HasDerivAt E (-(2 * Real.pi * I) * E x) x := by
      have h := ((((hasDerivAt_id (x : ℂ)).add_const (y * I)).const_mul
        (2 * Real.pi * I)).neg.cexp).comp_ofReal
      simpa [hE, mul_comm] using h
    have h2 := ((h1.const_sub 1).clog_real (hslit x)).div_const (2 * Real.pi * I)
    rw [hker]
    refine h2.congr_deriv ?_
    rw [neg_mul, neg_neg, mul_div_assoc, mul_div_cancel_left₀ _ two_pi_I_ne_zero]
  have hcont : Continuous fun x : ℝ => kernel (x + y * I) := by
    simp only [hker]
    exact (by fun_prop : Continuous E).div (by fun_prop)
      fun x => slitPlane_ne_zero (hslit x)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)
    (hcont.intervalIntegrable _ _)]
  have hper : E (1 / 2) = E (-(1 / 2)) := by
    simp only [hE]
    rw [show -(2 * (Real.pi : ℂ) * I * (((-(1 / 2) : ℝ) : ℂ) + y * I)) =
      -(2 * (Real.pi : ℂ) * I * (((1 / 2 : ℝ) : ℂ) + y * I)) + 2 * Real.pi * I by
        push_cast; ring, exp_add, exp_two_pi_mul_I, mul_one]
  rw [hper, sub_self]

/-- Above the real axis the kernel has integral minus one over a period. -/
private theorem integral_kernel_of_pos {y : ℝ} (hy : 0 < y) :
    (∫ x : ℝ in -(1 / 2 : ℝ)..(1 / 2 : ℝ), kernel (x + y * I)) = -1 := by
  -- reflect the line `y` to the line `-y`
  have hrefl : ∀ x : ℝ, kernel (x + y * I) = -1 - kernel ((-x : ℝ) + (-y : ℝ) * I) := fun x => by
    have hne : exp (2 * Real.pi * I * (x + y * I)) - 1 ≠ 0 :=
      exp_sub_one_ne_zero fun n e => by
        have := congrArg Complex.im e
        simp at this
        linarith
    have h0 := exp_ne_zero (2 * Real.pi * I * (x + y * I))
    simp only [kernel]
    rw [show 2 * (Real.pi : ℂ) * I * (((-x : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) =
      -(2 * Real.pi * I * (x + y * I)) by push_cast; ring, exp_neg]
    generalize exp (2 * Real.pi * I * (x + y * I)) = E at hne h0 ⊢
    have h2 : (1 : ℂ) - E ≠ 0 := fun e => hne (by linear_combination -e)
    rw [show E⁻¹ - 1 = (1 - E) / E by field_simp, inv_div]
    field_simp
    ring
  have hcont : Continuous fun x : ℝ => kernel ((x : ℂ) + (-y : ℝ) * I) := by
    refine Continuous.inv₀ (by fun_prop) fun x => exp_sub_one_ne_zero fun n e => ?_
    have := congrArg Complex.im e
    simp at this
    linarith
  simp only [hrefl]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((hcont.comp' continuous_neg).intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg fun x : ℝ => kernel ((x : ℂ) + (-y : ℝ) * I), neg_neg,
    integral_kernel_of_neg (neg_neg_of_pos hy)]
  norm_num

/-- The residue of a function with periods `1` and `τ` at the only pole of a period strip. -/
private theorem residue_eq_zero_aux {h G : ℂ → ℂ} {τ : ℂ} (hτ : 0 < τ.im)
    (h1 : Function.Periodic h 1) (h2 : Function.Periodic h τ)
    (han : ∀ z : ℂ, z ≠ 0 → |z.re| ≤ 1 / 2 → |z.im| ≤ τ.im / 2 → AnalyticAt ℂ h z)
    (hG : AnalyticAt ℂ G 0) (hpole : ∀ᶠ z in 𝓝[≠] (0 : ℂ), h z = z⁻¹ * G z) : G 0 = 0 := by
  set c : ℂ := 2 * Real.pi * I * G 0 with hc
  set e : ℂ → ℂ := fun z => exp (2 * Real.pi * I * z) - 1 with he
  set D : ℂ → ℂ := dslope e 0 with hD
  have hD0 : D 0 = 2 * Real.pi * I := by
    rw [hD, dslope_same]
    simpa [he] using (((hasDerivAt_id (0 : ℂ)).const_mul (2 * Real.pi * I)).cexp.sub_const 1).deriv
  have hDan : AnalyticAt ℂ D 0 := by
    obtain ⟨p, hp⟩ := (show AnalyticAt ℂ e 0 by fun_prop)
    exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
  set N : ℂ → ℂ := fun z => G z - c / D z with hN
  have hN0 : N 0 = 0 := by
    simp only [hN, hD0, hc]
    field_simp [two_pi_I_ne_zero]
    ring
  have hNan : AnalyticAt ℂ N 0 :=
    hG.sub (analyticAt_const.div hDan (by rw [hD0]; exact two_pi_I_ne_zero))
  set K : ℂ → ℂ := Function.update (fun z => h z - c * kernel z) 0 (dslope N 0 0) with hK
  have hK0 : AnalyticAt ℂ K 0 := by
    obtain ⟨p, hp⟩ := hNan
    refine AnalyticAt.congr ⟨_, hp.has_fpower_series_dslope_fslope⟩ ?_
    filter_upwards [eventually_nhdsWithin_iff.1 hpole] with z hzp
    rcases eq_or_ne z 0 with rfl | hz'
    · simp [hK]
    have hz := hzp hz'
    have h3 := sub_smul_dslope e 0 z
    simp only [sub_zero, smul_eq_mul, he, mul_zero, exp_zero, sub_self] at h3
    rw [hK, Function.update_of_ne hz', hz, dslope_of_ne _ hz', slope_def_field, hN0, sub_zero,
      sub_zero, kernel, ← h3, ← he, ← hD]
    simp only [hN]
    field_simp
  set R : Set ℂ := uIcc (-(1 / 2) : ℝ) (1 / 2) ×ℂ uIcc (-(τ.im / 2)) (τ.im / 2) with hR
  have hKR : ∀ z ∈ R, AnalyticAt ℂ K z := fun z hz => by
    obtain ⟨hre, him⟩ := mem_reProdIm.1 hz
    rw [uIcc_of_le (by norm_num), mem_Icc, ← abs_le] at hre
    rw [uIcc_of_le (by linarith), mem_Icc, ← abs_le] at him
    rcases eq_or_ne z 0 with rfl | hz0
    · exact hK0
    have hkan : AnalyticAt ℂ kernel z := by
      refine AnalyticAt.inv (by fun_prop) (exp_sub_one_ne_zero fun n e => hz0 ?_)
      subst e
      simp only [intCast_re] at hre
      have hn : n = 0 := Int.abs_lt_one_iff.1 (by
        exact_mod_cast lt_of_le_of_lt hre (by norm_num : (1 / 2 : ℝ) < 1))
      simp [hn]
    refine ((han z hz0 hre him).sub ((analyticAt_const (v := c)).mul hkan)).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
    rw [hK, Function.update_of_ne hw]
    rfl
  have hrect := integral_boundary_rect_eq_zero_of_differentiableOn K
    ((-(1 / 2) : ℝ) + (-(τ.im / 2) : ℝ) * I) ((1 / 2 : ℝ) + (τ.im / 2 : ℝ) * I)
    fun z hz => ((hKR z (by simpa [hR] using hz)).differentiableAt).differentiableWithinAt
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add] at hrect
  -- the vertical sides cancel
  have hside : ∀ y : ℝ, K ((1 / 2 : ℝ) + y * I) = K ((-(1 / 2) : ℝ) + y * I) := fun y => by
    rw [hK, Function.update_of_ne, Function.update_of_ne]
    · rw [show ((1 / 2 : ℝ) : ℂ) + y * I = ((-(1 / 2) : ℝ) : ℂ) + y * I + 1 by push_cast; ring,
        h1, periodic_kernel]
    all_goals
      intro e
      have := congrArg Complex.re e
      norm_num at this
  rw [intervalIntegral.integral_congr fun y _ => hside y] at hrect
  simp only [add_sub_cancel_right, sub_eq_zero] at hrect
  have hline : ∀ y : ℝ, y ≠ 0 → |y| ≤ τ.im / 2 →
      (∫ x : ℝ in -(1 / 2 : ℝ)..(1 / 2 : ℝ), K (x + y * I)) =
        (∫ x : ℝ in -(1 / 2 : ℝ)..(1 / 2 : ℝ), h (x + y * I)) -
          c * ∫ x : ℝ in -(1 / 2 : ℝ)..(1 / 2 : ℝ), kernel (x + y * I) := by
    intro y hy hyt
    have hne : ∀ x : ℝ, (x : ℂ) + y * I ≠ 0 := fun x e => hy (by
      simpa using congrArg Complex.im e)
    have hmem : ∀ x ∈ uIcc (-(1 / 2) : ℝ) (1 / 2), |((x : ℂ) + y * I).re| ≤ 1 / 2 := fun x hx => by
      rw [uIcc_of_le (by norm_num), mem_Icc, ← abs_le] at hx
      simpa using hx
    have hl : Continuous fun x : ℝ => (x : ℂ) + y * I := by fun_prop
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [hK, Function.update_of_ne (hne x)]
    · refine ContinuousOn.intervalIntegrable fun x hx => ?_
      exact ((han _ (hne x) (hmem x hx) (by simpa using hyt)).continuousAt.comp_of_eq
        hl.continuousAt rfl).continuousWithinAt
    · refine (Continuous.const_mul (Continuous.inv₀ (by fun_prop) fun x => ?_) c).intervalIntegrable
        _ _
      refine exp_sub_one_ne_zero fun n e => hy ?_
      simpa using congrArg Complex.im e
  have hshift : (∫ x : ℝ in -(1 / 2 : ℝ)..(1 / 2 : ℝ), h (x + (τ.im / 2 : ℝ) * I)) =
      ∫ x : ℝ in -(1 / 2 : ℝ)..(1 / 2 : ℝ), h (x + (-(τ.im / 2) : ℝ) * I) := by
    have hper : Function.Periodic (fun x : ℝ => h (x + (-(τ.im / 2) : ℝ) * I)) 1 := fun x => by
      simp only
      rw [show ((x + 1 : ℝ) : ℂ) + (-(τ.im / 2) : ℝ) * I = (x : ℂ) + (-(τ.im / 2) : ℝ) * I + 1 by
        push_cast; ring, h1]
    calc (∫ x : ℝ in -(1 / 2 : ℝ)..(1 / 2 : ℝ), h (x + (τ.im / 2 : ℝ) * I))
        = ∫ x : ℝ in -(1 / 2 : ℝ)..(1 / 2 : ℝ), h ((x - τ.re : ℝ) + (-(τ.im / 2) : ℝ) * I) := by
          refine intervalIntegral.integral_congr fun x _ => ?_
          rw [← h2.sub_eq]
          congr 1
          apply Complex.ext <;> simp
          ring
      _ = ∫ x : ℝ in -(1 / 2 : ℝ) - τ.re..(1 / 2 : ℝ) - τ.re,
            h (x + (-(τ.im / 2) : ℝ) * I) :=
          intervalIntegral.integral_comp_sub_right
            (fun x : ℝ => h (x + (-(τ.im / 2) : ℝ) * I)) τ.re
      _ = _ := by
          convert hper.intervalIntegral_add_eq (-(1 / 2 : ℝ) - τ.re) (-(1 / 2)) using 2 <;> ring
  rw [hline _ (by linarith) (by rw [abs_neg, abs_of_pos (by linarith)]),
    hline _ (by linarith) (by rw [abs_of_pos (by linarith)]),
    integral_kernel_of_neg (by linarith), integral_kernel_of_pos (by linarith), hshift] at hrect
  have hc0 : c = 0 := by linear_combination -hrect
  rw [hc, mul_eq_zero] at hc0
  exact hc0.resolve_left two_pi_I_ne_zero

/-- **No doubly periodic function has a single simple pole in a period parallelogram**: if the
periods are independent, the function is analytic off the lattice they span and near the origin is
`F z / z` with `F` analytic, then `F 0 = 0`. -/
theorem residue_eq_zero_of_periodic {f F : ℂ → ℂ} {ω₁ ω₂ : ℂ}
    (hω : LinearIndependent ℝ ![ω₁, ω₂]) (h1 : Function.Periodic f ω₁)
    (h2 : Function.Periodic f ω₂)
    (han : ∀ z, z ∉ AddSubgroup.closure ({ω₁, ω₂} : Set ℂ) → AnalyticAt ℂ f z)
    (hF : AnalyticAt ℂ F 0) (hpole : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = z⁻¹ * F z) : F 0 = 0 := by
  have hω1 : ω₁ ≠ 0 := fun e => by
    simpa [e] using (LinearIndependent.ne_zero (0 : Fin 2) hω)
  rw [LinearIndependent.pair_iff' hω1] at hω
  have him : (ω₂ / ω₁).im ≠ 0 := fun h => hω (ω₂ / ω₁).re (by
    rw [real_smul, show ((ω₂ / ω₁).re : ℂ) = ω₂ / ω₁ from Complex.ext rfl (by simp [h]),
      div_mul_cancel₀ _ hω1])
  set τ : ℂ := if 0 < (ω₂ / ω₁).im then ω₂ / ω₁ else -(ω₂ / ω₁) with hτ
  have hτim : 0 < τ.im := by
    rw [hτ]
    split_ifs with h
    · exact h
    · simpa using (not_lt.1 h).lt_of_ne him
  have hper : Function.Periodic (fun w => f (ω₁ * w)) τ := fun w => by
    rw [hτ]
    split_ifs
    · simp only [mul_add, mul_div_cancel₀ _ hω1]
      exact h2 _
    · simp only [mul_add, mul_neg, mul_div_cancel₀ _ hω1]
      exact h2.neg _
  have hmem : ∀ {m n : ℤ} {w : ℂ}, m • ω₁ + n • ω₂ = ω₁ * w → w.re = m + n * (ω₂ / ω₁).re ∧
      w.im = n * (ω₂ / ω₁).im := fun {m n w} e => by
    have hw : w = m + n * (ω₂ / ω₁) := by
      simp only [zsmul_eq_mul] at e
      field_simp
      linear_combination -e
    rw [hw]
    simp
  have h := residue_eq_zero_aux (h := fun w => f (ω₁ * w)) (G := fun w => F (ω₁ * w) / ω₁) hτim
    (fun w => by simp only [mul_add, mul_one]; exact h1 _) hper (fun w hw0 hre hwim => ?_)
    ((hF.comp_of_eq (by fun_prop) (mul_zero ω₁)).div analyticAt_const hω1) ?_
  · simpa [hω1] using h
  · refine (han _ fun hL => hw0 ?_).comp_of_eq (by fun_prop) rfl
    obtain ⟨m, n, e⟩ := AddSubgroup.mem_closure_pair.1 hL
    obtain ⟨hr, hi⟩ := hmem e
    have habs : |(ω₂ / ω₁).im| = τ.im := by
      rw [hτ]
      split_ifs with h
      · exact abs_of_pos h
      · simpa using abs_of_nonpos (not_lt.1 h)
    have hn : n = 0 := by
      rw [hi, abs_mul, habs] at hwim
      have : |(n : ℝ)| < 1 := by nlinarith
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    subst hn
    rw [hr] at hre
    simp only [Int.cast_zero, zero_mul, add_zero] at hre
    have hm : m = 0 := Int.abs_lt_one_iff.1 (by
      exact_mod_cast lt_of_le_of_lt hre (by norm_num : (1 / 2 : ℝ) < 1))
    subst hm
    simpa [hω1, eq_comm] using e
  · have ht : Tendsto (fun w => ω₁ * w) (𝓝[≠] (0 : ℂ)) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_const_mul ω₁).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with w hw; simpa [hω1] using hw)
    filter_upwards [ht.eventually hpole] with w hw
    rw [hw, mul_inv, div_eq_mul_inv]
    ring

end Complex
