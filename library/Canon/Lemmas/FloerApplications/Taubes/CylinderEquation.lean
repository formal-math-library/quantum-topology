/-
The Cauchy-Riemann operator with a real scalar potential is bijective on the admitted functions
of the cylinder.
-/
import Canon.FloerApplications.TaubesIsomorphism.EndOperator
import Canon.Lemmas.FloerApplications.Taubes.DampedEquation
import Canon.Lemmas.FloerApplications.Taubes.PeriodicFields
import Canon.Lemmas.FloerApplications.Taubes.CylinderEquation.Basic

/-!
# The equation `∂ₛ u + i ∂ₜ u + c u = f`

For real `c` the `n`-th mode of `u` satisfies `u' = (2π n - c) u + f`.  Off `2π ℤ` bounded
responses of the modes give a bounded solution for bounded `f`, and multiplication by `exp (a s)`
for small positive `a` carries this to admitted functions for every real `c`, as these decay on
the positive side.

## Main result

* `FarFloer.Taubes.existsUnique_cylinderFields`: bijectivity.
-/

open scoped ContDiff Topology
open Set Filter MeasureTheory

noncomputable section

namespace FarFloer.Taubes

/-- The exponent of the `n`-th mode. -/
def modeExponent (c : ℝ) (n : ℤ) : ℝ :=
  2 * Real.pi * n - c

/-- Off `2π ℤ` the exponents stay away from zero. -/
theorem exists_gap {c : ℝ} (hc : ∀ n : ℤ, c ≠ 2 * Real.pi * n) :
    ∃ ε > 0, ∀ n, ε ≤ |modeExponent c n| := by
  refine ⟨2 * Real.pi * |c / (2 * Real.pi) - round (c / (2 * Real.pi))|, ?_, fun n => ?_⟩
  · refine mul_pos Real.two_pi_pos (abs_pos.2 fun h => hc (round (c / (2 * Real.pi))) ?_)
    field_simp at h
    linarith
  · have e : modeExponent c n = 2 * Real.pi * ((n : ℝ) - c / (2 * Real.pi)) := by
      rw [modeExponent]; field_simp
    rw [e, abs_mul, abs_of_pos Real.two_pi_pos, abs_sub_comm (n : ℝ)]
    exact mul_le_mul_of_nonneg_left (round_le _ n) Real.two_pi_pos.le

/-- The exponents other than zero stay away from zero. -/
theorem exists_gap_of_ne_zero (c : ℝ) :
    ∃ ε > 0, ∀ n, modeExponent c n ≠ 0 → ε ≤ |modeExponent c n| := by
  by_cases hc : ∀ n : ℤ, c ≠ 2 * Real.pi * n
  · obtain ⟨ε, hε, h⟩ := exists_gap hc
    exact ⟨ε, hε, fun n _ => h n⟩
  push Not at hc
  obtain ⟨m, rfl⟩ := hc
  refine ⟨2 * Real.pi, Real.two_pi_pos, fun n hn => ?_⟩
  have e : modeExponent (2 * Real.pi * m) n = 2 * Real.pi * ((n - m : ℤ) : ℝ) := by
    rw [modeExponent]; push_cast; ring
  have h0 : n - m ≠ 0 := fun h => hn (by rw [e, h]; simp)
  rw [e, abs_mul, abs_of_pos Real.two_pi_pos]
  refine le_mul_of_one_le_right Real.two_pi_pos.le ?_
  exact_mod_cast Int.one_le_abs h0

theorem abs_modeExponent_le (c : ℝ) (n : ℤ) :
    |modeExponent c n| ≤ (2 * Real.pi + |c|) * (1 + |(n : ℝ)|) := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos Real.two_pi_pos]
  nlinarith [abs_nonneg c, abs_nonneg (n : ℝ), Real.two_pi_pos]

theorem le_abs_modeExponent (c : ℝ) (n : ℤ) :
    2 * (1 + |(n : ℝ)|) - (2 + |c|) ≤ |modeExponent c n| := by
  have h := abs_sub_abs_le_abs_sub (2 * Real.pi * (n : ℝ)) c
  rw [abs_mul, abs_of_pos Real.two_pi_pos] at h
  rw [modeExponent]
  nlinarith [abs_nonneg (n : ℝ), Real.two_le_pi]

/-- The powers `-3/2` of the exponents are summable. -/
theorem exists_sum_exponent_le {c : ℝ} (hc : ∀ n : ℤ, c ≠ 2 * Real.pi * n) :
    ∃ K : ℝ, ∀ F : Finset ℤ, ∑ n ∈ F, |modeExponent c n| ^ (-(3 / 2) : ℝ) ≤ K := by
  obtain ⟨ε, hε, hgap⟩ := exists_gap hc
  have hsum : Summable fun n : ℤ => |(n : ℝ)| ^ (-(3 / 2) : ℝ) :=
    Real.summable_abs_int_rpow (b := 3 / 2) (by norm_num)
  have h : Summable fun n : ℤ => |modeExponent c n| ^ (-(3 / 2) : ℝ) := by
    refine Summable.of_norm_bounded_eventually hsum ?_
    have hfin : {n : ℤ | ¬|c| + 1 ≤ |(n : ℝ)|}.Finite := by
      refine (Set.finite_Icc (-⌈|c| + 1⌉) ⌈|c| + 1⌉).subset fun n hn => ?_
      rw [mem_ofPred_eq, not_le] at hn
      have h1 := (abs_lt.1 hn)
      have h2 := Int.le_ceil (|c| + 1)
      exact ⟨by exact_mod_cast (by linarith : -((⌈|c| + 1⌉ : ℤ) : ℝ) ≤ (n : ℝ)),
        by exact_mod_cast (by linarith : (n : ℝ) ≤ ((⌈|c| + 1⌉ : ℤ) : ℝ))⟩
    filter_upwards [hfin.compl_mem_cofinite] with n hn
    simp only [mem_compl_iff, mem_ofPred_eq, not_not] at hn
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    refine Real.rpow_le_rpow_of_nonpos (by linarith [abs_nonneg c]) ?_ (by norm_num)
    linarith [le_abs_modeExponent c n, abs_nonneg (n : ℝ)]
  exact ⟨_, fun F => h.sum_le_tsum F fun n _ => Real.rpow_nonneg (abs_nonneg _) _⟩

/-- A bounded smooth function is the right-hand side of a bounded smooth solution. -/
theorem exists_bounded_solution {c M : ℝ} (hc : ∀ n : ℤ, c ≠ 2 * Real.pi * n) {f : ℝ → ℝ → ℂ}
    (hf : IsPeriodicField f) (hM : ∀ s t, ‖f s t‖ ≤ M) :
    ∃ v : ℝ → ℝ → ℂ, IsPeriodicField v ∧ (∃ B : ℝ, ∀ s t, ‖v s t‖ ≤ B) ∧
      ∀ s t, timeDerivative v s t + Complex.I * circleDerivative v s t + (c : ℂ) * v s t = f s t := by
  obtain ⟨ε, hε, hgap⟩ := exists_gap hc
  have hne : ∀ n, modeExponent c n ≠ 0 := fun n => abs_pos.1 (hε.trans_le (hgap n))
  let u : ℤ → ℝ → ℂ := fun n => response (modeExponent c n) (mode f n)
  have hb : ∀ n s, ‖mode f n s‖ ≤ M := fun n s => norm_mode_le (hM s) n
  have hsm : ∀ n, ContDiff ℝ ∞ (u n) := fun n =>
    contDiff_response (hne n) (contDiff_mode hf n) (hb n)
  have hode : ∀ n, deriv (u n) = fun s => (modeExponent c n : ℂ) * u n s + mode f n s := fun n =>
    funext fun s => (hasDerivAt_response (hne n) (contDiff_mode hf n).continuous (hb n) s).deriv
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have hzero : ∀ (k : ℕ) (R : ℝ), ∃ C : ℝ, ∀ (n : ℤ) (s : ℝ), |s| ≤ R →
      (1 + |(n : ℝ)|) ^ k * ‖u n s‖ ≤ C := fun k R => by
    obtain ⟨C, hC⟩ := exists_mode_le hf k (R + 1)
    refine ⟨max C 0 / ε + 2 * (M * (k.factorial * Real.exp ((2 + |c|) / 2))) / ε, fun n s hs => ?_⟩
    set L := |modeExponent c n| with hL
    have hL0 : 0 < L := hε.trans_le (hgap n)
    set P := (1 + |(n : ℝ)|) ^ k with hP
    have hP0 : 0 < P := by positivity
    have hint : ∀ r : ℝ, 0 < r →
        IntegrableOn (fun x => Real.exp (-r * x)) (Ioi 0) ∧
          ∫ x in Ioi (0 : ℝ), Real.exp (-r * x) = 1 / r := fun r hr =>
      ⟨exp_neg_integrableOn_Ioi 0 hr, by rw [integral_exp_mul_Ioi (neg_neg_of_pos hr)]; simp⟩
    have h : ‖u n s‖ ≤ ∫ x in Ioi (0 : ℝ), (max C 0 / P) * Real.exp (-L * x) +
        (M * Real.exp (-(L / 2))) * Real.exp (-(L / 2) * x) := by
      refine norm_response_le_of_le (hne n) (contDiff_mode hf n).continuous (hb n)
        (((hint L hL0).1.const_mul _).add ((hint _ (half_pos hL0)).1.const_mul _)) fun x hx => ?_
      rcases le_total x 1 with h1 | h1
      · refine le_add_of_le_of_nonneg ?_ (by positivity)
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [le_div_iff₀' hP0]
        refine (hC n _ ?_).trans (le_max_left C 0)
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, show |responseSign (modeExponent c n)| = 1 by
          unfold responseSign; split_ifs <;> simp, one_mul, abs_of_pos hx]
        linarith
      · refine le_add_of_nonneg_of_le (by positivity) ?_
        rw [mul_assoc, ← Real.exp_add, mul_comm M]
        refine mul_le_mul (Real.exp_le_exp.2 ?_) (hb n _) (norm_nonneg _) (Real.exp_pos _).le
        nlinarith
    rw [integral_add ((hint L hL0).1.const_mul _) ((hint _ (half_pos hL0)).1.const_mul _),
      integral_const_mul, integral_const_mul, (hint L hL0).2, (hint _ (half_pos hL0)).2] at h
    have he : P * Real.exp (-(L / 2)) ≤ k.factorial * Real.exp ((2 + |c|) / 2) := by
      have h1 := Real.pow_div_factorial_le_exp (x := 1 + |(n : ℝ)|) (by positivity) k
      rw [div_le_iff₀ (by positivity)] at h1
      refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
      rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      linarith [le_abs_modeExponent c n]
    calc P * ‖u n s‖
        ≤ P * (max C 0 / P * (1 / L) + M * Real.exp (-(L / 2)) * (1 / (L / 2))) := by gcongr
      _ = max C 0 / L + 2 * (M * (P * Real.exp (-(L / 2)))) / L := by field_simp
      _ ≤ max C 0 / ε + 2 * (M * (k.factorial * Real.exp ((2 + |c|) / 2))) / ε :=
          add_le_add (div_le_div_of_nonneg_left (le_max_right _ _) hε (hgap n))
            (div_le_div₀ (by positivity) (by gcongr) hε (hgap n))
  have hrapid : IsRapid u := by
    refine ⟨hsm, fun j => ?_⟩
    induction j with
    | zero => exact fun k R => by simpa using hzero k R
    | succ j ih =>
      intro k R
      obtain ⟨A, hA⟩ := ih (k + 1) R
      obtain ⟨D, hD⟩ := exists_iteratedDeriv_mode_le hf j k R
      refine ⟨(2 * Real.pi + |c|) * A + D, fun n s hs => ?_⟩
      rw [iteratedDeriv_succ', hode n, iteratedDeriv_fun_add
          ((contDiff_const.mul (hsm n)).of_le (by exact_mod_cast le_top)).contDiffAt
          ((contDiff_mode hf n).of_le (by exact_mod_cast le_top)).contDiffAt,
        iteratedDeriv_const_mul_field]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
      rw [mul_add, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine add_le_add ?_ (hD n s hs)
      calc (1 + |(n : ℝ)|) ^ k * (|modeExponent c n| * ‖iteratedDeriv j (u n) s‖)
          ≤ (1 + |(n : ℝ)|) ^ k *
              ((2 * Real.pi + |c|) * (1 + |(n : ℝ)|) * ‖iteratedDeriv j (u n) s‖) := by
            gcongr; exact abs_modeExponent_le c n
        _ = (2 * Real.pi + |c|) * ((1 + |(n : ℝ)|) ^ (k + 1) * ‖iteratedDeriv j (u n) s‖) := by
            ring
        _ ≤ (2 * Real.pi + |c|) * A := mul_le_mul_of_nonneg_left (hA n s hs) (by positivity)
  refine ⟨series u, hrapid.isPeriodicField_series, ?_, fun s t => ?_⟩
  · obtain ⟨K, hK⟩ := exists_sum_exponent_le hc
    refine ⟨K * Real.Gamma (3 / 2) + M ^ 2 * ((1 / ε) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2)),
      fun s t => ?_⟩
    refine le_of_tendsto ((hrapid.hasSum_series s t).norm) (Eventually.of_forall fun F => ?_)
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, norm_character, mul_one]
    exact sum_norm_response_le hε (fun n _ => hgap n) (fun n _ => (contDiff_mode hf n).continuous)
      (fun r => sum_sq_mode_le hf (hM r) F) (hK F) s
  · rw [hrapid.timeDerivative_series, hrapid.circleDerivative_series]
    have h := ((hrapid.deriv.hasSum_series s t).add
      ((hrapid.times.hasSum_series s t).mul_left Complex.I)).add
        ((hrapid.hasSum_series s t).mul_left (c : ℂ))
    refine h.unique ((hasSum_series_mode hf s t).congr_fun fun n => ?_)
    simp only [hode, modeExponent]
    push_cast
    linear_combination (2 * (Real.pi : ℂ) * n * u n s * character n t) * Complex.I_mul_I

/-- An exponential factor moves the potential. -/
theorem operator_exp_mul {v : ℝ → ℝ → ℂ} (hv : IsPeriodicField v) (b c s t : ℝ) :
    IsPeriodicField (fun s t => (Real.exp (b * s) : ℂ) * v s t) ∧
      timeDerivative (fun s t => (Real.exp (b * s) : ℂ) * v s t) s t +
          Complex.I * circleDerivative (fun s t => (Real.exp (b * s) : ℂ) * v s t) s t +
          (c : ℂ) * ((Real.exp (b * s) : ℂ) * v s t) =
        (Real.exp (b * s) : ℂ) * (timeDerivative v s t + Complex.I * circleDerivative v s t +
          ((c + b : ℝ) : ℂ) * v s t) := by
  have h1 : HasDerivAt (fun s' : ℝ => (Real.exp (b * s') : ℂ))
      ((Real.exp (b * s) : ℂ) * b) s := by
    simpa [-Complex.ofReal_exp] using ((hasDerivAt_id s).const_mul b).exp.ofReal_comp
  have e1 : timeDerivative (fun s t => (Real.exp (b * s) : ℂ) * v s t) s t =
      (Real.exp (b * s) : ℂ) * b * v s t + (Real.exp (b * s) : ℂ) * timeDerivative v s t :=
    (h1.fun_mul (hv.hasDerivAt_fst s t).differentiableAt.hasDerivAt).deriv
  have e2 : circleDerivative (fun s t => (Real.exp (b * s) : ℂ) * v s t) s t =
      (Real.exp (b * s) : ℂ) * circleDerivative v s t :=
    ((hv.hasDerivAt_snd s t).differentiableAt.hasDerivAt.const_mul _).deriv
  refine ⟨⟨(Complex.ofRealCLM.contDiff.comp
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst))).mul hv.smooth,
    fun s t => by simp only [hv.periodic s t]⟩, ?_⟩
  rw [e1, e2]
  push_cast
  ring

/-- An admitted function is a smooth one on the cylinder. -/
theorem isPeriodicField_of_mem {f : CylinderField} (hf : f ∈ cylinderFields) : IsPeriodicField f :=
  ⟨hf.1, hf.2.1⟩

/-- On smooth functions the operator with scalar potential is the sum of the three terms. -/
theorem cylinderOperator_scalar (c : ℝ) (u : CylinderField) (s t : ℝ) :
    cylinderOperator (fun _ _ => (c : ℂ) • ContinuousLinearMap.id ℝ ℂ) u s t =
      timeDerivative u s t + Complex.I * circleDerivative u s t + (c : ℂ) * u s t :=
  rfl

/-- A solution of the homogeneous equation that decays exponentially on the positive side and
grows slower than the gap on the negative one is zero. -/
theorem eq_zero_of_operator_eq_zero {c δ : ℝ}
    (hδ : ∀ n, modeExponent c n = 0 ∨ δ < |modeExponent c n|)
    {w : ℝ → ℝ → ℂ} (hw : IsPeriodicField w)
    (h : ∀ s t, timeDerivative w s t + Complex.I * circleDerivative w s t + (c : ℂ) * w s t = 0)
    {a b C : ℝ} (ha : 0 < a) (hb : 0 < b) (had : a ≤ δ) (hbd : b ≤ δ)
    (hC : ∀ s t, ‖w s t‖ ≤ C * (Real.exp (-a * s) + Real.exp (-b * s))) : w = 0 := by
  refine eq_zero_of_mode hw fun n => ?_
  set e := modeExponent c n with he
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC 0 0)
    simp at this
    linarith
  have hd : ∀ s, HasDerivAt (mode w n) ((e : ℂ) * mode w n s) s := fun s => by
    refine (hasDerivAt_mode hw n s).congr_deriv ?_
    have h1 : mode (timeDerivative w) n s =
        -Complex.I * mode (circleDerivative w) n s - (c : ℂ) * mode w n s := by
      have hi : ∀ g : ℝ → ℝ → ℂ, IsPeriodicField g →
          IntervalIntegrable (fun t => character (-n) t * g s t) volume 0 1 := fun g hg =>
        ((continuous_character _).mul (hg.continuous_right s)).intervalIntegrable _ _
      simp only [mode]
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub ((hi _ hw.circleDerivative).const_mul _)
          ((hi _ hw).const_mul _)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      linear_combination character (-n) t * h s t
    rw [h1, mode_circleDerivative hw, he, modeExponent]
    push_cast
    linear_combination (-(2 * (Real.pi : ℂ) * n * mode w n s)) * Complex.I_mul_I
  have hconst : ∀ s, (Real.exp (-e * s) : ℂ) * mode w n s = mode w n 0 := fun s => by
    have h1 : ∀ r : ℝ, HasDerivAt (fun r : ℝ => (Real.exp (-e * r) : ℂ) * mode w n r) 0 r :=
      fun r => by
        have hx := ((hasDerivAt_id r).const_mul (-e)).exp.ofReal_comp.fun_mul (hd r)
        refine hx.congr_deriv ?_
        simp only [id]
        push_cast
        ring
    simpa using is_const_of_deriv_eq_zero (fun r => (h1 r).differentiableAt)
      (fun r => (h1 r).deriv) s 0
  suffices h0 : mode w n 0 = 0 by
    intro s
    have h1 := hconst s
    rw [h0, mul_eq_zero] at h1
    exact h1.resolve_left (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')
  have hbound : ∀ s, ‖mode w n 0‖ ≤
      C * (Real.exp (-(a + e) * s) + Real.exp (-(b + e) * s)) := fun s => by
    rw [← hconst s, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left (norm_mode_le (hC s) n) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, mul_add, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  refine norm_eq_zero.1 (le_antisymm ?_ (norm_nonneg _))
  obtain ⟨σ, r, hr, hσa, hσb⟩ : ∃ σ r : ℝ, 0 < r ∧ r ≤ σ * (a + e) ∧ r ≤ σ * (b + e) := by
    rcases lt_or_ge e 0 with h0 | h0
    · refine ⟨-1, -e - δ, ?_, by linarith, by linarith⟩
      rcases hδ n with h1 | h1
      · exact absurd (he.trans h1) h0.ne
      · rw [← he, abs_of_neg h0] at h1
        linarith
    · exact ⟨1, min a b, lt_min ha hb, by linarith [min_le_left a b],
        by linarith [min_le_right a b]⟩
  have hlim : Tendsto (fun x : ℝ => C * (2 * Real.exp (-r * x))) atTop (𝓝 0) := by
    simpa [neg_mul] using
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)).const_mul
        2).const_mul C
  refine ge_of_tendsto hlim (eventually_atTop.2 ⟨0, fun x hx => (hbound (σ * x)).trans
    (mul_le_mul_of_nonneg_left ?_ hC0)⟩)
  rw [two_mul]
  exact add_le_add (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_le_exp.2 (by nlinarith))

/-- For every real `c` the operator `∂ₛ + i ∂ₜ + c` is bijective on the admitted functions, also
where the potential is degenerate. -/
theorem existsUnique_cylinderFields (c : ℝ) {f : CylinderField} (hf : f ∈ cylinderFields) :
    ∃! u, u ∈ cylinderFields ∧
      cylinderOperator (fun _ _ => (c : ℂ) • ContinuousLinearMap.id ℝ ℂ) u = f := by
  obtain ⟨ε, hε, hgap⟩ := exists_gap_of_ne_zero c
  obtain ⟨δ₀, hδ₀, hbd⟩ := exists_exp_bound hf
  set δ := min δ₀ (ε / 2) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (half_pos hε)
  have hδε : ∀ n, modeExponent c n = 0 ∨ δ < |modeExponent c n| := fun n =>
    or_iff_not_imp_left.2 fun h =>
      ((min_le_right _ _).trans_lt (half_lt_self hε)).trans_le (hgap n h)
  have hsol : ∀ a, 0 < a → a ≤ δ → ∃ u : ℝ → ℝ → ℂ, IsPeriodicField u ∧
      (∃ C : ℝ, ∀ s t, ‖u s t‖ ≤ C * Real.exp (-a * s)) ∧
      ∀ s t, timeDerivative u s t + Complex.I * circleDerivative u s t + (c : ℂ) * u s t =
        f s t := fun a ha had => by
    obtain ⟨C, hC⟩ := hbd a ha (had.trans (min_le_left _ _))
    have hne : ∀ n : ℤ, c - a ≠ 2 * Real.pi * n := fun n h => by
      have h2 : modeExponent c n = -a := by rw [modeExponent]; linarith
      rcases hδε n with h3 | h3
      · linarith
      · rw [h2, abs_neg, abs_of_pos ha] at h3
        linarith
    have hg := (operator_exp_mul (isPeriodicField_of_mem hf) a 0 0 0).1
    have hg' : ∀ s t, ‖(Real.exp (a * s) : ℂ) * f s t‖ ≤ C := fun s t => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine (mul_le_mul_of_nonneg_left (hC s t) (Real.exp_pos _).le).trans_eq ?_
      rw [mul_left_comm, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
    obtain ⟨v, hv, ⟨B, hB⟩, hv'⟩ := exists_bounded_solution hne hg hg'
    refine ⟨fun s t => (Real.exp (-a * s) : ℂ) * v s t, (operator_exp_mul hv (-a) 0 0 0).1,
      ⟨B, fun s t => ?_⟩, fun s t => ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hB s t) (Real.exp_pos _).le
    · rw [(operator_exp_mul hv (-a) c s t).2, ← sub_eq_add_neg, hv', ← mul_assoc,
        ← Complex.ofReal_mul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
        Complex.ofReal_one, one_mul]
  have huniq : ∀ u v : ℝ → ℝ → ℂ, IsPeriodicField u → IsPeriodicField v → ∀ a b : ℝ, 0 < a →
      0 < b → a ≤ δ → b ≤ δ → (∃ A : ℝ, ∀ s t, ‖u s t‖ ≤ A * Real.exp (-a * s)) →
      (∃ B : ℝ, ∀ s t, ‖v s t‖ ≤ B * Real.exp (-b * s)) →
      (∀ s t, timeDerivative u s t + Complex.I * circleDerivative u s t + (c : ℂ) * u s t =
        timeDerivative v s t + Complex.I * circleDerivative v s t + (c : ℂ) * v s t) → u = v := by
    intro u v hu hv a b ha hb had hbd' hA hB h
    obtain ⟨A, hA⟩ := hA
    obtain ⟨B, hB⟩ := hB
    refine sub_eq_zero.1 (eq_zero_of_operator_eq_zero hδε (w := u - v) ⟨hu.smooth.sub hv.smooth,
      fun s t => by simp only [Pi.sub_apply, hu.periodic s t, hv.periodic s t]⟩ (fun s t => ?_)
      (C := max (max A B) 0) ha hb had hbd' fun s t => ?_)
    · have e1 : timeDerivative (u - v) s t = timeDerivative u s t - timeDerivative v s t :=
        ((hu.hasDerivAt_fst s t).differentiableAt.hasDerivAt.sub
          (hv.hasDerivAt_fst s t).differentiableAt.hasDerivAt).deriv
      have e2 : circleDerivative (u - v) s t = circleDerivative u s t - circleDerivative v s t :=
        ((hu.hasDerivAt_snd s t).differentiableAt.hasDerivAt.sub
          (hv.hasDerivAt_snd s t).differentiableAt.hasDerivAt).deriv
      rw [e1, e2]
      simp only [Pi.sub_apply]
      linear_combination h s t
    · rw [mul_add]
      refine (norm_sub_le _ _).trans (add_le_add ((hA s t).trans ?_) ((hB s t).trans ?_))
      · exact mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_left _ _)) (Real.exp_pos _).le
      · exact mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_right _ _)) (Real.exp_pos _).le
  obtain ⟨u, hu, hub, hu'⟩ := hsol δ hδ le_rfl
  have hmem : u ∈ cylinderFields := mem_cylinderFields hu hδ fun a ha had => by
    obtain ⟨v, hv, hvb, hv'⟩ := hsol a ha had
    have h := huniq u v hu hv δ a hδ ha le_rfl had hub hvb fun s t => by rw [hu', hv']
    rwa [h]
  refine ⟨u, ⟨hmem, funext₂ fun s t => (cylinderOperator_scalar c u s t).trans (hu' s t)⟩,
    fun v hv => ?_⟩
  obtain ⟨δ₁, hδ₁, hvb⟩ := exists_exp_bound hv.1
  refine huniq v u (isPeriodicField_of_mem hv.1) hu (min δ₁ δ) δ (lt_min hδ₁ hδ) hδ
    (min_le_right _ _) le_rfl (hvb _ (lt_min hδ₁ hδ) (min_le_left _ _)) hub fun s t => ?_
  rw [hu', ← cylinderOperator_scalar, hv.2]

end FarFloer.Taubes

end
