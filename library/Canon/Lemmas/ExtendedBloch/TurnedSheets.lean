import Canon.Lemmas.ExtendedBloch.Cut
import Canon.Lemmas.FurtherTheory.FlattenedBloch.Inversion

/-!
# The inversion formula on the Riemann surface of the dilogarithm

On the curve `exp a + exp b = 1` the value of the dilogarithm modulo `4 π²` satisfies the reflection
formula, which exchanges the two logarithms, and the inversion formula.  Together they give the
value at the logarithms of the other shapes of the same tetrahedron.

## Main results

* `RogersSheets.value_add_value_swap`: the reflection formula.
* `RogersSheets.value_add_value_inv`: the inversion formula.
* `RogersSheets.value_turn`: the value at the logarithms of the turned shape.
-/

noncomputable section

open Complex Filter Topology

open scoped Real

namespace RogersSheets

/-- The value at principal logarithms. -/
theorem value_log {z : ℂ} (h0 : z ≠ 0) (h1 : 1 - z ≠ 0) :
    value (log z, log (1 - z)) = (principal z : ℂ ⧸ periods) := by
  have h : (log z, log (1 - z)) ∈ curve := by simp [curve, exp_log h0, exp_log h1]
  rw [value_eq_mk_sheet h]
  congr 1
  simp only [sheet, principal, exp_log h0]
  ring

/-- The inversion formula over the upper half-plane. -/
theorem value_add_value_inv_of_pos {a b : ℂ} (h : exp a + exp b = 1) (hi : 0 < (exp a).im) :
    value (a, b) + value (-a, b - a + π * I) = ((π * I * a / 2 : ℂ) : ℂ ⧸ periods) := by
  have h0 := exp_ne_zero a
  have hb : exp b = 1 - exp a := exp_snd_eq (w := (a, b)) h
  have h1 : 1 - exp a ≠ 0 := hb ▸ exp_ne_zero b
  obtain ⟨p, hp⟩ := exp_eq_exp_iff_exists_int.1 (exp_log h0).symm
  obtain ⟨q, hq⟩ := exp_eq_exp_iff_exists_int.1 (hb.trans (exp_log h1).symm)
  have hl := FurtherTheory.FlattenedBlochGroup.log_one_sub_inv hi
  have hP := FurtherTheory.FlattenedBlochGroup.principal_add_principal_inv hi
  set z := exp a with hz
  have h1' : 1 - z⁻¹ ≠ 0 := fun h => h1 (by
    rw [sub_eq_zero] at h ⊢
    rw [← inv_inv z, ← h, inv_one])
  have hli : log z⁻¹ = -log z := log_inv _ (slitPlane_arg_ne_pi (Or.inr hi.ne'))
  have e1 := value_log h0 h1
  have e2 := value_log (inv_ne_zero h0) h1'
  rw [hli, hl] at e2
  have c1 : (log z, log (1 - z)) ∈ curve := by simp [curve, exp_log h0, exp_log h1]
  have c2 : (-log z, log (1 - z) - log z + π * I) ∈ curve := by
    simp [curve, ← hli, ← hl, exp_log (inv_ne_zero h0), exp_log h1']
  have f1 := value_add_periods c1 p q
  have f2 := value_add_periods c2 (-p) (q - p)
  rw [e1] at f1
  rw [e2] at f2
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self p
  have w1 : (a, b) = (log z + p * (2 * π * I), log (1 - z) + q * (2 * π * I)) := Prod.ext hp hq
  have w2 : (-a, b - a + π * I) = (-log z + ((-p : ℤ) : ℂ) * (2 * π * I),
      log (1 - z) - log z + π * I + ((q - p : ℤ) : ℂ) * (2 * π * I)) := by
    refine Prod.ext ?_ ?_
    · push_cast
      linear_combination -hp
    · push_cast
      linear_combination hq - hp
  rw [w1, w2]
  simp only at f1 f2 ⊢
  rw [f1, f2, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add]
  refine mk_eq_mk r ?_
  have hr' : (p : ℂ) * (p + 1) = r + r := by exact_mod_cast hr
  rw [hp]
  push_cast
  linear_combination hP + 2 * (π : ℂ) ^ 2 * hr' - 2 * (π : ℂ) ^ 2 * p * I_sq

/-- The reflection formula on the whole curve. -/
theorem value_add_value_swap {a b : ℂ} (h : exp a + exp b = 1) :
    value (a, b) + value (b, a) = ((-((π : ℂ) ^ 2 / 6) : ℂ) : ℂ ⧸ periods) := by
  have h' : exp b + exp a = 1 := (add_comm _ _).trans h
  rcases mem_slitPlane_or (exp a) with hs | hs
  · rw [← exp_snd_eq (w := (a, b)) h] at hs
    rw [value_eq_sheet_swap (w := (b, a)) h' hs, value_eq_mk_sheet (w := (a, b)) h,
      ← QuotientAddGroup.mk_add]
    congr 1
    simp
  · rw [value_eq_sheet_swap (w := (a, b)) h hs, value_eq_mk_sheet (w := (b, a)) h',
      ← QuotientAddGroup.mk_add]
    congr 1
    simp

/-- The inversion of a point of the curve. -/
theorem exp_inv_mem {a b : ℂ} (h : exp a + exp b = 1) : exp (-a) + exp (b - a + π * I) = 1 := by
  rw [exp_add, exp_pi_mul_I, exp_sub, exp_neg, exp_snd_eq (w := (a, b)) h]
  have := exp_ne_zero a
  field_simp
  ring

/-- The inversion formula off the real axis. -/
theorem value_add_value_inv_of_ne {a b : ℂ} (h : exp a + exp b = 1) (hi : (exp a).im ≠ 0) :
    value (a, b) + value (-a, b - a + π * I) = ((π * I * a / 2 : ℂ) : ℂ ⧸ periods) := by
  rcases hi.lt_or_gt with hi | hi
  · have hi' : 0 < (exp (-a)).im := by
      rw [exp_neg, inv_im]
      exact div_pos (neg_pos.2 hi) (normSq_pos.2 (exp_ne_zero a))
    have h1 := value_add_value_inv_of_pos (exp_inv_mem h) hi'
    have h2 := value_add_periods (w := (a, b)) h 0 1
    have e : (-(-a), b - a + π * I - -a + π * I) =
        (a + ((0 : ℤ) : ℂ) * (2 * π * I), b + ((1 : ℤ) : ℂ) * (2 * π * I)) := by
      refine Prod.ext ?_ ?_
      · simp
      · push_cast
        ring
    rw [e] at h1
    simp only at h2
    rw [h2] at h1
    rw [← add_assoc, add_comm (value (-a, _))] at h1
    rw [eq_sub_of_add_eq h1, ← QuotientAddGroup.mk_sub]
    congr 1
    push_cast
    ring
  · exact value_add_value_inv_of_pos h hi

/-- **The inversion formula** on the whole curve. -/
theorem value_add_value_inv {a b : ℂ} (h : exp a + exp b = 1) :
    value (a, b) + value (-a, b - a + π * I) = ((π * I * a / 2 : ℂ) : ℂ ⧸ periods) := by
  by_cases hi : (exp a).im ≠ 0
  · exact value_add_value_inv_of_ne h hi
  rw [not_not] at hi
  have h1 : 1 - exp a ≠ 0 := exp_snd_eq (w := (a, b)) h ▸ exp_ne_zero b
  have hx : (exp a).re ≠ 0 := fun hr => exp_ne_zero a (Complex.ext hr hi)
  let γ : ℝ → ℂ × ℂ := fun ε => (a + ε * I, b + log ((1 - exp (a + ε * I)) / (1 - exp a)))
  have h0 : γ 0 = (a, b) := by simp [γ, div_self h1]
  have hγ : ContinuousAt γ 0 := by
    refine (by fun_prop : ContinuousAt (fun ε : ℝ => a + ε * I) 0).prodMk
      (continuousAt_const.add (ContinuousAt.clog (by fun_prop) ?_))
    simp [div_self h1]
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, exp (γ ε).1 + exp (γ ε).2 = 1 ∧ (exp (γ ε).1).im ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
    have him : (exp (a + ε * I)).im ≠ 0 := by
      rw [exp_add, mul_im, exp_ofReal_mul_I_im, exp_ofReal_mul_I_re, hi, zero_mul, add_zero]
      exact mul_ne_zero hx (Real.sin_pos_of_mem_Ioo hε).ne'
    have h2 : 1 - exp (a + ε * I) ≠ 0 := fun h => him (by
      rw [← sub_eq_zero.1 h, one_im])
    refine ⟨?_, him⟩
    simp only [γ]
    rw [exp_add b, exp_log (div_ne_zero h2 h1), exp_snd_eq (w := (a, b)) h, mul_div_cancel₀ _ h1]
    ring
  have hγ' : Tendsto γ (𝓝[>] 0) (𝓝 (a, b)) := h0 ▸ hγ.tendsto.mono_left nhdsWithin_le_nhds
  have t1 : Tendsto (fun ε => value (γ ε)) (𝓝[>] 0) (𝓝 (value (a, b))) :=
    (continuousOn_value (a, b) h).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hγ' (hev.mono fun ε hε => hε.1))
  have t2 : Tendsto (fun ε => value (-(γ ε).1, (γ ε).2 - (γ ε).1 + π * I)) (𝓝[>] 0)
      (𝓝 (value (-a, b - a + π * I))) := by
    refine (continuousOn_value (-a, b - a + π * I) (exp_inv_mem h)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (hev.mono fun ε hε => exp_inv_mem hε.1))
    exact ((by fun_prop : Continuous fun w : ℂ × ℂ => (-w.1, w.2 - w.1 + π * I)).tendsto
      (a, b)).comp hγ'
  have t3 : Tendsto (fun ε => ((π * I * (γ ε).1 / 2 : ℂ) : ℂ ⧸ periods)) (𝓝[>] 0)
      (𝓝 ((π * I * a / 2 : ℂ) : ℂ ⧸ periods)) :=
    (continuous_quotient_mk'.tendsto _).comp
      (((by fun_prop : Continuous fun w : ℂ × ℂ => π * I * w.1 / 2).tendsto (a, b)).comp hγ')
  have := t2Space_quotient
  exact tendsto_nhds_unique (t1.add t2)
    (t3.congr' (hev.mono fun ε hε => (value_add_value_inv_of_ne hε.1 hε.2).symm))

/-- **The formula of the turned shape**: the value at the logarithms of `z''` and `z'` in place of
those of `1 / z` and `z''`. -/
theorem value_turn {a b : ℂ} (h : exp a + exp b = 1) :
    value (-b, π * I + a - b) =
      value (a, b) + ((π * I * b / 2 + π ^ 2 / 6 : ℂ) : ℂ ⧸ periods) := by
  have h1 := value_add_value_inv ((add_comm _ _).trans h : exp b + exp a = 1)
  have h2 := value_add_value_swap h
  rw [show π * I + a - b = a - b + π * I by ring, eq_sub_of_add_eq' h1,
    eq_sub_of_add_eq' h2, sub_sub_eq_add_sub, QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg]
  abel

end RogersSheets

end
