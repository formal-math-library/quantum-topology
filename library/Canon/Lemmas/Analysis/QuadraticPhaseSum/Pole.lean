/-
Limits of exponential sums with a quadratic phase and the weights `1 / t`.
-/
import Canon.Lemmas.Analysis.QuadraticPhaseSum
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Quadratic phase sums with a simple pole

Let `e x = exp (2 π i x)` and `c ≠ 0`.  The sums `∑_{1 ≤ t ≤ T} e (a t + c t ^ 2 / r) / t` tend,
for `T → ∞` with `T ≤ r`, to the sum `- log (1 - e a)` of the series without the quadratic phase
when `a` is not an integer.  The difference of the sums at `a` and at `- a`, which is the principal
value at a pole, has a limit for every `a`.

## Main results

* `QuadraticPhaseSum.tendsto_sum_inv_mul`: the one-sided limit.
* `QuadraticPhaseSum.tendsto_sum_inv_mul_sub`: the limit of the difference of the two sides.
* `QuadraticPhaseSum.log_one_sub_sub`: the value of this limit.
-/

open Real Finset Filter
open scoped FourierTransform ComplexConjugate Topology

namespace QuadraticPhaseSum

/-- The bound for the sums of at most `r` terms, with the range starting anywhere. -/
theorem exists_norm_sum_range_shift_le {c : ℝ} (hc : c ≠ 0) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (a x : ℝ) (r n : ℕ), 0 < r → n ≤ r →
      ‖∑ t ∈ range n, (𝐞 (a * (x + t) + c * (x + t) ^ 2 / r) : ℂ)‖ ≤ C * √(r * (1 + log r)) := by
  obtain ⟨C, hC, h⟩ := exists_norm_sum_range_le hc
  refine ⟨C, hC, fun a x r n hr hn => ?_⟩
  have hshift : ∀ t : ℕ, (𝐞 (a * (x + t) + c * (x + t) ^ 2 / r) : ℂ) =
      (𝐞 (a * x + c * x ^ 2 / r) : ℂ) * 𝐞 ((a + 2 * c * x / r) * t + c * (t : ℝ) ^ 2 / r) := by
    intro t
    rw [← coe_fourierChar_add]
    congr 2
    ring
  simp_rw [hshift]
  rw [← mul_sum, norm_mul, Circle.norm_coe, one_mul]
  exact h _ r n hr hn

theorem tendsto_one_add_log_div : Tendsto (fun r : ℕ => (1 + log r) / r) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h' := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [add_div] using h'.add (h.comp tendsto_natCast_atTop_atTop)

theorem tendsto_sqrt_mul_one_add_log_div :
    Tendsto (fun r : ℕ => √(r * (1 + log r)) / r) atTop (𝓝 0) := by
  have h := tendsto_one_add_log_div.sqrt
  rw [sqrt_zero] at h
  refine h.congr' ((eventually_gt_atTop 0).mono fun r hr => ?_)
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have : (r : ℝ) * (1 + log r) = r ^ 2 * ((1 + log r) / r) := by field_simp
  simp only
  rw [this, sqrt_mul (sq_nonneg _), sqrt_sq hr.le, mul_div_cancel_left₀ _ hr.ne']

theorem coe_fourierChar_mul_natCast (a : ℝ) (n : ℕ) : (𝐞 (a * n) : ℂ) = (𝐞 a : ℂ) ^ n := by
  rw [mul_comm, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, Circle.coe_pow]

theorem one_sub_coe_fourierChar_mem_slitPlane {a : ℝ} (ha : (𝐞 a : ℂ) ≠ 1) :
    1 - (𝐞 a : ℂ) ∈ Complex.slitPlane := by
  set q : ℂ := (𝐞 a : ℂ) with hq
  have hn : q.re * q.re + q.im * q.im = 1 := by
    rw [← Complex.normSq_apply, hq, Circle.normSq_coe]
  refine Or.inl ?_
  rw [Complex.sub_re, Complex.one_re, sub_pos]
  by_contra h
  have hre : q.re = 1 := by nlinarith
  exact ha (Complex.ext hre (by rw [Complex.one_im]; nlinarith))

/-- The series `∑ e (a t) / t` for `e a ≠ 1`. -/
theorem tendsto_sum_inv_mul_fourierChar {a : ℝ} (ha : (𝐞 a : ℂ) ≠ 1) :
    Tendsto (fun n => ∑ t ∈ range n, (((t + 1 : ℕ) : ℝ)⁻¹ : ℂ) * (𝐞 (a * (t + 1 : ℕ)) : ℂ))
      atTop (𝓝 (-Complex.log (1 - (𝐞 a : ℂ)))) := by
  set q : ℂ := (𝐞 a : ℂ) with hqdef
  have hq : ‖q‖ = 1 := Circle.norm_coe _
  simp_rw [coe_fourierChar_mul_natCast, ← hqdef]
  have anti : Antitone fun t : ℕ => ((t + 1 : ℕ) : ℝ)⁻¹ := fun s t hst => by
    simp only
    gcongr
  have hzero : Tendsto (fun t : ℕ => ((t + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have bdd : ∀ n, ‖∑ t ∈ range n, q ^ (t + 1)‖ ≤ 2 / ‖q - 1‖ := fun n => by
    simp_rw [pow_succ', ← mul_sum, norm_mul, hq, one_mul]
    exact norm_geom_sum_le hq ha n
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete
    (anti.cauchySeq_series_mul_of_tendsto_zero_of_bounded hzero bdd)
  simp_rw [Complex.real_smul, Complex.ofReal_inv] at hl
  suffices l = -Complex.log (1 - q) from this ▸ hl
  have hA := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hl
  rw [tendsto_map'_iff] at hA
  refine tendsto_nhds_unique hA ?_
  have cont : Tendsto (fun x : ℝ => (x : ℂ)⁻¹ * -Complex.log (1 - q * x)) (𝓝[<] 1)
      (𝓝 (-Complex.log (1 - q))) := by
    have h1 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[<] 1) (𝓝 1) :=
      (Complex.continuous_ofReal.tendsto' 1 1 Complex.ofReal_one).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun x : ℝ => 1 - q * x) (𝓝[<] 1) (𝓝 (1 - q)) := by
      simpa using (h1.const_mul q).const_sub 1
    simpa using (h1.inv₀ one_ne_zero).mul
      ((h2.clog (one_sub_coe_fourierChar_mem_slitPlane ha)).neg)
  refine cont.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.1.ne'
  have hqx : ‖q * x‖ < 1 := by
    rw [norm_mul, hq, one_mul, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
    exact hx.2
  rw [Function.comp_apply, ← (Complex.hasSum_taylorSeries_neg_log' hqx).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  push_cast
  field_simp
  ring

/-- Terms with the weights `1 / (M + t + 1)`, by the bound of their partial sums. -/
theorem norm_sum_range_inv_mul_le {z : ℕ → ℂ} {B : ℝ} (hB0 : 0 ≤ B) (M n : ℕ)
    (hB : ∀ m ≤ n, ‖∑ t ∈ range m, z t‖ ≤ B) :
    ‖∑ t ∈ range n, (((M + t + 1 : ℕ) : ℝ)⁻¹ : ℂ) * z t‖ ≤ B * ((M + 1 : ℕ) : ℝ)⁻¹ := by
  cases n with
  | zero => simpa using by positivity
  | succ n =>
    refine (norm_sum_range_smul_le hB).trans_eq ?_
    congr 1
    have h : ∀ t : ℕ, ‖(((M + (t + 1) + 1 : ℕ) : ℝ)⁻¹ : ℂ) - (((M + t + 1 : ℕ) : ℝ)⁻¹ : ℂ)‖ =
        ((M + t + 1 : ℕ) : ℝ)⁻¹ - ((M + (t + 1) + 1 : ℕ) : ℝ)⁻¹ := by
      intro t
      rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg]
      exact sub_nonneg.2 (inv_anti₀ (by positivity) (by push_cast; linarith))
    simp_rw [h]
    rw [sum_range_sub' (fun t => ((M + t + 1 : ℕ) : ℝ)⁻¹), norm_inv, Complex.norm_real,
      Real.norm_natCast]
    simp

/-- The part of the sum before the phase becomes stationary. -/
theorem norm_sum_range_inv_mul_quadratic_le {a c δ : ℝ} (hδ : 0 < δ)
    (ha : ∀ k : ℤ, δ ≤ |a - k|) {r : ℕ} (hr : 0 < r) (K n : ℕ)
    (hsmall : |c| * (2 * (K + n : ℕ) + 1) / r ≤ δ / 2) (hn : n ≤ r) :
    ‖∑ t ∈ range n, (((K + t + 1 : ℕ) : ℝ)⁻¹ : ℂ) *
        (𝐞 (a * (K + t + 1 : ℕ) + c * ((K + t + 1 : ℕ) : ℝ) ^ 2 / r) : ℂ)‖ ≤
      2 / (δ * (K + 1 : ℕ)) + 2 * π * |c| / δ ^ 2 * ((1 + log r) / r) := by
  have hlog : 0 ≤ log r := log_natCast_nonneg r
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.2 hr
  cases n with
  | zero => simpa using by positivity
  | succ n =>
    simp_rw [show ∀ t, K + t + 1 = K + 1 + t by omega]
    refine (norm_sum_range_div_le (δ := δ / 2) (η := 2 * |c| / r) K.succ_pos (half_pos hδ)
      (by positivity) ?_ ?_).trans ?_
    · intro t ht k
      have e : a * (K + 1 + (t + 1) : ℕ) + c * ((K + 1 + (t + 1) : ℕ) : ℝ) ^ 2 / r -
          (a * (K + 1 + t : ℕ) + c * ((K + 1 + t : ℕ) : ℝ) ^ 2 / r) - k =
          a - k + c * (2 * (K + 1 + t : ℕ) + 1) / r := by
        push_cast
        ring
      rw [e]
      have h : |c * (2 * (K + 1 + t : ℕ) + 1) / r| ≤ δ / 2 := by
        refine le_trans ?_ hsmall
        rw [abs_div, abs_mul, Nat.abs_cast, abs_of_nonneg (by positivity : (0 : ℝ) ≤
          2 * ((K + 1 + t : ℕ) : ℝ) + 1)]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by norm_cast; omega) (abs_nonneg c)) hrpos.le
      have := abs_sub_abs_le_abs_sub (a - k) (-(c * (2 * (K + 1 + t : ℕ) + 1) / r))
      rw [sub_neg_eq_add, abs_neg] at this
      linarith [ha k]
    · intro t ht
      refine le_of_eq ?_
      rw [← abs_two, ← abs_mul, ← Nat.abs_cast (R := ℝ) r, ← abs_div, Nat.abs_cast]
      congr 1
      push_cast
      field_simp
      ring
    · have hH : ∑ t ∈ range n, ((K + 1 + t : ℕ) : ℝ)⁻¹ ≤ 1 + log r := by
        calc ∑ t ∈ range n, ((K + 1 + t : ℕ) : ℝ)⁻¹ ≤ ∑ t ∈ range n, ((t + 1 : ℕ) : ℝ)⁻¹ := by
              exact sum_le_sum fun t _ => inv_anti₀ (by positivity) (Nat.cast_le.2 (by omega))
          _ ≤ ∑ t ∈ range r, ((t + 1 : ℕ) : ℝ)⁻¹ :=
              sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun t _ _ => by positivity
          _ ≤ 1 + log r := le_of_eq_of_le (by simp [harmonic]) (harmonic_le_one_add_log r)
      calc _ ≤ 1 / (δ / 2 * (K + 1 : ℕ)) + π * (2 * |c| / r) / (4 * (δ / 2) ^ 2) * (1 + log r) :=
            by gcongr
        _ = _ := by field_simp; ring

/-- The one-sided limit at an `a` that is not an integer. -/
theorem tendsto_sum_inv_mul {a c : ℝ} (hc : c ≠ 0) (ha : (𝐞 a : ℂ) ≠ 1) {T : ℕ → ℕ}
    (hT : Tendsto T atTop atTop) (hTr : ∀ᶠ r in atTop, T r ≤ r) :
    Tendsto (fun r => ∑ t ∈ range (T r), (((t + 1 : ℕ) : ℝ)⁻¹ : ℂ) *
        (𝐞 (a * (t + 1 : ℕ) + c * ((t + 1 : ℕ) : ℝ) ^ 2 / r) : ℂ))
      atTop (𝓝 (-Complex.log (1 - (𝐞 a : ℂ)))) := by
  obtain ⟨C, hC, hWeyl⟩ := exists_norm_sum_range_shift_le hc
  set δ : ℝ := |a - round a| with hδdef
  have hδ : 0 < δ := abs_pos.2 fun h => ha (by
    rw [sub_eq_zero.1 h]; exact coe_fourierChar_intCast _)
  have hdist : ∀ k : ℤ, δ ≤ |a - k| := round_le a
  have hcpos : 0 < |c| := abs_pos.2 hc
  set η : ℝ := δ / (8 * |c|) with hηdef
  have hη : 0 < η := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK1, hK2⟩ : ∃ K : ℕ, dist (∑ t ∈ range K, (((t + 1 : ℕ) : ℝ)⁻¹ : ℂ) *
      (𝐞 (a * (t + 1 : ℕ)) : ℂ)) (-Complex.log (1 - (𝐞 a : ℂ))) < ε / 4 ∧
      2 / (δ * (K + 1 : ℕ)) < ε / 4 := by
    have h : Tendsto (fun K : ℕ => 2 / (δ * (K + 1 : ℕ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop hδ)
    exact ((Metric.tendsto_nhds.1 (tendsto_sum_inv_mul_fourierChar ha) _ (by positivity)).and
      (h.eventually_lt_const (by positivity))).exists
  have head : Tendsto (fun r : ℕ => ∑ t ∈ range K, (((t + 1 : ℕ) : ℝ)⁻¹ : ℂ) *
      (𝐞 (a * (t + 1 : ℕ) + c * ((t + 1 : ℕ) : ℝ) ^ 2 / r) : ℂ)) atTop
      (𝓝 (∑ t ∈ range K, (((t + 1 : ℕ) : ℝ)⁻¹ : ℂ) * (𝐞 (a * (t + 1 : ℕ)) : ℂ))) := by
    refine tendsto_finsetSum _ fun t _ => Tendsto.const_mul _ ?_
    refine ((continuous_subtype_val.comp Real.continuous_fourierChar).tendsto _).comp ?_
    simpa using ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop
      (c * ((t + 1 : ℕ) : ℝ) ^ 2)).const_add (a * (t + 1 : ℕ))
  have small : Tendsto (fun r : ℕ => 2 * π * |c| / δ ^ 2 * ((1 + log r) / r) +
      C / η * (√(r * (1 + log r)) / r)) atTop (𝓝 0) := by
    simpa using (tendsto_one_add_log_div.const_mul (2 * π * |c| / δ ^ 2)).add
      (tendsto_sqrt_mul_one_add_log_div.const_mul (C / η))
  refine eventually_atTop.1 ?_
  filter_upwards [hT.eventually_ge_atTop K, hTr, eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((K + 1 : ℕ) / η),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (4 * |c| / δ),
    Metric.tendsto_nhds.1 head _ (show 0 < ε / 4 by positivity),
    small.eventually_lt_const (show 0 < ε / 4 by positivity)]
    with r hKT hTle hr hrη hrc hhead hsmall
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.2 hr
  rw [div_le_iff₀' hη] at hrη
  rw [div_le_iff₀ hδ] at hrc
  set M : ℕ := min (T r) ⌊η * r⌋₊ with hM
  have hKM : K ≤ M := le_min hKT (Nat.le_floor (le_trans (by simp) hrη))
  have hMη : (M : ℝ) ≤ η * r :=
    le_trans (Nat.cast_le.2 (min_le_right _ _)) (Nat.floor_le (by positivity))
  have hMT : M ≤ T r := min_le_left _ _
  have htail : M ≠ T r → η * r ≤ (M + 1 : ℕ) := fun h => by
    have h' : M = ⌊η * r⌋₊ := (min_choice _ _).resolve_left h
    rw [h']
    push_cast
    exact (Nat.lt_floor_add_one _).le
  clear_value M
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hKM
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hMT
  rw [hj, sum_range_add, sum_range_add, dist_eq_norm]
  set ℓ := -Complex.log (1 - (𝐞 a : ℂ))
  set H := ∑ t ∈ range K, (((t + 1 : ℕ) : ℝ)⁻¹ : ℂ) *
    (𝐞 (a * (t + 1 : ℕ) + c * ((t + 1 : ℕ) : ℝ) ^ 2 / r) : ℂ)
  have hmid := norm_sum_range_inv_mul_quadratic_le (c := c) hδ hdist hr K i (by
    rw [div_le_iff₀ hrpos]
    have : η * (8 * |c|) = δ := by rw [hηdef]; field_simp
    nlinarith) (by omega)
  have htl : ‖∑ t ∈ range j, (((K + i + t + 1 : ℕ) : ℝ)⁻¹ : ℂ) *
      (𝐞 (a * (K + i + t + 1 : ℕ) + c * ((K + i + t + 1 : ℕ) : ℝ) ^ 2 / r) : ℂ)‖ ≤
        C / η * (√(r * (1 + log r)) / r) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have := log_natCast_nonneg r
      simpa using by positivity
    refine (norm_sum_range_inv_mul_le (B := C * √(r * (1 + log r))) (by positivity) (K + i) j
      fun m hm => ?_).trans ?_
    · refine le_of_eq_of_le (congrArg _ (sum_congr rfl fun t _ => ?_))
        (hWeyl a ((K + i + 1 : ℕ) : ℝ) r m hr (by omega))
      push_cast
      ring_nf
    · calc C * √(r * (1 + log r)) * ((K + i + 1 : ℕ) : ℝ)⁻¹
          ≤ C * √(r * (1 + log r)) * (η * r)⁻¹ := by
            gcongr
            exact htail (by omega)
        _ = _ := by field_simp
  calc _ ≤ ‖H - ℓ‖ + _ + _ := by
        rw [add_sub_right_comm, add_sub_right_comm H]
        exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ ‖H - ℓ‖ + (2 / (δ * (K + 1 : ℕ)) + 2 * π * |c| / δ ^ 2 * ((1 + log r) / r)) +
        C / η * (√(r * (1 + log r)) / r) := by gcongr
    _ < ε := by
        rw [← dist_eq_norm]
        have := dist_triangle H (∑ t ∈ range K, (((t + 1 : ℕ) : ℝ)⁻¹ : ℂ) *
          (𝐞 (a * (t + 1 : ℕ)) : ℂ)) ℓ
        linarith

/-- The principal value at a pole: the two sides differ by at most one term in length. -/
theorem tendsto_sum_inv_mul_sub {a c : ℝ} (hc : c ≠ 0) {S T : ℕ → ℕ}
    (hS : Tendsto S atTop atTop) (hST : ∀ᶠ r in atTop, S r ≤ T r ∧ T r ≤ S r + 1 ∧ T r ≤ r) :
    Tendsto (fun r =>
      (∑ t ∈ range (T r), (((t + 1 : ℕ) : ℝ)⁻¹ : ℂ) *
        (𝐞 (a * (t + 1 : ℕ) + c * ((t + 1 : ℕ) : ℝ) ^ 2 / r) : ℂ)) -
      ∑ t ∈ range (S r), (((t + 1 : ℕ) : ℝ)⁻¹ : ℂ) *
        (𝐞 (-a * (t + 1 : ℕ) + c * ((t + 1 : ℕ) : ℝ) ^ 2 / r) : ℂ))
      atTop (𝓝 (Complex.log (1 - (𝐞 (-a) : ℂ)) - Complex.log (1 - (𝐞 a : ℂ)))) := by
  have hinv : (𝐞 (-a) : ℂ) = (𝐞 a : ℂ)⁻¹ := by rw [AddChar.map_neg_eq_inv, Circle.coe_inv]
  by_cases ha : (𝐞 a : ℂ) = 1
  · have ha' : (𝐞 (-a) : ℂ) = 1 := by rw [hinv, ha, inv_one]
    simp only [ha, ha', sub_self]
    refine squeeze_zero_norm' ?_ ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
      (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hS)))
    filter_upwards [hST] with r ⟨h1, h2, _⟩
    have hterm : ∀ t : ℕ, (𝐞 (-a * (t + 1 : ℕ) + c * ((t + 1 : ℕ) : ℝ) ^ 2 / r) : ℂ) =
        𝐞 (a * (t + 1 : ℕ) + c * ((t + 1 : ℕ) : ℝ) ^ 2 / r) := by
      intro t
      rw [coe_fourierChar_add, coe_fourierChar_add, coe_fourierChar_mul_natCast,
        coe_fourierChar_mul_natCast, ha, ha']
    simp only [hterm, Function.comp_apply]
    rcases (show T r = S r ∨ T r = S r + 1 by omega) with h | h <;> rw [h]
    · rw [sub_self, norm_zero]
      positivity
    · rw [sum_range_succ, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, norm_inv,
        Complex.norm_real, Real.norm_natCast]
  · have ha' : (𝐞 (-a) : ℂ) ≠ 1 := by rw [hinv]; simpa using ha
    have hT : Tendsto T atTop atTop := tendsto_atTop_mono' _ (hST.mono fun r h => h.1) hS
    have := (tendsto_sum_inv_mul hc ha hT (hST.mono fun r h => h.2.2)).sub
      (tendsto_sum_inv_mul hc ha' hS (hST.mono fun r h => h.1.trans h.2.2))
    rwa [neg_sub_neg] at this

/-- The value of the principal value: the sawtooth function. -/
theorem log_one_sub_sub (a : ℝ) :
    Complex.log (1 - (𝐞 (-a) : ℂ)) - Complex.log (1 - (𝐞 a : ℂ)) =
      if Int.fract a = 0 then 0 else π * Complex.I * (1 - 2 * Int.fract a) := by
  have hfl : ∀ x : ℝ, (𝐞 x : ℂ) = 𝐞 (Int.fract x) := fun x => by
    rw [← coe_fourierChar_add_intCast (Int.fract x) ⌊x⌋, Int.fract_add_floor]
  rcases eq_or_ne (Int.fract a) 0 with h | h
  · rw [if_pos h, hfl a, hfl (-a), h, Int.fract_neg_eq_zero.2 h, sub_self]
  have key : ∀ x : ℝ, 0 < x → x < 1 → Complex.log (1 - (𝐞 x : ℂ)) =
      (log (2 * sin (π * x)) : ℂ) + ((π * x - π / 2 : ℝ) : ℂ) * Complex.I := by
    intro x h0 h1
    have hs : 0 < 2 * sin (π * x) :=
      mul_pos two_pos (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos h0)
        (mul_lt_of_lt_one_right pi_pos h1))
    have e : 1 - (𝐞 x : ℂ) =
        ((2 * sin (π * x) : ℝ) : ℂ) * Complex.exp (((π * x - π / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [Real.fourierChar_apply]
      apply Complex.ext
      · rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.re_ofReal_mul,
          Complex.exp_ofReal_mul_I_re, cos_sub_pi_div_two,
          show 2 * π * x = 2 * (π * x) by ring, cos_two_mul, cos_sq']
        ring
      · rw [Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, Complex.im_ofReal_mul,
          Complex.exp_ofReal_mul_I_im, sin_sub_pi_div_two,
          show 2 * π * x = 2 * (π * x) by ring, sin_two_mul]
        ring
    rw [e, Complex.log_ofReal_mul hs (Complex.exp_ne_zero _), Complex.log_exp]
    · rw [Complex.im_ofReal_mul, Complex.I_im]; nlinarith [mul_pos pi_pos h0]
    · rw [Complex.im_ofReal_mul, Complex.I_im]; nlinarith [pi_pos]
  have h0 : 0 < Int.fract a := lt_of_le_of_ne (Int.fract_nonneg a) h.symm
  have h1 := Int.fract_lt_one a
  rw [if_neg h, hfl a, hfl (-a), Int.fract_neg h, key _ h0 h1, key _ (by linarith) (by linarith),
    mul_sub π 1, mul_one, sin_pi_sub]
  push_cast
  ring

end QuadraticPhaseSum
