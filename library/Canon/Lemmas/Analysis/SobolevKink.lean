/-
Functions with a kink of order `k` along a hyperplane have square integrable derivatives up to the
order `k`, and no more.
-/
import Canon.Lemmas.Analysis.IteratedDifference
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Kinks and Sobolev spaces

For a linear form `ℓ` which is not zero the function `ℓ ^ k` on the half space `ℓ > 0`, extended by
zero, lies in the Sobolev space `L²_k` over bounded sets and not in `L²_{k+1}`.

## Main results

* `Analysis.SobolevKink.tendsto_lintegral_smoothKink`: smooth functions that tend to it are a Cauchy
  sequence in `L²_k`.
* `Analysis.SobolevKink.false_of_tendsto`: it is no limit of smooth functions that are bounded in
  `L²_{k+1}`.
-/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Analysis.SobolevKink

/-- The function `s ^ k` for `s > 0`, with a kink of order `k` at zero. -/
def kink (k : ℕ) (s : ℝ) : ℝ := if 0 < s then s ^ k else 0

/-- Smooth functions that tend to `kink k`. -/
def smoothKink (k n : ℕ) (s : ℝ) : ℝ := Real.smoothTransition ((n + 1) * s) * s ^ k

theorem contDiff_smoothKink (k n : ℕ) : ContDiff ℝ ∞ (smoothKink k n) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul (contDiff_id.pow k)

/-- Near each number other than zero the functions are constant for large `n`. -/
theorem eventually_smoothKink_eq (k : ℕ) {s : ℝ} (hs : s ≠ 0) :
    ∀ᶠ n in atTop, smoothKink k n =ᶠ[𝓝 s] kink k := by
  rcases hs.lt_or_gt with h | h
  · refine .of_forall fun n => ?_
    filter_upwards [Iio_mem_nhds h] with r hr
    rw [smoothKink, kink, if_neg (not_lt.2 (le_of_lt hr)),
      Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (le_of_lt hr)), zero_mul]
  · obtain ⟨N, hN⟩ := exists_nat_gt (2 / s)
    filter_upwards [eventually_ge_atTop N] with n hn
    filter_upwards [Ioi_mem_nhds (half_lt_self h)] with r hr
    have hr : s / 2 < r := hr
    have h1 : 1 ≤ (n + 1) * r := by
      have h2 : 2 < N * s := (div_lt_iff₀ h).1 hN
      have h3 : (N : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    rw [smoothKink, kink, if_pos ((half_pos h).trans hr), Real.smoothTransition.one_of_one_le h1,
      one_mul]

/-- The derivatives up to the order `k` have bounds that do not depend on `n`. -/
theorem exists_iteratedDeriv_smoothKink_le {j k : ℕ} (hj : j ≤ k) :
    ∃ c : ℝ, ∀ n s, |iteratedDeriv j (smoothKink k n) s| ≤ c * (1 + |s|) ^ (k - j) := by
  have h0 : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition s * s ^ k :=
    Real.smoothTransition.contDiff.mul (contDiff_id.pow k)
  have hj' : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  obtain ⟨c, hc⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((h0.continuous_iteratedDeriv j hj').continuousOn)
  set b : ℝ := max c (k.descFactorial j)
  have hb : 0 ≤ b := (Nat.cast_nonneg _).trans (le_max_right _ _)
  have h1 (s : ℝ) : |iteratedDeriv j (fun s : ℝ => Real.smoothTransition s * s ^ k) s| ≤
      b * (1 + |s|) ^ (k - j) := by
    have h2 : 1 ≤ (1 + |s|) ^ (k - j) := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg s))
    by_cases h : s ∈ Icc (0 : ℝ) 1
    · exact ((hc s h).trans (le_max_left _ _)).trans (le_mul_of_one_le_right hb h2)
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with h | h
    · have e : (fun s : ℝ => Real.smoothTransition s * s ^ k) =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h] with r hr
        rw [Real.smoothTransition.zero_of_nonpos (le_of_lt hr), zero_mul]
      rw [e.iteratedDeriv_eq, iteratedDeriv_const]
      split_ifs <;> simpa using mul_nonneg hb (zero_le_one.trans h2)
    · have e : (fun s : ℝ => Real.smoothTransition s * s ^ k) =ᶠ[𝓝 s] fun s => s ^ k := by
        filter_upwards [Ioi_mem_nhds h] with r hr
        rw [Real.smoothTransition.one_of_one_le (le_of_lt hr), one_mul]
      rw [e.iteratedDeriv_eq, iteratedDeriv_pow, abs_mul, abs_pow, Nat.abs_cast]
      exact mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (abs_nonneg s) (by linarith) _)
        (by positivity) hb
  refine ⟨b, fun n s => ?_⟩
  have hn : (0 : ℝ) < n + 1 := by positivity
  have e : smoothKink k n = fun s => ((n + 1 : ℝ) ^ k)⁻¹ *
      (fun s : ℝ => Real.smoothTransition s * s ^ k) ((n + 1) * s) := funext fun s => by
    simp only [smoothKink, mul_pow]
    field_simp
  rw [e, iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul (h0.of_le hj'), abs_mul,
    abs_mul, abs_inv, abs_pow, abs_pow, abs_of_pos hn]
  have h2 : (1 + |(n + 1) * s|) ^ (k - j) ≤ (n + 1 : ℝ) ^ (k - j) * (1 + |s|) ^ (k - j) := by
    rw [← mul_pow, abs_mul, abs_of_pos hn]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [n.cast_nonneg (α := ℝ)]) _
  calc ((n + 1 : ℝ) ^ k)⁻¹ * ((n + 1) ^ j * |iteratedDeriv j (fun s : ℝ =>
        Real.smoothTransition s * s ^ k) ((n + 1) * s)|)
      ≤ ((n + 1 : ℝ) ^ k)⁻¹ * ((n + 1) ^ j * (b * ((n + 1) ^ (k - j) * (1 + |s|) ^ (k - j)))) := by
        gcongr
        exact (h1 _).trans (mul_le_mul_of_nonneg_left h2 hb)
    _ = (((n + 1 : ℝ) ^ k)⁻¹ * ((n + 1) ^ j * (n + 1) ^ (k - j))) * (b * (1 + |s|) ^ (k - j)) := by
        ring
    _ = _ := by
        rw [← pow_add, Nat.add_sub_cancel' hj, inv_mul_cancel₀ (by positivity), one_mul]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] (ℓ : E →L[ℝ] ℝ) {j k : ℕ}

/-- On compact sets the derivatives up to the order `k` have bounds that do not depend on `n`. -/
theorem exists_iteratedFDeriv_smoothKink_le (hj : j ≤ k) {K : Set E} (hK : IsCompact K) :
    ∃ c : ℝ, ∀ n, ∀ p ∈ K, ‖iteratedFDeriv ℝ j (fun q => smoothKink k n (ℓ q)) p‖ ≤ c := by
  obtain ⟨c, hc⟩ := exists_iteratedDeriv_smoothKink_le hj
  obtain ⟨b, hb⟩ := hK.exists_bound_of_continuousOn ℓ.continuous.continuousOn
  refine ⟨|c| * (1 + b) ^ (k - j) * ‖ℓ‖ ^ j, fun n p hp => ?_⟩
  have e : (fun q => smoothKink k n (ℓ q)) = smoothKink k n ∘ ℓ := rfl
  rw [e, ℓ.iteratedFDeriv_comp_right ((contDiff_smoothKink k n).of_le (m := j)
    (by exact_mod_cast le_top)) p le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  gcongr
  refine (hc n _).trans (mul_le_mul (le_abs_self c) ?_ (by positivity) (abs_nonneg c))
  exact pow_le_pow_left₀ (by positivity) (add_le_add_right (hb p hp) 1) _

variable {ℓ} {v : E} [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Thin slabs beside a hyperplane have at least the volume of their width. -/
theorem measure_inter_le_mul (hv : ℓ v = 1) {N : ℕ} (hN : 0 < N) :
    μ (Metric.closedBall 0 ‖v‖ ∩ ℓ ⁻¹' Ioc (-1) 0) ≤
      N * μ (Metric.closedBall 0 (2 * ‖v‖) ∩ ℓ ⁻¹' Ioc (-(2 / N)) (-(1 / N))) := by
  set S := Metric.closedBall 0 (2 * ‖v‖) ∩ ℓ ⁻¹' Ioc (-(2 / N : ℝ)) (-(1 / N))
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h1 : Metric.closedBall 0 ‖v‖ ∩ ℓ ⁻¹' Ioc (-1) 0 ⊆
      ⋃ i ∈ Finset.range N, (fun p => p + ((i - 1) / N : ℝ) • v) ⁻¹' S := by
    rintro p ⟨hp, hp1, hp0⟩
    have h2 : 0 ≤ -ℓ p * N := mul_nonneg (neg_nonneg.2 hp0) hN'.le
    have h3 := Nat.floor_le h2
    have h4 := Nat.lt_floor_add_one (-ℓ p * N)
    set i := ⌊-ℓ p * N⌋₊
    have h5 : (i : ℝ) < N := by nlinarith
    have h6 : i + 1 ≤ N := Nat.succ_le_of_lt (by exact_mod_cast h5)
    have h7 : (i + 1 : ℝ) ≤ N := by exact_mod_cast h6
    refine mem_iUnion₂.2 ⟨i, Finset.mem_range.2 (by exact_mod_cast h5), ?_, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff] at hp ⊢
      refine (norm_add_le _ _).trans ((add_le_add hp ?_).trans_eq (two_mul _).symm)
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_of_le_one_left (norm_nonneg v) (abs_le.2 ⟨?_, ?_⟩)
      · rw [le_div_iff₀ hN']
        have : (1 : ℝ) ≤ N := by exact_mod_cast hN
        linarith [i.cast_nonneg (α := ℝ)]
      · rw [div_le_one hN']
        linarith
    · rw [map_add, map_smul, hv, smul_eq_mul, mul_one, ← neg_div, div_lt_iff₀ hN', add_mul,
        div_mul_cancel₀ _ hN'.ne']
      linarith
    · rw [map_add, map_smul, hv, smul_eq_mul, mul_one, ← neg_div, le_div_iff₀ hN', add_mul,
        div_mul_cancel₀ _ hN'.ne']
      linarith
  refine (measure_mono h1).trans ((measure_biUnion_finset_le _ _).trans_eq ?_)
  simp only [measure_preimage_add_right, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

variable [FiniteDimensional ℝ E]

/-- A hyperplane is a null set. -/
theorem ae_ne_zero (hℓ : ℓ ≠ 0) : ∀ᵐ p ∂μ, ℓ p ≠ 0 := by
  refine measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_submodule μ ℓ.ker fun h => hℓ ?_)
  exact ContinuousLinearMap.ext fun p => (LinearMap.mem_ker (f := ℓ.toLinearMap)).1
    (h ▸ Submodule.mem_top)

/-- **Kinks of order `k`** have square integrable derivatives up to the order `k`: smooth functions
that tend to them are a Cauchy sequence with these derivatives. -/
theorem tendsto_lintegral_smoothKink (hℓ : ℓ ≠ 0) (hj : j ≤ k) {χ : E → F}
    (hχ : ContDiff ℝ ∞ χ) {T : Set E} (hT : IsClosed T) (hTχ : IsCompact (T ∩ tsupport χ)) :
    Tendsto (fun n : ℕ × ℕ => ∫⁻ p in T, ‖iteratedFDeriv ℝ j (fun q =>
      (smoothKink k n.1 (ℓ q) - smoothKink k n.2 (ℓ q)) • χ q) p‖ₑ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hi (i : ℕ) : (i : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  have hs (n : ℕ) : ContDiff ℝ ∞ fun q => smoothKink k n (ℓ q) :=
    (contDiff_smoothKink k n).comp ℓ.contDiff
  have hd (n : ℕ × ℕ) : ContDiff ℝ ∞ fun q => smoothKink k n.1 (ℓ q) - smoothKink k n.2 (ℓ q) :=
    (hs _).sub (hs _)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ n : ℕ × ℕ, ∀ p ∈ T ∩ tsupport χ, ‖iteratedFDeriv ℝ j (fun q =>
      (smoothKink k n.1 (ℓ q) - smoothKink k n.2 (ℓ q)) • χ q) p‖ ≤ c := by
    choose! b hb using fun (i : ℕ) (h : i ≤ k) => exists_iteratedFDeriv_smoothKink_le ℓ h hTχ
    choose a ha using fun i : ℕ => hTχ.exists_bound_of_continuousOn
      (hχ.continuous_iteratedFDeriv (hi i)).continuousOn
    refine ⟨∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (b i + b i) * a (j - i),
      fun n p hp => (norm_iteratedFDeriv_smul_le (hd n) hχ p (hi j)).trans ?_⟩
    refine Finset.sum_le_sum fun i hij => ?_
    have h1 := hb i ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hij)).trans hj)
    have h2 : ‖iteratedFDeriv ℝ i (fun q => smoothKink k n.1 (ℓ q) - smoothKink k n.2 (ℓ q)) p‖ ≤
        b i + b i := by
      have e := iteratedFDeriv_sub_apply (x := p) ((hs n.1).of_le (hi i)).contDiffAt
        ((hs n.2).of_le (hi i)).contDiffAt
      exact (congrArg norm e).trans_le ((norm_sub_le _ _).trans (add_le_add (h1 _ p hp)
        (h1 _ p hp)))
    exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) (ha _ p hp)
      (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans h2))
  have hlim := tendsto_lintegral_filter_of_dominated_convergence (μ := μ.restrict T)
    (l := (atTop : Filter (ℕ × ℕ))) (F := fun n p => ‖iteratedFDeriv ℝ j (fun q =>
      (smoothKink k n.1 (ℓ q) - smoothKink k n.2 (ℓ q)) • χ q) p‖ₑ ^ 2) (f := fun _ => 0)
    ((T ∩ tsupport χ).indicator fun _ => ENNReal.ofReal c ^ 2) ?_ ?_ ?_ ?_
  · simpa using hlim
  · exact .of_forall fun n => ((ENNReal.continuous_pow 2).comp
      (((hd n).smul hχ).continuous_iteratedFDeriv (hi j)).enorm).measurable
  · refine .of_forall fun n => (ae_restrict_iff' hT.measurableSet).2 (.of_forall fun p hp => ?_)
    by_cases h : p ∈ tsupport χ
    · rw [indicator_of_mem (show p ∈ T ∩ tsupport χ from ⟨hp, h⟩), ← ofReal_norm]
      exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hc n p ⟨hp, h⟩)) 2
    · have h1 : (fun q => (smoothKink k n.1 (ℓ q) - smoothKink k n.2 (ℓ q)) • χ q) =ᶠ[𝓝 p]
          fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h] with q hq
        rw [hq, Pi.zero_apply, smul_zero]
      rw [(h1.iteratedFDeriv ℝ j).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply,
        ← ofReal_norm, norm_zero, ENNReal.ofReal_zero, zero_pow two_ne_zero]
      exact zero_le
  · rw [lintegral_indicator_const hTχ.measurableSet]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (ne_top_of_le_ne_top hTχ.measure_lt_top.ne (Measure.restrict_apply_le _ _))
  · filter_upwards [ae_restrict_of_ae (ae_ne_zero μ hℓ)] with p hp
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_smoothKink_eq k hp)
    filter_upwards [eventually_ge_atTop (N, N)] with n hn
    have h1 : (fun q => (smoothKink k n.1 (ℓ q) - smoothKink k n.2 (ℓ q)) • χ q) =ᶠ[𝓝 p]
        fun _ => 0 := by
      filter_upwards [ℓ.continuous.continuousAt.eventually (hN n.1 hn.1),
        ℓ.continuous.continuousAt.eventually (hN n.2 hn.2)] with q h1 h2
      rw [h1, h2, sub_self, zero_smul]
    rw [(h1.iteratedFDeriv ℝ j).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply,
      ← ofReal_norm, norm_zero, ENNReal.ofReal_zero, zero_pow two_ne_zero]

/-- Repeated differences of order `k + 1` see the kink of order `k`. -/
theorem abs_fwdDiff_iter_kink (k : ℕ) {h s : ℝ} (hs : s ∈ Ioc (-h) 0) :
    |∑ i ∈ Finset.range (k + 2), (-1) ^ (k + 1 - i) * ((k + 1).choose i : ℝ) *
      kink k (s + i * h)| = |s| ^ k := by
  have hh : 0 < h := neg_neg_iff_pos.1 (hs.1.trans_le hs.2)
  have h1 : ∑ i ∈ Finset.range (k + 2), (-1) ^ (k + 1 - i) * ((k + 1).choose i : ℝ) *
      (s + i * h) ^ k = 0 := by
    have h2 := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) k.lt_succ_self) (s / h)
    rw [fwdDiff_iter_eq_sum_shift] at h2
    have h3 := congrArg (h ^ k * ·) h2
    simp only [Pi.zero_apply, mul_zero, Finset.mul_sum] at h3
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h3
    have h4 : s + i * h = h * (s / h + i • (1 : ℝ)) := by
      rw [nsmul_eq_mul, mul_one]
      field_simp
    rw [h4, mul_pow, zsmul_eq_mul]
    push_cast
    ring
  rw [Finset.sum_range_succ'] at h1 ⊢
  have h2 : kink k (s + (0 : ℕ) * h) = 0 := by
    rw [Nat.cast_zero, zero_mul, add_zero, kink, if_neg (not_lt.2 hs.2)]
  have h3 (i : ℕ) : kink k (s + (i + 1 : ℕ) * h) = (s + (i + 1 : ℕ) * h) ^ k := by
    rw [kink, if_pos]
    push_cast
    nlinarith [hs.1, mul_nonneg i.cast_nonneg hh.le]
  simp only [h3, h2, mul_zero, add_zero]
  rw [eq_neg_of_add_eq_zero_left h1, abs_neg]
  simp [abs_mul, abs_pow]

private theorem false_of_closedBall (hv : ℓ v = 1) {w : F} (hw : w ≠ 0) {f : ℕ → E → F}
    (hf : ∀ n, ContDiff ℝ ∞ (f n)) {g : E → F}
    (hlim : ∀ᵐ p ∂μ, Tendsto (fun n => f n p) atTop (𝓝 (g p)))
    (hg : ∀ p ∈ Metric.closedBall 0 (3 * ‖v‖), g p = kink k (ℓ p) • w) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hfC : ∀ᶠ n in atTop, ∫⁻ p in Metric.closedBall 0 (3 * ‖v‖),
      ‖iteratedFDeriv ℝ (k + 1) (f n) p‖ₑ ^ 2 ∂μ ≤ C) : False := by
  set T := Metric.closedBall (0 : E) (3 * ‖v‖)
  set V := μ (Metric.closedBall 0 ‖v‖ ∩ ℓ ⁻¹' Ioc (-1) 0)
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 fun h => by simp [h] at hv
  have hV : V ≠ 0 := by
    refine (measure_pos_of_superset (s := Metric.ball 0 ‖v‖ ∩ ℓ ⁻¹' Ioo (-1) 0)
      (inter_subset_inter Metric.ball_subset_closedBall (preimage_mono Ioo_subset_Ioc_self)) ?_).ne'
    refine ((Metric.isOpen_ball.inter (isOpen_Ioo.preimage ℓ.continuous)).measure_pos μ
      ⟨(-(1 / 2 : ℝ)) • v, ?_, ?_, ?_⟩).ne'
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num)]
      linarith
    · rw [map_smul, hv]; norm_num
    · rw [map_smul, hv]; norm_num
  have key : ∀ᶠ N : ℕ in atTop, ‖w‖ₑ ^ 2 * V ≤ 4 ^ (k + 1) * (‖v‖ₑ ^ (2 * (k + 1)) * C) *
      (N : ℝ≥0∞)⁻¹ := by
    filter_upwards [eventually_ge_atTop (2 * (k + 1))] with N hN
    have hN0 : 0 < N := by omega
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
    set h : ℝ := 2 / N
    have hh : 0 < h := by positivity
    have hh1 : ((k + 1 : ℕ) : ℝ) * h ≤ 1 := by
      rw [mul_div_assoc', div_le_one hN']
      exact_mod_cast (mul_comm _ _).trans_le hN
    set S := Metric.closedBall 0 (2 * ‖v‖) ∩ ℓ ⁻¹' Ioc (-(2 / N : ℝ)) (-(1 / N))
    have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet.inter
      (measurableSet_Ioc.preimage ℓ.continuous.measurable)
    have hST : ∀ p ∈ S, ∀ s ∈ Icc 0 ((k + 1 : ℕ) * h), p + s • v ∈ T := fun p hp s hs => by
      have h1 := mem_closedBall_zero_iff.1 hp.1
      refine mem_closedBall_zero_iff.2 ((norm_add_le _ _).trans ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      nlinarith [hs.2]
    have h1 : ∀ᶠ n in atTop, ∫⁻ p in S, ‖(fwdDiff (h • v))^[k + 1] (f n) p‖ₑ ^ 2 ∂μ ≤
        ENNReal.ofReal h ^ (2 * (k + 1)) * (‖v‖ₑ ^ (2 * (k + 1)) * C) := by
      filter_upwards [hfC] with n hn
      refine (lintegral_fwdDiff_iter_le (hf n) v (k + 1) Metric.isClosed_closedBall hh.le
        hST).trans (mul_le_mul_right ?_ _)
      refine le_trans (lintegral_mono fun p => ?_) ((lintegral_const_mul' _ _
        (ENNReal.pow_ne_top enorm_ne_top)).trans_le (mul_le_mul_right hn _))
      have h2 := (iteratedFDeriv ℝ (k + 1) (f n) p).le_opNorm fun _ => v
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, mul_comm 2, pow_mul, ← mul_pow,
        ← ENNReal.ofReal_pow (norm_nonneg v), ← ENNReal.ofReal_mul (by positivity)]
      exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (h2.trans_eq (mul_comm _ _))) 2
    have h2 (f : E → F) : (fwdDiff (h • v))^[k + 1] f = fun p => ∑ i ∈ Finset.range (k + 2),
        ((-1) ^ (k + 1 - i) * ((k + 1).choose i : ℝ)) • f (p + (i * h) • v) := funext fun p => by
      rw [fwdDiff_iter_eq_sum_shift]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Int.cast_smul_eq_zsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      push_cast
      rfl
    have h3 : ∫⁻ p in S, ‖(fwdDiff (h • v))^[k + 1] g p‖ₑ ^ 2 ∂μ ≤
        ENNReal.ofReal h ^ (2 * (k + 1)) * (‖v‖ₑ ^ (2 * (k + 1)) * C) := by
      refine le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le' (μ := μ.restrict S)
        (u := atTop) (f := fun n p => ‖(fwdDiff (h • v))^[k + 1] (f n) p‖ₑ ^ 2)
          fun n => ?_).trans ((liminf_le_liminf h1).trans_eq (liminf_const _)))
      · have h4 : ∀ᵐ p ∂μ, ∀ i : ℕ, Tendsto (fun n => f n (p + (i * h) • v)) atTop
            (𝓝 (g (p + (i * h) • v))) := ae_all_iff.2 fun i =>
          (measurePreserving_add_right μ _).quasiMeasurePreserving.ae hlim
        filter_upwards [ae_restrict_of_ae h4] with p hp
        refine (((ENNReal.continuous_pow 2).tendsto _).comp ((continuous_enorm.tendsto _).comp
          ?_)).liminf_eq.ge
        simp only [h2]
        exact tendsto_finsetSum _ fun i _ => (hp i).const_smul _
      · simp only [h2]
        exact ((ENNReal.continuous_pow 2).comp (continuous_finsetSum _ fun i _ =>
          ((hf n).continuous.comp (continuous_add_const _)).const_smul _).enorm).aemeasurable
    have h4 : ∀ p ∈ S, ENNReal.ofReal (1 / N) ^ (2 * k) * ‖w‖ₑ ^ 2 ≤
        ‖(fwdDiff (h • v))^[k + 1] g p‖ₑ ^ 2 := fun p hp => by
      have h5 : (fwdDiff (h • v))^[k + 1] g p = (∑ i ∈ Finset.range (k + 2),
          (-1) ^ (k + 1 - i) * ((k + 1).choose i : ℝ) * kink k (ℓ p + i * h)) • w := by
        rw [h2, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have h6 : (i : ℝ) ≤ (k + 1 : ℕ) := by
          exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [hg _ (hST p hp _ ⟨by positivity, by gcongr⟩), map_add, map_smul, hv, smul_eq_mul,
          mul_one, smul_smul]
      have h6 : ℓ p ≤ -(1 / N) := hp.2.2
      have h7 : 0 < 1 / (N : ℝ) := by positivity
      rw [h5, ← ofReal_norm, ← ofReal_norm, norm_smul, Real.norm_eq_abs,
        abs_fwdDiff_iter_kink k ⟨hp.2.1, h6.trans (by linarith)⟩, mul_comm 2, pow_mul, ← mul_pow,
        ← ENNReal.ofReal_pow h7.le, ← ENNReal.ofReal_mul (by positivity)]
      refine pow_le_pow_left' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ h7.le ?_ k) (norm_nonneg w))) 2
      rw [abs_of_nonpos (by linarith)]
      linarith
    have h5 := (setLIntegral_const S _).symm.trans_le ((setLIntegral_mono' hS h4).trans h3)
    have h6 : V ≤ N * μ S := measure_inter_le_mul μ hv hN0
    have hy : ENNReal.ofReal (1 / N) = (N : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos hN', ENNReal.ofReal_natCast]
    have hx : ENNReal.ofReal h = 2 * (N : ℝ≥0∞)⁻¹ := by
      rw [← hy, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two,
        mul_one_div]
    rw [hy, hx] at h5
    have hy1 : (N : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hN0.ne') (ENNReal.natCast_ne_top N)
    set y : ℝ≥0∞ := (N : ℝ≥0∞)⁻¹
    have hy0 : y ^ (2 * k) ≠ 0 := pow_ne_zero _ (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top N))
    have hyt : y ^ (2 * k) ≠ ⊤ :=
      ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 hN0.ne'))
    refine (ENNReal.mul_le_mul_iff_right hy0 hyt).1 ?_
    calc y ^ (2 * k) * (‖w‖ₑ ^ 2 * V) ≤ y ^ (2 * k) * (‖w‖ₑ ^ 2 * (N * μ S)) := by gcongr
      _ = N * (y ^ (2 * k) * ‖w‖ₑ ^ 2 * μ S) := by ring
      _ ≤ N * ((2 * y) ^ (2 * (k + 1)) * (‖v‖ₑ ^ (2 * (k + 1)) * C)) := by gcongr
      _ = y ^ (2 * k) * (4 ^ (k + 1) * (‖v‖ₑ ^ (2 * (k + 1)) * C) * y) * (N * y) := by
        rw [mul_pow, pow_mul 2 2 (k + 1), show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num]
        ring
      _ = _ := by rw [hy1, mul_one]
  have hlim' := ENNReal.Tendsto.const_mul (a := 4 ^ (k + 1) * (‖v‖ₑ ^ (2 * (k + 1)) * C))
    ENNReal.tendsto_inv_nat_nhds_zero (.inr (ENNReal.mul_ne_top (by simp)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top enorm_ne_top) hC)))
  rw [mul_zero] at hlim'
  exact mul_ne_zero (pow_ne_zero 2 (enorm_ne_zero.2 hw)) hV
    (nonpos_iff_eq_zero.1 (ge_of_tendsto hlim' key))

/-- **Kinks of order `k`** have no square integrable derivatives of order `k + 1`: near a point of
the hyperplane they are not the limits of smooth functions whose derivatives are bounded in `L²`. -/
theorem false_of_tendsto (hℓ : ℓ ≠ 0) {w : F} (hw : w ≠ 0) {f : ℕ → E → F}
    (hf : ∀ n, ContDiff ℝ ∞ (f n)) {g : E → F}
    (hlim : ∀ᵐ p ∂μ, Tendsto (fun n => f n p) atTop (𝓝 (g p)))
    (hg : ∀ᶠ p in 𝓝 0, g p = kink k (ℓ p) • w) {C : ℝ≥0∞} (hC : C ≠ ⊤) {T : Set E}
    (hT : T ∈ 𝓝 0)
    (hfC : ∀ᶠ n in atTop, ∫⁻ p in T, ‖iteratedFDeriv ℝ (k + 1) (f n) p‖ₑ ^ 2 ∂μ ≤ C) :
    False := by
  obtain ⟨u, hu⟩ : ∃ u, 0 < ℓ u := by
    by_contra! h
    refine hℓ (ContinuousLinearMap.ext fun u => (h u).antisymm ?_)
    simpa using h (-u)
  obtain ⟨r, hr, hrT⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hT hg)
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 fun h => hu.ne' (by rw [h, map_zero])
  set δ := r / (3 * ‖u‖)
  have hδ : 0 < δ := by positivity
  have hv : 3 * ‖δ • u‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    simp only [δ]
    field_simp
  have ha : 0 < δ * ℓ u := mul_pos hδ hu
  refine false_of_closedBall μ (ℓ := (δ * ℓ u)⁻¹ • ℓ) (v := δ • u) (w := (δ * ℓ u) ^ k • w)
    (k := k) ?_ (smul_ne_zero (pow_ne_zero _ ha.ne') hw) hf hlim (fun p hp => ?_) hC ?_
  · rw [smul_apply, map_smul, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ ha.ne']
  · rw [hv] at hp
    rw [(hrT hp).2, smul_smul]
    congr 1
    rw [smul_apply, smul_eq_mul, kink, kink]
    by_cases h : 0 < ℓ p
    · rw [if_pos h, if_pos (by positivity), ← mul_pow, mul_comm, mul_inv_cancel_left₀ ha.ne']
    · rw [if_neg h, if_neg, zero_mul]
      exact not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h))
  · rw [hv]
    filter_upwards [hfC] with n hn using (lintegral_mono_set fun p hp => (hrT hp).1).trans hn

end Analysis.SobolevKink
