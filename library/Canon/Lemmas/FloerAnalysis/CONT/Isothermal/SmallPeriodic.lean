/-
Rescaled periodic extensions of a smooth function that vanishes at the origin.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Isothermal.PeriodicEquation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Periodic functions with small Fourier coefficients and a given germ

Let `ν` be smooth on `ℝ^d` with `ν 0 = 0`.  For small `r > 0` the product of a cut-off and
`x ↦ ν (r x)` has all its derivatives up to a given order bounded by a multiple of `r`; extended
periodically it is a smooth periodic function whose Fourier coefficients have a small sum of
moduli and which agrees with `ν (r x)` near the origin.

## Main results

* `FloerAnalysis.Beltrami.contDiff_periodize`: the periodic extension is smooth.
* `FloerAnalysis.Beltrami.exists_small_periodic`: the small periodic function with the given germ.
-/

open scoped Real Topology
open Filter

noncomputable section

namespace FloerAnalysis.Beltrami

variable {d : ℕ}

/-- The periodic extension of a function supported in the cube of side one centred at `0`. -/
def periodize (v : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  v fun j => x j - round (x j)

/-- The periodic extension is periodic. -/
theorem isPeriodic_periodize (v : (Fin d → ℝ) → ℂ) : IsPeriodic (periodize v) := by
  intro x m
  refine congrArg v (funext fun j => ?_)
  simp [round_add_intCast]

variable {v : (Fin d → ℝ) → ℂ} (hv : ∀ y, (∃ j, 1 / 3 < |y j|) → v y = 0)
include hv

/-- Near every point the periodic extension is a translate of the function. -/
theorem periodize_eventuallyEq (x : Fin d → ℝ) :
    periodize v =ᶠ[𝓝 x] fun x' => v (x' - fun j => (round (x j) : ℝ)) := by
  filter_upwards [Metric.ball_mem_nhds x (show (0 : ℝ) < 1 / 12 by norm_num)] with x' hx'
  by_cases hall : ∀ j, round (x' j) = round (x j)
  · refine congrArg v (funext fun j => ?_)
    simp [hall j]
  · push Not at hall
    obtain ⟨j, hj⟩ := hall
    have hd : |x' j - x j| < 1 / 12 := by
      rw [← Real.dist_eq]
      exact lt_of_le_of_lt (dist_le_pi_dist x' x j) hx'
    have h1 := abs_sub_round (x j)
    have h2 := abs_sub_round (x' j)
    have h3 : (1 : ℝ) ≤ |(round (x' j) : ℝ) - round (x j)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hj)
    rw [abs_sub_lt_iff] at hd
    rw [abs_le] at h1 h2
    rw [le_abs] at h3
    rw [periodize, hv _ ⟨j, ?_⟩, hv _ ⟨j, ?_⟩]
    · simp only [Pi.sub_apply, lt_abs]
      rcases h3 with h3 | h3
      · left; linarith
      · right; linarith
    · simp only [lt_abs]
      rcases h3 with h3 | h3
      · right; linarith
      · left; linarith

/-- The periodic extension of a smooth function is smooth. -/
theorem contDiff_periodize {N : WithTop ℕ∞} (hs : ContDiff ℝ N v) :
    ContDiff ℝ N (periodize v) :=
  contDiff_iff_contDiffAt.2 fun x =>
    ((hs.comp (contDiff_id.sub contDiff_const)).contDiffAt).congr_of_eventuallyEq
      (periodize_eventuallyEq hv x)

/-- The derivatives of the periodic extension are bounded by those of the function. -/
theorem norm_iteratedFDeriv_periodize_le {i : ℕ} {M : ℝ}
    (hM : ∀ y, ‖iteratedFDeriv ℝ i v y‖ ≤ M) (x : Fin d → ℝ) :
    ‖iteratedFDeriv ℝ i (periodize v) x‖ ≤ M := by
  rw [((periodize_eventuallyEq hv x).iteratedFDeriv ℝ i).eq_of_nhds,
    iteratedFDeriv_comp_sub]
  exact hM _

omit hv

/-- The derivatives of a cut-off times a rescaled function that vanishes at `0` are bounded by a
multiple of the scale. -/
theorem exists_bound_scaled {χ ν : (Fin d → ℝ) → ℂ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 1) (hν : ContDiff ℝ (⊤ : ℕ∞) ν) (h0 : ν 0 = 0)
    (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ i ≤ N, ∀ x,
      ‖iteratedFDeriv ℝ i (fun y => χ y * ν (r • y)) x‖ ≤ C * r := by
  have hK : IsCompact (Metric.closedBall (0 : Fin d → ℝ) 1) := isCompact_closedBall _ _
  have hbν : ∀ i : ℕ, ∃ B, ∀ y ∈ Metric.closedBall (0 : Fin d → ℝ) 1,
      ‖iteratedFDeriv ℝ i ν y‖ ≤ B := fun i =>
    hK.exists_bound_of_continuousOn
      (hν.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).continuousOn
  have hcs : HasCompactSupport χ :=
    IsCompact.of_isClosed_subset hK (isClosed_tsupport χ) hsupp
  have hbχ : ∀ i : ℕ, ∃ A, ∀ y, ‖iteratedFDeriv ℝ i χ y‖ ≤ A := fun i => by
    obtain ⟨A, hA⟩ := ((hcs.iteratedFDeriv i).isCompact_range
      (hχ.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top))).isBounded.exists_norm_le
    exact ⟨A, fun y => hA _ ⟨y, rfl⟩⟩
  choose B hB using hbν
  choose A hA using hbχ
  have hA0 : ∀ i, 0 ≤ A i := fun i => (norm_nonneg _).trans (hA i 0)
  have hB0 : ∀ i, 0 ≤ B i := fun i => (norm_nonneg _).trans (hB i 0 (by simp))
  set S : ℝ := ∑ i ∈ Finset.range (N + 2), B i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => hB0 i
  have hBS : ∀ i ≤ N + 1, B i ≤ S := fun i hi =>
    Finset.single_le_sum (fun k _ => hB0 k) (Finset.mem_range.2 (by omega))
  set T : ℝ := ∑ i ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * A k * S
  have hT : ∀ i ≤ N, ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * A k * S ≤ T := fun i hi =>
    Finset.single_le_sum (f := fun i => ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * A k * S)
      (fun l _ => Finset.sum_nonneg fun k _ => by have := hA0 k; positivity)
      (Finset.mem_range.2 (by omega))
  refine ⟨T, (Finset.sum_nonneg fun k _ => by have := hA0 k; positivity).trans
    (hT 0 (Nat.zero_le N)), fun r hr hr1 i hi x => ?_⟩
  set L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := r • ContinuousLinearMap.id ℝ _ with hL
  have hνr : ContDiff ℝ (⊤ : ℕ∞) fun y : Fin d → ℝ => ν (r • y) :=
    hν.comp (contDiff_id.const_smul r)
  have hscaled : ∀ l ≤ N, ∀ y ∈ Metric.closedBall (0 : Fin d → ℝ) 1,
      ‖iteratedFDeriv ℝ l (fun y => ν (r • y)) y‖ ≤ S * r := by
    intro l hl y hy
    have hry : r • y ∈ Metric.closedBall (0 : Fin d → ℝ) 1 := by
      simp only [Metric.mem_closedBall, dist_zero_right] at hy ⊢
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith [norm_nonneg y]
    rcases Nat.eq_zero_or_pos l with rfl | hlpos
    · rw [norm_iteratedFDeriv_zero]
      have hmv := (convex_closedBall (0 : Fin d → ℝ) 1).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hν.differentiable (by simp) z) (C := S)
        (fun z hz => by
          rw [← norm_iteratedFDeriv_one]
          exact (hB 1 z hz).trans (hBS 1 (by omega)))
        (Metric.mem_closedBall_self zero_le_one) hry
      rw [h0, sub_zero, sub_zero, norm_smul, Real.norm_of_nonneg hr.le] at hmv
      refine hmv.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hS0
      simp only [Metric.mem_closedBall, dist_zero_right] at hy
      nlinarith
    · rw [show (fun y => ν (r • y)) = ν ∘ L from funext fun y => by simp [hL],
        L.iteratedFDeriv_comp_right hν y (by exact_mod_cast le_top)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hLr : ‖L‖ ≤ r := by
        refine L.opNorm_le_bound hr.le fun z => ?_
        simp [hL, norm_smul, abs_of_pos hr]
      have hLy : L y = r • y := by simp [hL]
      rw [hLy]
      calc ‖iteratedFDeriv ℝ l ν (r • y)‖ * ‖L‖ ^ l ≤ S * r ^ l :=
            mul_le_mul ((hB l _ hry).trans (hBS l (by omega)))
              (pow_le_pow_left₀ (norm_nonneg _) hLr l) (by positivity) hS0
        _ ≤ S * r := by
            refine mul_le_mul_of_nonneg_left ?_ hS0
            exact pow_le_of_le_one hr.le hr1 (by omega)
  refine (norm_iteratedFDeriv_mul_le hχ hνr x (by exact_mod_cast le_top)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hT i hi) hr.le)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  by_cases hx : x ∈ tsupport χ
  · calc (i.choose k : ℝ) * ‖iteratedFDeriv ℝ k χ x‖ *
          ‖iteratedFDeriv ℝ (i - k) (fun y => ν (r • y)) x‖
        ≤ (i.choose k : ℝ) * A k * (S * r) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hA k x) (by positivity))
            (hscaled (i - k) (by omega) x (hsupp hx)) (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (hA0 k))
      _ = _ := by ring
  · have hz : iteratedFDeriv ℝ k χ x = 0 := by
      by_contra hne
      exact hx (support_iteratedFDeriv_subset k hne)
    rw [hz, norm_zero, mul_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA0 k)) hS0) hr.le

/-- **A periodic function with small coefficients and a given germ.** -/
theorem exists_small_periodic {ν : (Fin d → ℝ) → ℂ} (hν : ContDiff ℝ (⊤ : ℕ∞) ν) (h0 : ν 0 = 0) :
    ∃ (r : ℝ) (u : (Fin d → ℝ) → ℂ), 0 < r ∧ IsPeriodic u ∧ ContDiff ℝ (⊤ : ℕ∞) u ∧
      mass 1 (coeff u) < 1 / 2 ∧ u =ᶠ[𝓝 0] fun x => ν (r • x) := by
  let b : ContDiffBump (0 : Fin d → ℝ) := ⟨1 / 6, 1 / 3, by norm_num, by norm_num⟩
  set χ : (Fin d → ℝ) → ℂ := fun y => (b y : ℂ) with hχdef
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hsupp : tsupport χ ⊆ Metric.closedBall 0 1 := by
    refine (tsupport_comp_subset (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero b).trans ?_
    rw [b.tsupport_eq]
    exact Metric.closedBall_subset_closedBall (by norm_num)
  obtain ⟨C, hC0, hC⟩ := exists_bound_scaled hχ hsupp hν h0 (2 * d)
  set Z : ℝ := ∑' n : Fin d → ℤ, ((1 + ‖n‖) ^ (2 * d))⁻¹ with hZ
  have hZ0 : 0 ≤ Z := tsum_nonneg fun n => by positivity
  set K : ℝ := 2 ^ (2 * d) * C * Z with hK
  have hK0 : 0 ≤ K := by positivity
  set r : ℝ := min 1 (1 / (4 * (K + 1))) with hr
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  set v : (Fin d → ℝ) → ℂ := fun y => χ y * ν (r • y) with hvdef
  have hv : ∀ y, (∃ j, 1 / 3 < |y j|) → v y = 0 := by
    rintro y ⟨j, hj⟩
    have hb : b y = 0 := b.zero_of_le_dist (by
      rw [dist_zero_right]
      exact hj.le.trans (norm_le_pi_norm y j))
    simp [hvdef, hχdef, hb]
  have hvs : ContDiff ℝ (⊤ : ℕ∞) v := hχ.mul (hν.comp (contDiff_id.const_smul r))
  refine ⟨r, periodize v, hr0, isPeriodic_periodize v, contDiff_periodize hv hvs, ?_, ?_⟩
  · have hbound : ∀ n, ‖coeff (periodize v) n‖ ≤
        2 ^ (2 * d) * (C * r) * ((1 + ‖n‖) ^ (2 * d))⁻¹ := by
      intro n
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      refine norm_coeff_mul_le (isPeriodic_periodize v) (contDiff_periodize hv hvs) (fun i hi x => ?_) n
      exact norm_iteratedFDeriv_periodize_le hv (hC r hr0 (min_le_left _ _) i hi) x
    have hs := (summable_inv_one_add_norm_pow (d := d)).mul_left (2 ^ (2 * d) * (C * r))
    have hreal : ∑' n, ‖coeff (periodize v) n‖ < 1 / 2 := by
      have hsum : Summable fun n => ‖coeff (periodize v) n‖ :=
        Summable.of_nonneg_of_le (fun n => norm_nonneg _) hbound hs
      refine (hsum.tsum_le_tsum hbound hs).trans_lt ?_
      rw [tsum_mul_left, ← hZ]
      calc 2 ^ (2 * d) * (C * r) * Z = K * r := by rw [hK]; ring
        _ ≤ K * (1 / (4 * (K + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK0
        _ < 1 / 2 := by
            rw [mul_one_div, div_lt_iff₀ (by positivity)]
            linarith
    have h := ENNReal.ofReal_lt_ofReal_iff (q := (1 / 2 : ℝ)) (by norm_num) |>.2 hreal
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n => norm_nonneg _)
      (Summable.of_nonneg_of_le (fun n => norm_nonneg _) hbound hs)] at h
    simpa [mass, ofReal_norm, ENNReal.ofReal_div_of_pos] using h
  · filter_upwards [periodize_eventuallyEq hv 0,
      Metric.closedBall_mem_nhds (0 : Fin d → ℝ) (show (0 : ℝ) < 1 / 6 by norm_num)] with x hx hxb
    rw [hx]
    have h0' : x - (fun j => (round ((0 : Fin d → ℝ) j) : ℝ)) = x := by
      funext j; simp
    rw [h0', hvdef]
    simp [hχdef, b.one_of_mem_closedBall hxb]

end FloerAnalysis.Beltrami
