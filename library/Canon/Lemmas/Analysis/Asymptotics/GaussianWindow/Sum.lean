import Canon.Lemmas.Analysis.Asymptotics.EulerMaclaurin.Step
import Canon.Lemmas.Analysis.Asymptotics.GaussianWindow.Expansion
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gaussian lattice sums to all orders

Let `η = N ^ (-1/2)` and `t_n = η (n - θ N)` for `n < N` and `0 < θ < 1`.  The sum
`η ∑_n Q(t_n) exp (-a t_n ^ 2)` differs from the Gaussian integral of the polynomial `Q` by
`O(η ^ K)` for every `K`.  So an expansion on the window `η t ^ 4 ≤ 1`, weighted by the Gaussian,
sums to an expansion in powers of `1/N`.

## Main results

* `GaussianWindow.exists_abs_sum_sub_integral_le`: the lattice sums of a polynomial.
* `GaussianWindow.exists_windowSum_expansion`: the window sum of an expansion.
* `GaussianWindow.tendsto_windowSum`: the leading term.
-/

noncomputable section

namespace GaussianWindow

open Finset Polynomial MeasureTheory Filter Topology

/-- The Gaussian multiple `Q(t) exp (-a t ^ 2)` of a polynomial. -/
def weight (a : ℝ) (Q : ℝ[X]) (t : ℝ) : ℝ := Q.eval t * Real.exp (-a * t ^ 2)

/-- The step `N ^ (-1/2)`. -/
def step (N : ℕ) : ℝ := (Real.sqrt N)⁻¹

/-- The sample point `η (n - θ N)`. -/
def point (θ : ℝ) (N n : ℕ) : ℝ := step N * ((n : ℝ) - θ * N)

/-- The window sum `η ∑ exp (-a t ^ 2) G η t` over the sample points with `η t ^ 4 ≤ 1`. -/
def windowSum (a θ : ℝ) (G : ℝ → ℝ → ℝ) (N : ℕ) : ℝ :=
  step N * ∑ n ∈ (range N).filter (fun n => step N * point θ N n ^ 4 ≤ 1),
    Real.exp (-a * point θ N n ^ 2) * G (step N) (point θ N n)

variable {a θ : ℝ}

/-- The step is positive for `N ≥ 1`. -/
theorem step_pos {N : ℕ} (hN : 1 ≤ N) : 0 < step N :=
  inv_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hN))

/-- The step is at most one. -/
theorem step_le_one {N : ℕ} (hN : 1 ≤ N) : step N ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by exact_mod_cast hN))

/-- The square of the step is `1/N`. -/
theorem step_sq (N : ℕ) : step N ^ 2 = (N : ℝ)⁻¹ := by
  rw [step, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]

/-- The step tends to zero. -/
theorem tendsto_step : Tendsto step atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop

/-- A polynomial times a Gaussian decays faster than any power. -/
theorem exists_weight_decay (ha : 0 < a) (Q : ℝ[X]) (M : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ t, |weight a Q t| * (1 + |t|) ^ M ≤ C := by
  set d := Q.natDegree
  refine ⟨(∑ j ∈ range (d + 1), |Q.coeff j|) * Real.exp (((d + M : ℕ) : ℝ) ^ 2 / (4 * a)),
    by positivity, fun t => ?_⟩
  have hQ : |Q.eval t| ≤ (∑ j ∈ range (d + 1), |Q.coeff j|) * (1 + |t|) ^ d := by
    rw [eval_eq_sum_range, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg t) (by linarith) j).trans
      (pow_le_pow_right₀ (one_le_one_add_abs t) (by have := mem_range.1 hj; omega))) (abs_nonneg _)
  have hexp : (1 + |t|) ^ (d + M) * Real.exp (-a * t ^ 2) ≤
      Real.exp (((d + M : ℕ) : ℝ) ^ 2 / (4 * a)) := by
    have h := pow_le_pow_left₀ (show 0 ≤ 1 + |t| by positivity)
      (show 1 + |t| ≤ Real.exp |t| by linarith [Real.add_one_le_exp |t|]) (d + M)
    refine (mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [le_div_iff₀ (by positivity), ← sq_abs t]
    nlinarith [sq_nonneg (2 * a * |t| - ((d + M : ℕ) : ℝ))]
  calc |weight a Q t| * (1 + |t|) ^ M
      = |Q.eval t| * (1 + |t|) ^ M * Real.exp (-a * t ^ 2) := by
        rw [weight, abs_mul, abs_of_pos (Real.exp_pos _)]; ring
    _ ≤ ((∑ j ∈ range (d + 1), |Q.coeff j|) * (1 + |t|) ^ d) * (1 + |t|) ^ M *
          Real.exp (-a * t ^ 2) := by gcongr
    _ = (∑ j ∈ range (d + 1), |Q.coeff j|) * ((1 + |t|) ^ (d + M) * Real.exp (-a * t ^ 2)) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

/-- A polynomial times a Gaussian is continuous. -/
theorem continuous_weight (a : ℝ) (Q : ℝ[X]) : Continuous (weight a Q) :=
  Q.continuous.mul (by fun_prop)

/-- A polynomial times a Gaussian is integrable. -/
theorem integrable_weight (ha : 0 < a) (Q : ℝ[X]) : Integrable (weight a Q) := by
  obtain ⟨C, hC, h⟩ := exists_weight_decay ha Q 2
  refine (integrable_inv_one_add_sq.const_mul C).mono'
    (continuous_weight a Q).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (h t)
  gcongr
  nlinarith [abs_nonneg t, sq_abs t]

/-- The odd polynomials have Gaussian integral zero. -/
theorem integral_weight_eq_zero {Q : ℝ[X]} (h : ∀ t, Q.eval (-t) = -Q.eval t) :
    ∫ t, weight a Q t = 0 := by
  have e : (fun t => weight a Q (-t)) = fun t => -weight a Q t := by
    funext t
    rw [weight, weight, h, neg_sq]
    ring
  have := integral_neg_eq_self (weight a Q) (volume : Measure ℝ)
  rw [e, integral_neg] at this
  linarith

/-- The polynomials of the derivatives of a Gaussian multiple. -/
def derivPoly (a : ℝ) (Q : ℝ[X]) : ℕ → ℝ[X]
  | 0 => Q
  | j + 1 => derivative (derivPoly a Q j) - C (2 * a) * X * derivPoly a Q j

/-- The tower of derivatives above the primitive of a Gaussian multiple. -/
def tower (a : ℝ) (Q : ℝ[X]) : ℕ → ℝ → ℝ
  | 0 => fun x => ∫ t in (0 : ℝ)..x, weight a Q t
  | j + 1 => weight a (derivPoly a Q j)

/-- The tower is a tower of derivatives. -/
theorem hasDerivAt_tower (a : ℝ) (Q : ℝ[X]) :
    ∀ j x, HasDerivAt (tower a Q j) (tower a Q (j + 1) x) x
  | 0, x => by
    exact intervalIntegral.integral_hasDerivAt_right ((continuous_weight a Q).intervalIntegrable _ _)
      ((continuous_weight a Q).stronglyMeasurableAtFilter _ _) (continuous_weight a Q).continuousAt
  | j + 1, x => by
    show HasDerivAt (fun y => (derivPoly a Q j).eval y * Real.exp (-a * y ^ 2))
      (weight a (derivPoly a Q (j + 1)) x) x
    refine ((derivPoly a Q j).hasDerivAt x).mul (((hasDerivAt_pow 2 x).const_mul (-a)).exp)
      |>.congr_deriv ?_
    simp only [weight, derivPoly, eval_sub, eval_mul, eval_C, eval_X]
    push_cast
    ring

/-- The integral outside a long interval is small. -/
theorem exists_tail_le (ha : 0 < a) (Q : ℝ[X]) (M : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ T u v : ℝ, 0 < T → u ≤ -T → T ≤ v →
      |(∫ t in u..v, weight a Q t) - ∫ t, weight a Q t| ≤ C / T ^ M := by
  obtain ⟨C, hC, h⟩ := exists_weight_decay ha Q (M + 2)
  refine ⟨C * Real.pi, by positivity, fun T u v hT hu hv => ?_⟩
  have hi := integrable_weight ha Q
  rw [intervalIntegral.integral_of_le (by linarith), abs_sub_comm,
    ← integral_add_compl measurableSet_Ioc hi, add_sub_cancel_left, ← Real.norm_eq_abs]
  have hg : Integrable fun t : ℝ => C / T ^ M * (1 + t ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.const_mul _
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hi.norm.integrableOn
    hg.integrableOn measurableSet_Ioc.compl fun t ht => ?_).trans ?_)
  · have ht' : T ≤ |t| := by
      simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h' | h'
      · linarith [neg_le_abs t]
      · linarith [le_abs_self t]
    rw [Real.norm_eq_abs, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
    refine le_trans ?_ (h t)
    rw [pow_add]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hT.le (by linarith) _) ?_
      (by positivity) (by positivity)) (abs_nonneg _)
    nlinarith [abs_nonneg t, sq_abs t]
  · refine (setIntegral_le_integral hg (Eventually.of_forall fun t => by positivity)).trans ?_
    rw [integral_const_mul, integral_univ_inv_one_add_sq]
    exact le_of_eq (by ring)

/-- The lattice sums of a polynomial times a Gaussian differ from the integral by `O(η ^ K)`. -/
theorem exists_abs_sum_sub_integral_le (ha : 0 < a) (hθ : 0 < θ) (hθ' : θ < 1) (Q : ℝ[X])
    (K : ℕ) : ∃ C, ∀ᶠ N : ℕ in atTop,
      |step N * ∑ n ∈ range N, weight a Q (point θ N n) - ∫ t, weight a Q t| ≤ C * step N ^ K := by
  obtain ⟨A, hA, htail⟩ := exists_tail_le ha Q K
  have hdec : ∀ j, ∃ C, 0 ≤ C ∧ ∀ t, |tower a Q (j + 1) t| * (1 + |t|) ^ K ≤ C := fun j =>
    exists_weight_decay ha (derivPoly a Q j) K
  choose B hB hBt using hdec
  obtain ⟨E, hE⟩ : ∃ E, ∀ y, |tower a Q (K + 2) y| ≤ E := by
    refine ⟨B (K + 1), fun y => le_trans ?_ (hBt (K + 1) y)⟩
    exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (one_le_one_add_abs y))
  set c := min θ (1 - θ) / 2 with hc
  have hc0 : 0 < c := by have : 0 < min θ (1 - θ) := lt_min hθ (by linarith); positivity
  refine ⟨(1 + ∑ j ∈ range (K + 2), |EulerMaclaurin.coeff j|) * E + A / c ^ K +
    2 * (∑ j ∈ range (K + 1), |EulerMaclaurin.coeff (j + 1)| * (B j / c ^ K)), ?_⟩
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / c)]
    with N hN hNc
  have hη := step_pos hN
  have hη1 := step_le_one hN
  have hN' : step N * step N * N = 1 := by
    rw [← sq, step_sq, inv_mul_cancel₀]; positivity
  set x := step N * (-1 - θ * N) with hx
  have hlat : ∀ k : ℕ, x + ((k : ℝ) + 1) * step N = point θ N k := fun k => by
    rw [hx, point]; ring
  set v := x + N * step N with hv
  set T := c / step N with hT
  have hT0 : 0 < T := by positivity
  have hTN : T = c * N * step N := by
    rw [hT, div_eq_iff hη.ne']; linear_combination -c * hN'
  have hxT : x ≤ -T := by
    rw [hTN, hx]
    have : c * N ≤ θ * N := mul_le_mul_of_nonneg_right
      (by rw [hc]; linarith [min_le_left θ (1 - θ)]) (Nat.cast_nonneg N)
    nlinarith
  have hvT : T ≤ v := by
    rw [hTN, hv, hx]
    have h1 : 2 * c * N ≤ (1 - θ) * N := mul_le_mul_of_nonneg_right
      (by rw [hc]; linarith [min_le_right θ (1 - θ)]) (Nat.cast_nonneg N)
    rw [div_le_iff₀ hc0] at hNc
    nlinarith
  have hxv : x ≤ v := by linarith
  have hem := EulerMaclaurin.abs_sum_step_sub_le (a := x) (b := v)
    (fun j y _ => hasDerivAt_tower a Q j y) (show 1 ≤ K + 2 by omega) (fun y _ => hE y)
    hη.le ⟨le_rfl, hxv⟩ (n := N) ⟨hxv, le_rfl⟩
  rw [← hv, sum_congr rfl fun k _ => congrArg (tower a Q 1) (hlat k)] at hem
  have hNK : (N : ℝ) * step N ^ (K + 2) = step N ^ K := by
    linear_combination step N ^ K * hN'
  have hTK : ∀ D : ℝ, D / T ^ K = D / c ^ K * step N ^ K := fun D => by
    rw [hT, div_pow]; field_simp
  have hb : ∀ y, T ≤ |y| → ∀ j, |tower a Q (j + 1) y| ≤ B j / c ^ K * step N ^ K := by
    intro y hy j
    rw [← hTK, le_div_iff₀ (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT0.le (by linarith) K)
      (abs_nonneg _)) (hBt j y)
  have hbd : ∀ j ∈ range (K + 1), |EulerMaclaurin.coeff (j + 1) * step N ^ (j + 1) *
      (tower a Q (j + 1) v - tower a Q (j + 1) x)| ≤
        2 * (|EulerMaclaurin.coeff (j + 1)| * (B j / c ^ K)) * step N ^ K := by
    intro j _
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos hη]
    have h1 := (hb v (le_abs.2 (Or.inl hvT)) j)
    have h2 := (hb x (le_abs.2 (Or.inr (by linarith))) j)
    calc _ ≤ |EulerMaclaurin.coeff (j + 1)| * 1 * (2 * (B j / c ^ K * step N ^ K)) := by
          gcongr
          · exact pow_le_one₀ hη.le hη1
          · exact (abs_sub _ _).trans (by linarith)
      _ = _ := by ring
  have hdiff : EulerMaclaurin.primitiveSum (tower a Q) (K + 2) (step N) v -
      EulerMaclaurin.primitiveSum (tower a Q) (K + 2) (step N) x =
      (∫ t in x..v, weight a Q t) + ∑ j ∈ range (K + 1), EulerMaclaurin.coeff (j + 1) *
        step N ^ (j + 1) * (tower a Q (j + 1) v - tower a Q (j + 1) x) := by
    simp only [EulerMaclaurin.primitiveSum]
    rw [← sum_sub_distrib, sum_range_succ', add_comm]
    congr 1
    · simp only [tower, EulerMaclaurin.coeff_zero, pow_zero, one_mul]
      rw [intervalIntegral.integral_interval_sub_left] <;>
        exact (continuous_weight a Q).intervalIntegrable _ _
    · exact sum_congr rfl fun j _ => by ring
  have hs := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hbd)
  rw [← sum_mul, ← mul_sum] at hs
  have ht := htail T x v hT0 hxT hvT
  rw [hTK] at ht
  have hem' : |(∫ t in x..v, weight a Q t) + (∑ j ∈ range (K + 1), EulerMaclaurin.coeff (j + 1) *
      step N ^ (j + 1) * (tower a Q (j + 1) v - tower a Q (j + 1) x)) -
      step N * ∑ n ∈ range N, weight a Q (point θ N n)| ≤
      (1 + ∑ j ∈ range (K + 2), |EulerMaclaurin.coeff j|) * E * step N ^ K := by
    rw [← hdiff]
    refine hem.trans (le_of_eq ?_)
    rw [← hNK]; ring
  rw [abs_le] at hem' hs ht ⊢
  rw [add_mul, add_mul]
  constructor <;> linarith

/-- Outside the window the weighted sample sum is `O(η ^ K)`. -/
theorem exists_outside_le (ha : 0 < a) (Q : ℝ[X]) (K : ℕ) :
    ∃ C, ∀ᶠ N : ℕ in atTop, |step N * ∑ n ∈ (range N).filter
      (fun n => ¬step N * point θ N n ^ 4 ≤ 1), weight a Q (point θ N n)| ≤ C * step N ^ K := by
  obtain ⟨C, hC, h⟩ := exists_weight_decay ha Q (4 * (K + 1))
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hη := step_pos hN
  rw [abs_mul, abs_of_pos hη]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_card_nsmul _ _ (C * step N ^ (K + 1)) fun n hn => ?_)) hη.le).trans ?_
  · set t := point θ N n
    have ht : 1 < step N * t ^ 4 := not_le.1 (mem_filter.1 hn).2
    have h1 : 1 ≤ step N * (1 + |t|) ^ 4 := ht.le.trans (mul_le_mul_of_nonneg_left (by
      calc t ^ 4 ≤ |t| ^ 4 := by rw [← abs_pow]; exact le_abs_self _
        _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) (by linarith) 4) hη.le)
    calc |weight a Q t| ≤ |weight a Q t| * (step N * (1 + |t|) ^ 4) ^ (K + 1) :=
          le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ h1)
      _ = (|weight a Q t| * (1 + |t|) ^ (4 * (K + 1))) * step N ^ (K + 1) := by
          rw [pow_mul, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (h t) (by positivity)
  · rw [nsmul_eq_mul]
    have hc : (((range N).filter fun n => ¬step N * point θ N n ^ 4 ≤ 1).card : ℝ) ≤ N := by
      exact_mod_cast (card_filter_le _ _).trans (card_range N).le
    have hN' : step N * step N * N = 1 := by
      rw [← sq, step_sq, inv_mul_cancel₀]; positivity
    calc _ ≤ step N * (N * (C * step N ^ (K + 1))) := by gcongr
      _ = C * step N ^ K := by linear_combination C * step N ^ K * hN'

/-- The window sum of a polynomial differs from its integral by `O(η ^ K)`. -/
theorem exists_windowSum_eval (ha : 0 < a) (hθ : 0 < θ) (hθ' : θ < 1) (Q : ℝ[X]) (K : ℕ) :
    ∃ C, ∀ᶠ N : ℕ in atTop,
      |windowSum a θ (fun _ t => Q.eval t) N - ∫ t, weight a Q t| ≤ C * step N ^ K := by
  obtain ⟨C₁, h₁⟩ := exists_abs_sum_sub_integral_le ha hθ hθ' Q K
  obtain ⟨C₂, h₂⟩ := exists_outside_le (θ := θ) ha Q K
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [h₁, h₂] with N hN₁ hN₂
  rw [← sum_filter_add_sum_filter_not (range N) (fun n => step N * point θ N n ^ 4 ≤ 1),
    mul_add] at hN₁
  have e : windowSum a θ (fun _ t => Q.eval t) N = step N * ∑ n ∈ (range N).filter
      (fun n => step N * point θ N n ^ 4 ≤ 1), weight a Q (point θ N n) := by
    rw [windowSum]
    exact congrArg _ (sum_congr rfl fun n _ => mul_comm _ _)
  rw [e]
  rw [abs_le] at hN₁ hN₂ ⊢
  rw [add_mul]
  constructor <;> linarith

/-- The window sum of a bounded function is of the order of its bound. -/
theorem exists_abs_windowSum_le (ha : 0 < a) (hθ : 0 < θ) (hθ' : θ < 1) {K : ℕ}
    {G : ℝ → ℝ → ℝ} (hG : IsBound K G) :
    ∃ C, ∀ᶠ N : ℕ in atTop, |windowSum a θ G N| ≤ C * step N ^ K := by
  obtain ⟨C, D, η₀, hC, hη₀, -, hb⟩ := hG
  set P : ℝ[X] := (2 * (1 + X ^ 2)) ^ D with hP
  obtain ⟨A, hA⟩ := exists_windowSum_eval ha hθ hθ' P 0
  refine ⟨C * (A + ∫ t, weight a P t), ?_⟩
  filter_upwards [hA, eventually_ge_atTop 1, tendsto_step.eventually_lt_const hη₀]
    with N hN hN1 hNη
  have hη := step_pos hN1
  simp only [pow_zero, mul_one] at hN
  calc |windowSum a θ G N|
      ≤ C * step N ^ K * windowSum a θ (fun _ t => P.eval t) N := by
        rw [windowSum, windowSum, abs_mul, abs_of_pos hη, mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ hη.le
        rw [mul_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
        rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_left_comm]
        refine mul_le_mul_of_nonneg_left ((hb _ _ hη hNη (mem_filter.1 hn).2).trans ?_)
          (Real.exp_nonneg _)
        simp only [hP, eval_pow, eval_mul, eval_add, eval_one, eval_X, eval_ofNat]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ D) (by positivity)
        nlinarith [sq_nonneg (|point θ N n| - 1), sq_abs (point θ N n), abs_nonneg (point θ N n)]
    _ ≤ C * step N ^ K * (A + ∫ t, weight a P t) := by
        gcongr
        linarith [(abs_le.1 hN).2]
    _ = _ := by ring

/-- A window sum is additive. -/
theorem windowSum_add (G H : ℝ → ℝ → ℝ) (N : ℕ) :
    windowSum a θ (fun η t => G η t + H η t) N = windowSum a θ G N + windowSum a θ H N := by
  simp only [windowSum, mul_add, sum_add_distrib]

/-- The leading term of a window sum. -/
theorem tendsto_windowSum (ha : 0 < a) (hθ : 0 < θ) (hθ' : θ < 1) {G : ℝ → ℝ → ℝ}
    (hG : IsBound 1 fun η t => G η t - 1) :
    Tendsto (windowSum a θ G) atTop (𝓝 (Real.sqrt (Real.pi / a))) := by
  obtain ⟨C, hC⟩ := exists_abs_windowSum_le ha hθ hθ' hG
  obtain ⟨A, hA⟩ := exists_windowSum_eval ha hθ hθ' 1 1
  have hI : ∫ t, weight a 1 t = Real.sqrt (Real.pi / a) := by
    simp only [weight, eval_one, one_mul]
    exact integral_gaussian a
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _)
    (g := fun N => C * step N ^ 1 + A * step N ^ 1) ?_ (by simpa using
      ((tendsto_step.const_mul C).add (tendsto_step.const_mul A)))
  filter_upwards [hC, hA] with N h1 h2
  have e : windowSum a θ G N = windowSum a θ (fun η t => G η t - 1) N +
      windowSum a θ (fun _ t => (1 : ℝ[X]).eval t) N := by
    rw [← windowSum_add]
    simp
  rw [Real.norm_eq_abs, e, ← hI]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

/-- The window sum of an expansion of order `2K + 1` is a polynomial in `1/N` up to
`O(N ^ (-K))`. -/
theorem exists_windowSum_expansion (ha : 0 < a) (hθ : 0 < θ) (hθ' : θ < 1) {K : ℕ}
    {G : ℝ → ℝ → ℝ} (hG : HasExpansion (2 * K + 1) G) :
    ∃ (c : ℕ → ℝ) (C : ℝ), ∀ᶠ N : ℕ in atTop,
      |windowSum a θ G N - ∑ i ∈ range K, c i * ((N : ℝ)⁻¹) ^ i| ≤ C * ((N : ℝ)⁻¹) ^ K := by
  obtain ⟨Q, hQ, hR⟩ := hG
  obtain ⟨CR, hCR⟩ := exists_abs_windowSum_le ha hθ hθ' hR
  choose A hA using fun i => exists_windowSum_eval ha hθ hθ' (Q i) (2 * K)
  refine ⟨fun i => ∫ t, weight a (Q (2 * i)) t,
    |CR| + (∑ i ∈ range (2 * K + 1), |A i|) + |∫ t, weight a (Q (2 * K)) t|, ?_⟩
  filter_upwards [hCR, (range (2 * K + 1)).eventually_all.2 fun i _ => hA i,
    eventually_ge_atTop 1] with N h1 h2 hN
  have hη := step_pos hN
  have hη1 := step_le_one hN
  have hpow : ∀ i, ((N : ℝ)⁻¹) ^ i = step N ^ (2 * i) := fun i => by rw [pow_mul, step_sq]
  simp only [hpow]
  have e : windowSum a θ G N = windowSum a θ (fun η t =>
      G η t - ∑ i ∈ range (2 * K + 1), η ^ i * (Q i).eval t) N +
        ∑ i ∈ range (2 * K + 1), step N ^ i * windowSum a θ (fun _ t => (Q i).eval t) N := by
    simp only [windowSum, mul_sub, sum_sub_distrib]
    rw [sum_congr rfl fun n (_ : n ∈ _) => mul_sum (range (2 * K + 1))
      (fun i => step N ^ i * (Q i).eval (point θ N n)) (Real.exp (-a * point θ N n ^ 2)),
      sum_comm, mul_sum (range (2 * K + 1))]
    rw [sum_congr rfl fun i (_ : i ∈ range (2 * K + 1)) =>
      show step N ^ i * (step N * ∑ n ∈ (range N).filter
        (fun n => step N * point θ N n ^ 4 ≤ 1),
          Real.exp (-a * point θ N n ^ 2) * (Q i).eval (point θ N n)) =
        step N * ∑ n ∈ (range N).filter (fun n => step N * point θ N n ^ 4 ≤ 1),
          Real.exp (-a * point θ N n ^ 2) * (step N ^ i * (Q i).eval (point θ N n)) by
        simp only [mul_sum]; exact sum_congr rfl fun n _ => by ring]
    ring
  have heven : ∀ L, ∑ i ∈ range (2 * L), step N ^ i * ∫ t, weight a (Q i) t =
      ∑ i ∈ range L, (∫ t, weight a (Q (2 * i)) t) * step N ^ (2 * i) := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [show 2 * (L + 1) = 2 * L + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
        sum_range_succ (fun i => (∫ t, weight a (Q (2 * i)) t) * step N ^ (2 * i)),
        integral_weight_eq_zero (Q := Q (2 * L + 1)) (fun t => by
          rw [hQ, pow_succ, pow_mul]; norm_num)]
      ring
  have h3 : |(∑ i ∈ range (2 * K + 1), step N ^ i * windowSum a θ (fun _ t => (Q i).eval t) N) -
      ∑ i ∈ range (2 * K + 1), step N ^ i * ∫ t, weight a (Q i) t| ≤
        (∑ i ∈ range (2 * K + 1), |A i|) * step N ^ (2 * K) := by
    rw [← sum_sub_distrib, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [← mul_sub, abs_mul, abs_pow, abs_of_pos hη]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hη.le hη1)).trans ((h2 i hi).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
  have h4 : ∑ i ∈ range (2 * K + 1), step N ^ i * ∫ t, weight a (Q i) t =
      (∑ i ∈ range K, (∫ t, weight a (Q (2 * i)) t) * step N ^ (2 * i)) +
        step N ^ (2 * K) * ∫ t, weight a (Q (2 * K)) t := by
    rw [sum_range_succ, heven]
  rw [e]
  rw [h4, abs_le] at h3
  have hK0 : 0 ≤ step N ^ (2 * K) := by positivity
  have h5 : |step N ^ (2 * K) * ∫ t, weight a (Q (2 * K)) t| ≤
      |∫ t, weight a (Q (2 * K)) t| * step N ^ (2 * K) := by
    rw [abs_mul, abs_of_nonneg hK0, mul_comm]
  have h6 := h1.trans (le_trans (mul_le_mul_of_nonneg_right (le_abs_self CR) (pow_nonneg hη.le _))
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hη.le hη1 (Nat.le_succ (2 * K)))
      (abs_nonneg CR)))
  rw [abs_le] at h5 h6 ⊢
  rw [add_mul, add_mul]
  constructor <;> linarith

end GaussianWindow
