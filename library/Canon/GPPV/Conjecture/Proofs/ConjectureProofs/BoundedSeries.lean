import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Polynomial

/-!
# Bounded integer series with a prescribed limit at one

For every real number there is a power series with bounded integer coefficients that has radial
limits at all roots of unity and this limit at `1`: the coefficients are chosen greedily, in steps
that become divisible by every given number.

## Main statements

* `ConjectureProofs.GPPV.exists_series_tendsto_one`: the series.
-/

open Filter Finset
open scoped Topology Nat

noncomputable section

namespace ConjectureProofs.GPPV

/-- The function `f` is given on the unit disc by a power series with bounded integer
coefficients. -/
def IsBoundedSeries (f : ℂ → ℂ) : Prop :=
  ∃ (a : ℕ → ℤ) (B : ℕ), (∀ n, (a n).natAbs ≤ B) ∧
    ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n => (a n : ℂ) * q ^ n) (f q)

/-- A function with the same values on the disc as a bounded series is one. -/
theorem IsBoundedSeries.congr {f g : ℂ → ℂ} (hf : IsBoundedSeries f)
    (h : ∀ q, ‖q‖ < 1 → f q = g q) : IsBoundedSeries g := by
  obtain ⟨a, B, hB, hs⟩ := hf
  exact ⟨a, B, hB, fun q hq => h q hq ▸ hs q hq⟩

/-- A sum of bounded series is a bounded series. -/
theorem IsBoundedSeries.add {f g : ℂ → ℂ} (hf : IsBoundedSeries f) (hg : IsBoundedSeries g) :
    IsBoundedSeries (f + g) := by
  obtain ⟨a, B, hB, hs⟩ := hf
  obtain ⟨b, C, hC, ht⟩ := hg
  refine ⟨a + b, B + C, fun n => (Int.natAbs_add_le _ _).trans (add_le_add (hB n) (hC n)),
    fun q hq => ?_⟩
  simpa [add_mul] using (hs q hq).add (ht q hq)

/-- An integer multiple of a bounded series is a bounded series. -/
theorem IsBoundedSeries.const_mul {f : ℂ → ℂ} (hf : IsBoundedSeries f) (c : ℤ) :
    IsBoundedSeries fun q => (c : ℂ) * f q := by
  obtain ⟨a, B, hB, hs⟩ := hf
  refine ⟨fun n => c * a n, c.natAbs * B, fun n => ?_, fun q hq => ?_⟩
  · simpa [Int.natAbs_mul] using Nat.mul_le_mul_left _ (hB n)
  · simpa [mul_assoc] using (hs q hq).mul_left (c : ℂ)

/-- A bounded series times the variable is a bounded series. -/
theorem IsBoundedSeries.var_mul {f : ℂ → ℂ} (hf : IsBoundedSeries f) :
    IsBoundedSeries fun q => q * f q := by
  obtain ⟨a, B, hB, hs⟩ := hf
  refine ⟨fun n => if n = 0 then 0 else a (n - 1), B, fun n => ?_, fun q hq => ?_⟩
  · dsimp only
    split_ifs
    · simp
    · exact hB _
  · refine (hasSum_nat_add_iff' 1).1 ?_
    simpa [pow_succ, mul_comm, mul_assoc, mul_left_comm] using (hs q hq).mul_left q

/-- A bounded series times an integer polynomial is a bounded series. -/
theorem IsBoundedSeries.poly_mul {f : ℂ → ℂ} (hf : IsBoundedSeries f) (p : Polynomial ℤ) :
    IsBoundedSeries fun q => Polynomial.aeval q p * f q := by
  induction p using Polynomial.induction_on with
  | C c => exact (hf.const_mul c).congr fun q _ => by simp
  | add p r hp hr => exact (hp.add hr).congr fun q _ => by simp [add_mul]
  | monomial n c h => exact h.var_mul.congr fun q _ => by simp [pow_succ]; ring

/-- A bounded series at a positive power of the variable is a bounded series. -/
theorem IsBoundedSeries.comp_pow {f : ℂ → ℂ} (hf : IsBoundedSeries f) {k : ℕ} (hk : 0 < k) :
    IsBoundedSeries fun q => f (q ^ k) := by
  obtain ⟨a, B, hB, hs⟩ := hf
  refine ⟨fun n => if k ∣ n then a (n / k) else 0, B, fun n => ?_, fun q hq => ?_⟩
  · dsimp only
    split_ifs
    · exact hB _
    · simp
  · have hi : Function.Injective (fun m : ℕ => k * m) := fun x y h =>
      Nat.eq_of_mul_eq_mul_left hk h
    refine (hi.hasSum_iff fun n hn => ?_).1 ?_
    · rw [Set.mem_range] at hn
      dsimp only
      rw [if_neg fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩]
      simp
    · have : ‖q ^ k‖ < 1 := by
        simpa using pow_lt_one₀ (norm_nonneg q) hq hk.ne'
      simpa [Function.comp_def, pow_mul, Nat.mul_div_cancel_left _ hk] using hs _ this

/-- A bounded series is at most a constant over `1 - |q|`. -/
theorem IsBoundedSeries.exists_norm_le {f : ℂ → ℂ} (hf : IsBoundedSeries f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q : ℂ, ‖q‖ < 1 → ‖f q‖ ≤ B / (1 - ‖q‖) := by
  obtain ⟨a, B, hB, hs⟩ := hf
  refine ⟨B, Nat.cast_nonneg B, fun q hq => ?_⟩
  rw [← (hs q hq).tsum_eq, div_eq_mul_inv]
  refine tsum_of_norm_bounded ((hasSum_geometric_of_lt_one (norm_nonneg q) hq).mul_left (B : ℝ))
    fun n => ?_
  rw [norm_mul, norm_pow, Complex.norm_intCast]
  gcongr
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast hB n

/-- The function `f` has the radial limit `L` at the point `ζ`. -/
def HasRadialLimit (f : ℂ → ℂ) (ζ L : ℂ) : Prop :=
  Tendsto (fun r : ℝ => f (r * ζ)) (𝓝[<] 1) (𝓝 L)

/-- Abel's limit is the Cesàro limit, for bounded sequences. -/
theorem tendsto_one_sub_mul_tsum (P : ℕ → ℝ) (w B : ℝ) (hb : ∀ n, |P n| ≤ B)
    (hQ : ∀ ε > 0, ∃ C, ∀ n : ℕ, |∑ i ∈ range n, (P i - w)| ≤ ε * n + C) :
    Tendsto (fun r : ℝ => (1 - r) * ∑' n, P n * r ^ n) (𝓝[<] 1) (𝓝 w) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨C, hC⟩ := hQ (η / 2) (by linarith)
  have hC0 : 0 ≤ C := by simpa using hC 0
  have ev : ∀ᶠ r : ℝ in 𝓝[<] 1, C * (1 - r) < η / 2 := by
    have : Tendsto (fun r : ℝ => C * (1 - r)) (𝓝[<] 1) (𝓝 0) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact this.eventually (eventually_lt_nhds (by linarith))
  filter_upwards [ev, Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr ⟨h0, h1⟩
  have hs : 0 < 1 - r := by linarith
  have hP : Summable fun n => P n * r ^ n :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one h0.le h1).mul_left B) fun n => by
      rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg h0.le]
      exact mul_le_mul_of_nonneg_right (hb n) (pow_nonneg h0.le n)
  have hG := hasSum_geometric_of_lt_one h0.le h1
  let Q : ℕ → ℝ := fun n => ∑ i ∈ range n, (P i - w)
  have hn := hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg h0.le])
  have hb' : ∀ n, ‖Q (n + 1) * r ^ n‖ ≤ η / 2 * ((n : ℝ) * r ^ n + r ^ n) + C * r ^ n := fun n => by
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg h0.le]
    refine (mul_le_mul_of_nonneg_right (hC (n + 1)) (pow_nonneg h0.le n)).trans_eq ?_
    push_cast; ring
  have hbound := ((hn.add hG).mul_left (η / 2)).add (hG.mul_left C)
  have hS : Summable fun n => Q (n + 1) * r ^ n := .of_norm_bounded hbound.summable hb'
  have hshift : HasSum (fun n => Q n * r ^ n) (r * ∑' n, Q (n + 1) * r ^ n) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    simpa [Q, pow_succ, mul_comm, mul_assoc, mul_left_comm] using hS.hasSum.mul_left r
  have hD : HasSum (fun n => P n * r ^ n - w * r ^ n)
      ((1 - r) * ∑' n, Q (n + 1) * r ^ n) := by
    have := hS.hasSum.sub hshift
    rw [one_sub_mul]
    refine this.congr_fun fun n => ?_
    simp only [Q, sum_range_succ]; ring
  have hval := hD.unique (hP.hasSum.sub (hG.mul_left w))
  have hle := tsum_of_norm_bounded hbound hb'
  rw [Real.dist_eq]
  have : (1 - r) * (∑' n, P n * r ^ n) - w = (1 - r) ^ 2 * ∑' n, Q (n + 1) * r ^ n := by
    rw [pow_two, mul_assoc, hval]; field_simp
  rw [this, abs_mul, abs_of_nonneg (sq_nonneg (1 - r)), ← Real.norm_eq_abs]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (sq_nonneg _)) ?_
  have e : (1 - r) ^ 2 * (η / 2 * (r / (1 - r) ^ 2 + (1 - r)⁻¹) + C * (1 - r)⁻¹) =
      η / 2 + C * (1 - r) := by field_simp; ring
  linarith

/-- The greatest `m ≤ n` with `m! * m ≤ n`. -/
def stepIndex (n : ℕ) : ℕ := Nat.findGreatest (fun m => m ! * m ≤ n) n

/-- The spacing `m!` of the jumps near `n`. -/
def stepSize (n : ℕ) : ℕ := (stepIndex n)!

/-- The spacing times the index is at most `n`. -/
theorem stepSize_mul_stepIndex_le (n : ℕ) : stepSize n * stepIndex n ≤ n :=
  Nat.findGreatest_spec (P := fun m => m ! * m ≤ n) (Nat.zero_le n) (by simp)

/-- Large `n` have a large index. -/
theorem le_stepIndex {j n : ℕ} (h : j ! * j ≤ n) : j ≤ stepIndex n := by
  refine Nat.le_findGreatest (le_trans ?_ h) h
  exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)

/-- The spacings divide the later ones. -/
theorem stepSize_dvd {m n : ℕ} (h : m ≤ n) : stepSize m ∣ stepSize n :=
  Nat.factorial_dvd_factorial (le_stepIndex ((stepSize_mul_stepIndex_le m).trans h))

/-- The error accumulated before `n`, and the integer chosen last. -/
def greedy (w : ℝ) : ℕ → ℝ × ℤ
  | 0 => (0, 0)
  | n + 1 =>
    let s := greedy w n
    let p := if stepSize n ∣ n then (if s.1 ≤ 0 then ⌊w⌋ + 1 else ⌊w⌋) else s.2
    (s.1 + p - w, p)

/-- The integer chosen at `n`: it changes only at multiples of the spacing. -/
def greedyStep (w : ℝ) (n : ℕ) : ℤ := (greedy w (n + 1)).2

/-- The error accumulated before `n`. -/
def greedyError (w : ℝ) (n : ℕ) : ℝ := (greedy w n).1

/-- The recursion of the error. -/
theorem greedyError_succ (w : ℝ) (n : ℕ) :
    greedyError w (n + 1) = greedyError w n + greedyStep w n - w := rfl

/-- The error is the sum of the deviations. -/
theorem greedyError_eq_sum (w : ℝ) (n : ℕ) :
    greedyError w n = ∑ i ∈ range n, ((greedyStep w i : ℝ) - w) := by
  induction n with
  | zero => simp [greedyError, greedy]
  | succ n ih => rw [greedyError_succ, sum_range_succ, ← ih]; ring

/-- The choice at a multiple of the spacing. -/
theorem greedyStep_of_dvd (w : ℝ) {n : ℕ} (h : stepSize n ∣ n) :
    greedyStep w n = if greedyError w n ≤ 0 then ⌊w⌋ + 1 else ⌊w⌋ := by
  show (if stepSize n ∣ n then _ else _) = _
  rw [if_pos h]; rfl

/-- Off the multiples of the spacing the choice is kept. -/
theorem greedyStep_succ_of_not_dvd (w : ℝ) {n : ℕ} (h : ¬stepSize (n + 1) ∣ n + 1) :
    greedyStep w (n + 1) = greedyStep w n := by
  show (if stepSize (n + 1) ∣ n + 1 then _ else _) = _
  rw [if_neg h]; rfl

/-- The time since the last multiple grows by one. -/
theorem mod_succ_le {d d' n : ℕ} (hd : 0 < d) (h : d ∣ d') (hn : ¬d' ∣ n + 1) :
    n % d + 1 ≤ (n + 1) % d' := by
  have hx : (n + 1) % d' ≠ 0 := fun h0 => hn (Nat.dvd_of_mod_eq_zero h0)
  have he : (n + 1) % d' % d = (n + 1) % d := Nat.mod_mod_of_dvd _ h
  by_cases h0 : (n + 1) % d = 0
  · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hx) (Nat.dvd_of_mod_eq_zero (he.trans h0))
    have := Nat.mod_lt n hd
    omega
  · have h1 : (n + 1) % d = n % d + 1 := by
      rw [Nat.add_mod]
      by_cases hd1 : d = 1
      · simp [hd1, Nat.mod_one] at h0
      have := Nat.mod_lt n hd
      rw [Nat.one_mod_eq_one.2 hd1]
      refine Nat.mod_eq_of_lt (lt_of_le_of_ne (by omega) fun hc => h0 ?_)
      rw [Nat.add_mod, Nat.one_mod_eq_one.2 hd1, hc, Nat.mod_self]
    rw [← h1, ← he]
    exact Nat.mod_le _ _

/-- The choices are the two integers about `w`, and the error is at most the spacing. -/
theorem greedy_invariant (w : ℝ) (n : ℕ) :
    |greedyError w n| ≤ (stepSize n : ℝ) ∧
      ((greedyStep w n = ⌊w⌋ + 1 ∧ greedyError w n ≤ (n % stepSize n : ℕ)) ∨
        (greedyStep w n = ⌊w⌋ ∧ -greedyError w n ≤ (n % stepSize n : ℕ))) := by
  have dec : ∀ m, stepSize m ∣ m →
      (greedyStep w m = ⌊w⌋ + 1 ∧ greedyError w m ≤ (m % stepSize m : ℕ)) ∨
        (greedyStep w m = ⌊w⌋ ∧ -greedyError w m ≤ (m % stepSize m : ℕ)) := fun m hm => by
    rw [Nat.mod_eq_zero_of_dvd hm, greedyStep_of_dvd w hm]
    by_cases he : greedyError w m ≤ 0
    · simp [he]
    · simpa [he] using (not_le.1 he).le
  induction n with
  | zero => exact ⟨by simp [greedyError, greedy], dec 0 (dvd_zero _)⟩
  | succ n ih =>
    obtain ⟨hA, hB⟩ := ih
    have hd : 0 < stepSize n := Nat.factorial_pos _
    have hdv := stepSize_dvd (Nat.le_succ n)
    have hle : (stepSize n : ℝ) ≤ stepSize (n + 1) := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) hdv
    have hm : ((n % stepSize n : ℕ) : ℝ) + 1 ≤ stepSize n := by
      exact_mod_cast Nat.mod_lt n hd
    have h1 := Int.floor_le w
    have h2 := Int.lt_floor_add_one w
    have hA' := abs_le.1 hA
    refine ⟨?_, ?_⟩
    · rw [greedyError_succ, abs_le]
      rcases hB with ⟨e, hb⟩ | ⟨e, hb⟩ <;> rw [e] <;> push_cast <;> constructor <;> linarith
    · by_cases hc : stepSize (n + 1) ∣ n + 1
      · exact dec _ hc
      · have hs : ((n % stepSize n : ℕ) : ℝ) + 1 ≤ ((n + 1) % stepSize (n + 1) : ℕ) := by
          exact_mod_cast mod_succ_le hd hdv hc
        rw [greedyStep_succ_of_not_dvd w hc, greedyError_succ]
        rcases hB with ⟨e, hb⟩ | ⟨e, hb⟩
        · refine .inl ⟨e, ?_⟩; rw [e]; push_cast; linarith
        · refine .inr ⟨e, ?_⟩; rw [e]; linarith

/-- The error is `o(n)`. -/
theorem exists_abs_greedyError_le (w : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, |∑ i ∈ range n, ((greedyStep w i : ℝ) - w)| ≤ ε * n + C := by
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε)
  refine ⟨stepSize (j ! * j), fun n => ?_⟩
  rw [← greedyError_eq_sum]
  refine (greedy_invariant w n).1.trans ?_
  rcases le_total n (j ! * j) with h | h
  · have : (stepSize n : ℝ) ≤ stepSize (j ! * j) := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (stepSize_dvd h)
    have : (0 : ℝ) ≤ ε * n := by positivity
    linarith
  · have h1 : (stepSize n : ℝ) * j ≤ n := by
      exact_mod_cast (Nat.mul_le_mul_left _ (le_stepIndex h)).trans (stepSize_mul_stepIndex_le n)
    have h2 : 1 ≤ ε * j := by
      have := (div_lt_iff₀ hε).1 hj
      linarith
    have h3 : (0 : ℝ) ≤ stepSize n := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ stepSize (j ! * j) := Nat.cast_nonneg _
    nlinarith

/-- A bounded series with radial limits at all roots of unity and the limit `w` at `1`. -/
theorem exists_series_tendsto_one (w : ℝ) :
    ∃ f : ℂ → ℂ, IsBoundedSeries f ∧
      (∀ (ζ : ℂ) (j : ℕ), 0 < j → ζ ^ j = 1 → ∃ L, HasRadialLimit f ζ L) ∧
      HasRadialLimit f 1 (w : ℂ) := by
  let p := greedyStep w
  let p' : ℕ → ℤ := fun n => if n = 0 then 0 else p (n - 1)
  let a : ℕ → ℤ := fun n => p n - p' n
  let B : ℕ := ⌊w⌋.natAbs + 1
  have hp : ∀ n, (p n).natAbs ≤ B := fun n => by
    rcases (greedy_invariant w n).2 with ⟨e, -⟩ | ⟨e, -⟩ <;> simp only [p, e, B] <;> omega
  have hp' : ∀ n, (p' n).natAbs ≤ B := fun n => by
    simp only [p']; split_ifs
    · simp
    · exact hp _
  have ha : ∀ n, (a n).natAbs ≤ B + B := fun n =>
    (Int.natAbs_sub_le _ _).trans (add_le_add (hp n) (hp' n))
  have bnd : ∀ {b : ℕ → ℤ} {C : ℕ}, (∀ n, (b n).natAbs ≤ C) → ∀ q : ℂ, ‖q‖ < 1 →
      Summable fun n => (b n : ℂ) * q ^ n := fun {b C} hb q hq =>
    Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (C : ℝ))
      fun n => by
        rw [norm_mul, norm_pow, Complex.norm_intCast]
        gcongr
        rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact_mod_cast hb n
  let f : ℂ → ℂ := fun q => ∑' n, (a n : ℂ) * q ^ n
  have hf : IsBoundedSeries f := ⟨a, B + B, ha, fun q hq => (bnd ha q hq).hasSum⟩
  have hone : HasRadialLimit f 1 (w : ℂ) := by
    have habs : ∀ n, |(p n : ℝ)| ≤ (B : ℝ) := fun n => by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast hp n
    have hlim := (Complex.continuous_ofReal.tendsto w).comp
      (tendsto_one_sub_mul_tsum (fun n => (p n : ℝ)) w B habs fun ε hε =>
        exists_abs_greedyError_le w hε)
    refine Tendsto.congr' ?_ hlim
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r ⟨h0, h1⟩
    have hr : ‖(r : ℂ)‖ < 1 := by simpa [abs_of_pos h0] using h1
    have hshift : HasSum (fun n => (p' n : ℂ) * (r : ℂ) ^ n)
        ((r : ℂ) * ∑' n, (p n : ℂ) * (r : ℂ) ^ n) := by
      refine (hasSum_nat_add_iff' 1).1 ?_
      simpa [p', pow_succ, mul_comm, mul_assoc, mul_left_comm] using
        (bnd hp _ hr).hasSum.mul_left (r : ℂ)
    have : HasSum (fun n => (a n : ℂ) * (r : ℂ) ^ n)
        ((1 - (r : ℂ)) * ∑' n, (p n : ℂ) * (r : ℂ) ^ n) := by
      rw [one_sub_mul]
      refine ((bnd hp _ hr).hasSum.sub hshift).congr_fun fun n => ?_
      simp only [a]; push_cast; ring
    simp only [Function.comp_apply, f, mul_one, this.tsum_eq, Complex.ofReal_mul,
      Complex.ofReal_tsum, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow,
      Complex.ofReal_intCast]
  refine ⟨f, hf, fun ζ j hj hζ => ?_, hone⟩
  let N := j ! * j + 1
  refine ⟨(w : ℂ) + ∑ n ∈ range N, (a n : ℂ) * ((1 * ζ) ^ n - 1 ^ n), ?_⟩
  have hcont : Tendsto (fun r : ℝ => ∑ n ∈ range N, (a n : ℂ) * (((r : ℂ) * ζ) ^ n - (r : ℂ) ^ n))
      (𝓝[<] 1) (𝓝 (∑ n ∈ range N, (a n : ℂ) * ((1 * ζ) ^ n - 1 ^ n))) :=
    Tendsto.mono_left (Continuous.tendsto' (by fun_prop) _ _ (by simp)) nhdsWithin_le_nhds
  refine Tendsto.congr' ?_ (hone.add hcont)
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r ⟨h0, h1⟩
  have hζn : ‖ζ‖ = 1 := (IsOfFinOrder.norm_eq_one (isOfFinOrder_iff_pow_eq_one.2 ⟨j, hj, hζ⟩))
  have hr : ‖(r : ℂ)‖ < 1 := by simpa [abs_of_pos h0] using h1
  have hrz : ‖(r : ℂ) * ζ‖ < 1 := by rw [norm_mul, hζn, mul_one]; exact hr
  have hsupp : ∀ n ∉ range N, (a n : ℂ) * (((r : ℂ) * ζ) ^ n - (r : ℂ) ^ n) = 0 := by
    intro n hn
    rw [mem_range, not_lt] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    by_cases hd : stepSize (m + 1) ∣ m + 1
    · have hjd : j ∣ m + 1 :=
        (Nat.dvd_factorial hj (le_stepIndex (show j ! * j ≤ m + 1 by omega))).trans hd
      obtain ⟨c, hc⟩ := hjd
      rw [mul_pow, hc, pow_mul ζ, hζ, one_pow, mul_one, sub_self, mul_zero]
    · simp [a, p', p, greedyStep_succ_of_not_dvd w hd]
  have hfin : HasSum (fun n => (a n : ℂ) * (((r : ℂ) * ζ) ^ n - (r : ℂ) ^ n)) _ :=
    hasSum_sum_of_ne_finset_zero hsupp
  have := hfin.add (bnd ha _ hr).hasSum
  simp only [← mul_add, sub_add_cancel] at this
  simp only [f, mul_one]
  rw [this.tsum_eq, add_comm]

end ConjectureProofs.GPPV
