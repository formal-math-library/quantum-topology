import Canon.Other.Proofs.Knot.Link.Basic
import Canon.Other.Proofs.Knot.Tangle.IntervalReparam
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Smooth changes of parameter near given increasing ones

A continuous increasing function on `[0, 1]` that gains one over the interval is uniformly near a
smooth change of parameter of the circle with the same initial value: add up finitely many smooth
steps and a little of a translation. The change may be chosen so as to take finitely many given
parameters away from countably many given values.

## Main results

* `Canon.Skein.OneWord.exists_circleReparam_near`,
  `Canon.Skein.OneWord.exists_intervalReparam_near`
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon.Skein.OneWord

variable {ψ : ℝ → ℝ} {η : ℝ}

/-- A number in an open interval outside a countable set. -/
lemma exists_mem_Ioo_notMem {B : Set ℝ} (hB : B.Countable) {a b : ℝ} (h : a < b) :
    ∃ c ∈ Ioo a b, c ∉ B := by
  obtain ⟨c, hc, hcB⟩ := (hB.dense_compl ℝ).inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.2 h)
  exact ⟨c, hc, hcB⟩

/-- A function with the staircase of `ψ` over `n` equal parts. -/
def staircase (ψ : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ψ 0 + ∑ k ∈ Finset.range n,
    (ψ ((k + 1 : ℝ) / n) - ψ ((k : ℝ) / n)) * Real.smoothTransition (2 * (n * t - k) - 1 / 2)

/-- The staircase continued so as to gain one over every period. -/
def periodicStaircase (ψ : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ⌊t⌋ + staircase ψ n (Int.fract t)

lemma contDiff_staircase (ψ : ℝ → ℝ) (n : ℕ) : ContDiff ℝ ∞ (staircase ψ n) :=
  contDiff_const.add <| ContDiff.sum fun k _ => contDiff_const.mul <|
    Real.smoothTransition.contDiff.comp (by fun_prop)

variable {n : ℕ}

/-- The step of a staircase over a part is not negative. -/
lemma step_nonneg (hm : StrictMonoOn ψ (Icc 0 1)) {k : ℕ} (hk : k < n) :
    0 ≤ ψ ((k + 1 : ℝ) / n) - ψ ((k : ℝ) / n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast k.zero_le.trans_lt hk
  have h1 : (k + 1 : ℝ) ≤ n := by exact_mod_cast hk
  refine sub_nonneg.2 (hm.monotoneOn ⟨by positivity, ?_⟩ ⟨by positivity, ?_⟩ ?_)
  · exact (div_le_one hn).2 (by linarith)
  · exact (div_le_one hn).2 h1
  · gcongr; linarith

lemma monotone_staircase (hm : StrictMonoOn ψ (Icc 0 1)) : Monotone (staircase ψ n) := by
  intro s t hst
  refine add_le_add le_rfl (Finset.sum_le_sum fun k hk => ?_)
  refine mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone ?_)
    (step_nonneg hm (Finset.mem_range.1 hk))
  have : (n : ℝ) * s ≤ n * t := mul_le_mul_of_nonneg_left hst n.cast_nonneg
  linarith

/-- The staircase takes the values of `ψ` at the ends of the parts, flat next to them. -/
lemma staircase_eq {j : ℕ} (hj : j ≤ n) {t : ℝ} (ht : |(n : ℝ) * t - j| ≤ 1 / 4) :
    staircase ψ n t = ψ ((j : ℝ) / n) := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  have hterm : ∀ k : ℕ, Real.smoothTransition (2 * (n * t - k) - 1 / 2) =
      if k < j then 1 else 0 := fun k => by
    split_ifs with h
    · refine Real.smoothTransition.one_of_one_le ?_
      have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · refine Real.smoothTransition.zero_of_nonpos ?_
      have : (j : ℝ) ≤ k := by exact_mod_cast not_lt.1 h
      linarith
  have hfilter : (Finset.range n).filter (· < j) = Finset.range j := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have hsum : ∀ f : ℕ → ℝ, (∀ k, f k = ψ ((k : ℝ) / n)) →
      ∑ k ∈ Finset.range j, (ψ ((k + 1 : ℝ) / n) - ψ ((k : ℝ) / n)) = f j - f 0 := fun f hf => by
    rw [← Finset.sum_range_sub f j]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hf, hf]
    push_cast
    ring
  rw [staircase]
  simp only [hterm, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, hfilter, hsum (fun k => ψ ((k : ℝ) / n)) fun _ => rfl]
  simp

/-- The staircase over a period gains one. -/
lemma staircase_one (hn : 0 < n) (h1 : ψ 1 = ψ 0 + 1) {t : ℝ}
    (ht : |(n : ℝ) * t - n| ≤ 1 / 4) : staircase ψ n t = ψ 0 + 1 := by
  rw [staircase_eq le_rfl ht, div_self (by exact_mod_cast hn.ne'), h1]

lemma staircase_zero {t : ℝ} (ht : |(n : ℝ) * t| ≤ 1 / 4) : staircase ψ n t = ψ 0 := by
  rw [staircase_eq n.zero_le (by simpa using ht)]; simp

lemma contDiff_periodicStaircase (hn : 0 < n) (h1 : ψ 1 = ψ 0 + 1) :
    ContDiff ℝ ∞ (periodicStaircase ψ n) := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  rcases (Int.fract_nonneg t).eq_or_lt with h | h
  · -- at an integer it is constant nearby
    have ht : (⌊t⌋ : ℝ) = t := by linarith [Int.floor_add_fract t]
    refine ContDiffAt.congr_of_eventuallyEq (f := fun _ => (⌊t⌋ : ℝ) + ψ 0) contDiffAt_const ?_
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h8 : (0 : ℝ) < 1 / (8 * n) := by positivity
    filter_upwards [Ioo_mem_nhds (sub_lt_self t h8) (lt_add_of_pos_right t h8)] with s hs
    have hsmall : ∀ x : ℝ, |x| < 1 / (8 * n) → |(n : ℝ) * x| ≤ 1 / 4 ∧ |x| < 1 / 2 := fun x hx => by
      have h2 : (n : ℝ) * (1 / (8 * n)) = 1 / 8 := by field_simp
      have h3 : (1 : ℝ) / (8 * n) ≤ 1 / 8 := by
        gcongr
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      refine ⟨?_, by linarith⟩
      rw [abs_mul, abs_of_pos hn']
      nlinarith
    obtain ⟨hns, hs2⟩ := hsmall (s - t) (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    obtain ⟨hlo, hhi⟩ := abs_lt.1 hs2
    rcases le_or_gt t s with hts | hts
    · have hf : ⌊s⌋ = ⌊t⌋ :=
        Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
      rw [periodicStaircase, Int.fract, hf, staircase_zero (by rwa [ht])]
    · have hf : ⌊s⌋ = ⌊t⌋ - 1 :=
        Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [periodicStaircase, Int.fract, hf, staircase_one hn h1]
      · push_cast; ring
      · push_cast
        rw [ht, show (n : ℝ) * (s - (t - 1)) - n = n * (s - t) by ring]
        exact hns
  · have hlt := Int.fract_lt_one t
    refine ContDiffAt.congr_of_eventuallyEq (f := fun s => (⌊t⌋ : ℝ) + staircase ψ n (s - ⌊t⌋))
      (contDiffAt_const.add ((contDiff_staircase ψ n).comp
        (contDiff_id.sub contDiff_const)).contDiffAt) ?_
    filter_upwards [Ioo_mem_nhds (show (⌊t⌋ : ℝ) < t by linarith [Int.floor_add_fract t])
      (show t < ⌊t⌋ + 1 by linarith [Int.floor_add_fract t])] with s hs
    rw [periodicStaircase, Int.fract, Int.floor_eq_iff.2 ⟨hs.1.le, hs.2⟩]

lemma monotone_periodicStaircase (hn : 0 < n) (hm : StrictMonoOn ψ (Icc 0 1))
    (h1 : ψ 1 = ψ 0 + 1) : Monotone (periodicStaircase ψ n) := by
  intro s t hst
  rcases (Int.floor_mono hst).eq_or_lt with h | h
  · simp only [periodicStaircase, Int.fract, h]
    exact add_le_add le_rfl (monotone_staircase hm (by linarith))
  · have hs : staircase ψ n (Int.fract s) ≤ ψ 0 + 1 :=
      (monotone_staircase hm (Int.fract_lt_one s).le).trans_eq (staircase_one hn h1 (by simp))
    have ht : ψ 0 ≤ staircase ψ n (Int.fract t) :=
      (staircase_zero (by simp)).symm.trans_le (monotone_staircase hm (Int.fract_nonneg t))
    have hf : (⌊s⌋ : ℝ) + 1 ≤ ⌊t⌋ := by exact_mod_cast h
    simp only [periodicStaircase]
    linarith

/-- A continuous increasing function on `[0, 1]` that gains one is uniformly near a change of
parameter of the circle with the same initial value. -/
theorem exists_near (hc : ContinuousOn ψ (Icc 0 1)) (hm : StrictMonoOn ψ (Icc 0 1))
    (h1 : ψ 1 = ψ 0 + 1) (hη : 0 < η) :
    ∃ φ : CircleReparam, φ.toFun 0 = ψ 0 ∧ (∃ δ > 0, ∀ t, δ ≤ deriv φ.toFun t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, |φ.toFun t - ψ t| < η := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) (η / 2) (half_pos hη)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  set N := n + 1 with hNdef
  have hN : 0 < N := n.succ_pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set θ : ℝ := min (1 / 2) (η / 8)
  have hθ : 0 < θ := lt_min one_half_pos (by linarith)
  have hθ1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  set S := periodicStaircase ψ N
  have hS := contDiff_periodicStaircase (ψ := ψ) hN h1
  have hd : ∀ t, θ ≤ deriv (fun t => (1 - θ) * S t + θ * (t + ψ 0)) t := fun t => by
    have hd1 : HasDerivAt (fun t => (1 - θ) * S t + θ * (t + ψ 0))
        ((1 - θ) * deriv S t + θ * 1) t :=
      (((hS.differentiable (by simp) t).hasDerivAt).const_mul _).add
        (((hasDerivAt_id t).add_const _).const_mul _)
    rw [hd1.deriv]
    have h0 : 0 ≤ deriv S t := (monotone_periodicStaircase hN hm h1).deriv_nonneg
    nlinarith
  let φ : CircleReparam :=
    { toFun := fun t => (1 - θ) * S t + θ * (t + ψ 0)
      smooth := (contDiff_const.mul hS).add (contDiff_const.mul (contDiff_id.add contDiff_const))
      deriv_pos := fun t => hθ.trans_le (hd t)
      map_add_one := fun t => by
        simp only [S, periodicStaircase, Int.floor_add_one, Int.fract_add_one]
        push_cast
        ring }
  have h00 : S 0 = ψ 0 := by
    simp only [S, periodicStaircase, Int.floor_zero, Int.fract_zero, Int.cast_zero, zero_add]
    exact staircase_zero (by simp)
  refine ⟨φ, ?_, ⟨θ, hθ, hd⟩, fun t ht => ?_⟩
  · show (1 - θ) * S 0 + θ * (0 + ψ 0) = ψ 0
    rw [h00]; ring
  have hψ : ψ t ∈ Icc (ψ 0) (ψ 0 + 1) :=
    ⟨hm.monotoneOn (left_mem_Icc.2 zero_le_one) ht ht.1,
      h1 ▸ hm.monotoneOn ht (right_mem_Icc.2 zero_le_one) ht.2⟩
  have key : |S t - ψ t| < η / 2 := by
    rcases ht.2.eq_or_lt with rfl | htlt
    · rw [show S 1 = ψ 1 from ?_, sub_self, abs_zero]
      · exact half_pos hη
      simp only [S, periodicStaircase, Int.floor_one, Int.fract_one, Int.cast_one]
      rw [staircase_zero (by simp), h1, add_comm]
    have hS' : S t = staircase ψ N t := by
      simp only [S, periodicStaircase]
      rw [Int.floor_eq_zero_iff.2 ⟨ht.1, htlt⟩, Int.fract_eq_self.2 ⟨ht.1, htlt⟩]
      simp
    set j := ⌊(N : ℝ) * t⌋₊
    have hj1 : (j : ℝ) ≤ N * t := Nat.floor_le (mul_nonneg hN'.le ht.1)
    have hj2 : (N : ℝ) * t < j + 1 := Nat.lt_floor_add_one _
    have hjN : j + 1 ≤ N := Nat.succ_le_of_lt ((Nat.floor_lt (mul_nonneg hN'.le ht.1)).2
      ((mul_lt_mul_of_pos_left htlt hN').trans_eq (mul_one _)))
    have hjN' : (j : ℝ) + 1 ≤ N := by exact_mod_cast hjN
    have ha : (j : ℝ) / N ≤ t := (div_le_iff₀ hN').2 (by linarith)
    have hb : t ≤ (j + 1 : ℝ) / N := (le_div_iff₀ hN').2 (by linarith)
    have hmemA : (j : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hN').2 (by linarith)⟩
    have hmemB : (j + 1 : ℝ) / N ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hN').2 hjN'⟩
    have hAB : dist ((j + 1 : ℝ) / N) (j / N) < δ := by
      rw [Real.dist_eq, show (j + 1 : ℝ) / N - j / N = 1 / N by ring, abs_of_pos (by positivity)]
      simpa [hNdef] using hn
    have hgap := hu _ hmemB _ hmemA hAB
    rw [Real.dist_eq] at hgap
    have eA : staircase ψ N ((j : ℝ) / N) = ψ (j / N) := staircase_eq (by omega)
      (by rw [mul_div_cancel₀ _ hN'.ne']; simp)
    have eB : staircase ψ N ((j + 1 : ℝ) / N) = ψ ((j + 1) / N) := by
      have := staircase_eq (ψ := ψ) (t := (j + 1 : ℝ) / N) hjN
        (by rw [mul_div_cancel₀ _ hN'.ne']; simp)
      exact_mod_cast this
    rw [hS', abs_sub_lt_iff]
    have := monotone_staircase (n := N) hm ha
    have := monotone_staircase (n := N) hm hb
    have := hm.monotoneOn hmemA ht ha
    have := hm.monotoneOn ht hmemB hb
    have := abs_lt.1 hgap
    constructor <;> linarith
  have hθ' : θ ≤ η / 8 := min_le_right _ _
  have hlin : |t + ψ 0 - ψ t| ≤ 2 := abs_le.2 ⟨by linarith [ht.1, hψ.2], by linarith [ht.2, hψ.1]⟩
  show |(1 - θ) * S t + θ * (t + ψ 0) - ψ t| < η
  rw [show (1 - θ) * S t + θ * (t + ψ 0) - ψ t =
    (1 - θ) * (S t - ψ t) + θ * (t + ψ 0 - ψ t) by ring]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_mul, abs_of_pos (sub_pos.2 hθ1), abs_of_pos hθ]
  nlinarith [abs_nonneg (S t - ψ t), abs_nonneg (t + ψ 0 - ψ t)]

/-- A change of parameter of the circle near an increasing function that gains one over a period
takes finitely many parameters away from countably many values. -/
theorem exists_circleReparam_near (hc : ContinuousOn ψ (Icc 0 1))
    (hm : StrictMonoOn ψ (Icc 0 1)) (h1 : ψ 1 = ψ 0 + 1) (hη : 0 < η) {Z Z' : Set ℝ}
    (hZ : Z.Countable) (hZ' : Z'.Countable) :
    ∃ φ : CircleReparam, (∀ t ∈ Icc (0 : ℝ) 1, |φ.toFun t - ψ t| < η) ∧
      ∀ t ∈ Z, φ.toFun t ∉ Z' := by
  obtain ⟨φ, -, -, hφ⟩ := exists_near hc hm h1 (half_pos hη)
  obtain ⟨c, hc', hcB⟩ := exists_mem_Ioo_notMem
    (hZ.biUnion fun t _ => hZ'.image fun z => z - φ.toFun t) (half_pos hη)
  let φ' : CircleReparam :=
    { toFun := fun t => φ.toFun t + c
      smooth := φ.smooth.add contDiff_const
      deriv_pos := fun t => by rw [deriv_add_const]; exact φ.deriv_pos t
      map_add_one := fun t => by rw [φ.map_add_one]; ring }
  refine ⟨φ', fun t ht => ?_, fun t ht h => hcB ?_⟩
  · show |φ.toFun t + c - ψ t| < η
    have := abs_lt.1 (hφ t ht)
    exact abs_lt.2 ⟨by linarith [hc'.1], by linarith [hc'.2]⟩
  · exact mem_biUnion ht ⟨φ.toFun t + c, h, by ring⟩

/-- A change of parameter of the interval near an increasing function takes finitely many inner
parameters away from countably many values. -/
theorem exists_intervalReparam_near (hc : ContinuousOn ψ (Icc 0 1))
    (hm : StrictMonoOn ψ (Icc 0 1)) (h0 : ψ 0 = 0) (h1 : ψ 1 = 1) (hη : 0 < η) {Z Z' : Set ℝ}
    (hZ : Z.Countable) (hZi : Z ⊆ Ioo 0 1) (hZ' : Z'.Countable) :
    ∃ φ : IntervalReparam, (∀ t ∈ Icc (0 : ℝ) 1, |φ.toFun t - ψ t| < η) ∧
      ∀ t ∈ Z, φ.toFun t ∉ Z' := by
  obtain ⟨φ, hφ0, ⟨δ, hδ, hd⟩, hφ⟩ :=
    exists_near hc hm (h1.trans (by rw [h0, zero_add])) (half_pos hη)
  let w : ℝ → ℝ := fun t => Real.sin (Real.pi * t) ^ 2
  have hpos : 0 < min (η / 2) (δ / (4 * Real.pi)) :=
    lt_min (half_pos hη) (by positivity)
  obtain ⟨c, hc', hcB⟩ := exists_mem_Ioo_notMem
    (hZ.biUnion fun t _ => hZ'.image fun z => (z - φ.toFun t) / w t) hpos
  have hw : ∀ t, HasDerivAt w (2 * Real.sin (Real.pi * t) * (Real.cos (Real.pi * t) * Real.pi))
      t := fun t => by
    have := (((hasDerivAt_id t).const_mul Real.pi).sin).fun_pow 2
    simpa [w] using this
  have hdg : ∀ t, HasDerivAt (fun t => φ.toFun t + c * w t) (deriv φ.toFun t +
      c * (2 * Real.sin (Real.pi * t) * (Real.cos (Real.pi * t) * Real.pi))) t := fun t =>
    ((φ.smooth.differentiable (by simp) t).hasDerivAt).add ((hw t).const_mul c)
  have hdpos : ∀ t, δ / 2 ≤ deriv (fun t => φ.toFun t + c * w t) t := fun t => by
    rw [(hdg t).deriv]
    have hb : |2 * Real.sin (Real.pi * t) * (Real.cos (Real.pi * t) * Real.pi)| ≤
        2 * Real.pi := by
      have := Real.abs_sin_le_one (Real.pi * t)
      have := Real.abs_cos_le_one (Real.pi * t)
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_two]
      calc 2 * |Real.sin (Real.pi * t)| * (|Real.cos (Real.pi * t)| * Real.pi)
          ≤ 2 * 1 * (1 * Real.pi) := by gcongr
        _ = 2 * Real.pi := by ring
    have hcd : c * (2 * Real.pi) ≤ δ / 2 := by
      have := (le_div_iff₀ (by positivity)).1 (hc'.2.le.trans (min_le_right _ _))
      linarith
    nlinarith [hd t, neg_abs_le (2 * Real.sin (Real.pi * t) * (Real.cos (Real.pi * t) * Real.pi)),
      hc'.1]
  have hsurj : Surjective fun t => φ.toFun t + c * w t := fun y => by
    have hbd : ∀ k : ℤ, φ.toFun k + c * w k = k := fun k => by
      have hs : Real.sin (Real.pi * k) = 0 := by
        rw [mul_comm]; exact Real.sin_int_mul_pi k
      have hk := φ.map_add_int 0 k
      rw [zero_add, hφ0, h0, zero_add] at hk
      simp [w, hs, hk]
    obtain ⟨t, ht⟩ := intermediate_value_univ (⌊y⌋ : ℝ) ((⌊y⌋ + 1 : ℤ) : ℝ)
      (f := fun t => φ.toFun t + c * w t)
      (φ.smooth.continuous.add (continuous_const.mul (by fun_prop)))
      (show y ∈ Icc (φ.toFun (⌊y⌋ : ℝ) + c * w (⌊y⌋ : ℝ)) _ from by
        rw [hbd, hbd]; push_cast; exact ⟨Int.floor_le y, (Int.lt_floor_add_one y).le⟩)
    exact ⟨t, ht⟩
  let ρ : IntervalReparam :=
    { toFun := fun t => φ.toFun t + c * w t
      smooth := φ.smooth.add (contDiff_const.mul (by fun_prop))
      deriv_pos := fun t => (half_pos hδ).trans_le (hdpos t)
      map_zero := by simp [w, hφ0, h0]
      map_one := by
        have := φ.map_add_one 0
        rw [zero_add, hφ0, h0] at this
        simp [w, this]
      surjective := hsurj }
  refine ⟨ρ, fun t ht => ?_, fun t ht h => hcB (mem_biUnion ht ⟨φ.toFun t + c * w t, h, ?_⟩)⟩
  · show |φ.toFun t + c * w t - ψ t| < η
    have h2 : 0 ≤ w t ∧ w t ≤ 1 := ⟨sq_nonneg _, Real.sin_sq_le_one _⟩
    have h3 : c < η / 2 := hc'.2.trans_le (min_le_left _ _)
    have := abs_lt.1 (hφ t ht)
    exact abs_lt.2 ⟨by nlinarith [hc'.1], by nlinarith [hc'.1]⟩
  · have hwt : 0 < w t := by
      obtain ⟨a, b⟩ := hZi ht
      exact pow_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (mul_lt_of_lt_one_right Real.pi_pos b)) 2
    field_simp
    ring

end Canon.Skein.OneWord

end
