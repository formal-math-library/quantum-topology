import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Linear differential equations on the whole line

The iterated integrals of a continuous family `ω` in a complete normed algebra solve
`F (m + 1)' = ω F m`, and their sum solves `G' = ω G` on the whole line.

## Main results

* `LinearEquationLine.exists_expansion`: the iterated integrals.
* `LinearEquationLine.exists_hasSum_expansion`: their sum solves the equation on the line.
* `LinearEquationLine.exists_solution`: the global solution with `G 0 = 1`.
-/

open Set Filter Topology MeasureTheory

namespace LinearEquationLine

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- The iterated integrals of a continuous family: the first is `1`, and the derivative of the
next is the family times the last, with the value `0` at `0`. -/
theorem exists_expansion {ω : ℝ → 𝔸} (hω : Continuous ω) :
    ∃ F : ℕ → ℝ → 𝔸, (∀ s, F 0 s = 1) ∧ (∀ m, F (m + 1) 0 = 0) ∧
      ∀ m s, HasDerivAt (F (m + 1)) (ω s * F m s) s := by
  let F : ℕ → ℝ → 𝔸 := fun m => Nat.rec (fun _ => 1) (fun _ G s => ∫ u in (0 : ℝ)..s, ω u * G u) m
  have hc : ∀ m, Continuous (F m) := fun m => by
    induction m with
    | zero => exact continuous_const
    | succ m ih =>
      exact continuous_iff_continuousAt.2 fun s =>
        ((hω.mul ih).integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt
  exact ⟨F, fun _ => rfl, fun _ => intervalIntegral.integral_same,
    fun m s => ((hω.mul (hc m)).integral_hasStrictDerivAt 0 s).hasDerivAt⟩

/-- The iterated integrals of a family bounded by `K` on `[-R, R]` are at most
`(K |s|) ^ m / m!` there. -/
theorem norm_expansion_le {ω : ℝ → 𝔸} (hω : Continuous ω) {F : ℕ → ℝ → 𝔸}
    (h0 : ∀ s, F 0 s = 1) (hz : ∀ m, F (m + 1) 0 = 0)
    (hd : ∀ m s, HasDerivAt (F (m + 1)) (ω s * F m s) s) {R K : ℝ}
    (hK : ∀ s ∈ Icc (-R) R, ‖ω s‖ ≤ K) :
    ∀ m, ∀ s ∈ Icc (-R) R, ‖F m s‖ ≤ ‖(1 : 𝔸)‖ * (K * |s|) ^ m / m.factorial := by
  intro m
  induction m with
  | zero => intro s _; simp [h0]
  | succ m ih =>
    intro s hs
    have hR : 0 ≤ R := by linarith [hs.1, hs.2]
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK s hs)
    have hcm : Continuous fun u => ω u * F m u := by
      refine hω.mul ?_
      cases m with
      | zero => simpa [funext h0] using continuous_const
      | succ k => exact continuous_iff_continuousAt.2 fun u => (hd k u).continuousAt
    have hint : F (m + 1) s = ∫ u in (0 : ℝ)..s, ω u * F m u := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd m u)
        (hcm.intervalIntegrable _ _), hz, sub_zero]
    have hb : ∀ u ∈ uIoc (0 : ℝ) s,
        ‖ω u * F m u‖ ≤ K * (‖(1 : 𝔸)‖ * K ^ m / m.factorial) * |u| ^ m := by
      intro u hu
      have hu' : u ∈ Icc (-R) R :=
        uIcc_subset_Icc ⟨neg_nonpos.2 hR, hR⟩ hs (uIoc_subset_uIcc hu)
      refine (norm_mul_le _ _).trans ((mul_le_mul (hK u hu') (ih u hu') (norm_nonneg _) hK0).trans
        (le_of_eq ?_))
      rw [mul_pow]; ring
    rw [hint]
    refine (intervalIntegral.norm_integral_le_abs_of_norm_le
      (ae_restrict_of_forall_mem measurableSet_uIoc hb)
      ((by fun_prop : Continuous fun u : ℝ =>
        K * (‖(1 : 𝔸)‖ * K ^ m / m.factorial) * |u| ^ m).intervalIntegrable _ _)).trans ?_
    rw [intervalIntegral.integral_const_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ K * (‖(1 : 𝔸)‖ * K ^ m / m.factorial))]
    have hpow : |∫ u in (0 : ℝ)..s, |u| ^ m| = |s| ^ (m + 1) / (m + 1) := by
      rcases le_total 0 s with h | h
      · have e : ∫ u in (0 : ℝ)..s, |u| ^ m = ∫ u in (0 : ℝ)..s, u ^ m :=
          intervalIntegral.integral_congr fun u hu => by
            rw [uIcc_of_le h] at hu; simp only [abs_of_nonneg hu.1]
        rw [e, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero, abs_div, abs_pow,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
      · have e : ∫ u in (0 : ℝ)..s, |u| ^ m = ∫ u in (0 : ℝ)..s, (-1) ^ m * u ^ m :=
          intervalIntegral.integral_congr fun u hu => by
            rw [uIcc_of_ge h] at hu; simp only [abs_of_nonpos hu.2, neg_pow u]
        rw [e, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero m),
          sub_zero, abs_mul, abs_div, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
    rw [hpow, Nat.factorial_succ, mul_pow K]
    push_cast
    exact le_of_eq (by field_simp; ring)

/-- The sum of the iterated integrals solves the equation on the whole line. -/
theorem exists_hasSum_expansion {ω : ℝ → 𝔸} (hω : Continuous ω) {F : ℕ → ℝ → 𝔸}
    (h0 : ∀ s, F 0 s = 1) (hz : ∀ m, F (m + 1) 0 = 0)
    (hd : ∀ m s, HasDerivAt (F (m + 1)) (ω s * F m s) s) :
    ∃ G : ℝ → 𝔸, (∀ s, HasSum (fun m => F m s) (G s)) ∧ G 0 = 1 ∧
      ∀ s, HasDerivAt G (ω s * G s) s := by
  have bound : ∀ R : ℝ, ∃ u : ℕ → ℝ, Summable u ∧ ∀ m, ∀ s ∈ Icc (-R) R,
      ‖F m s‖ ≤ u m ∧ ‖ω s * F m s‖ ≤ u m := by
    intro R
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R) R) hω.continuousOn
    refine ⟨fun m => (|K| + 1) * (‖(1 : 𝔸)‖ * (|K| * |R|) ^ m / m.factorial), ?_, fun m s hs => ?_⟩
    · exact ((Real.summable_pow_div_factorial (|K| * |R|)).mul_left ((|K| + 1) * ‖(1 : 𝔸)‖)).congr
        fun m => by ring
    have hsR : |s| ≤ |R| := (abs_le.2 ⟨hs.1, hs.2⟩).trans (le_abs_self R)
    have h := norm_expansion_le hω h0 hz hd
      (fun x hx => (hK x hx).trans (le_abs_self K)) m s hs
    have h' : ‖F m s‖ ≤ ‖(1 : 𝔸)‖ * (|K| * |R|) ^ m / m.factorial := h.trans (by gcongr)
    exact ⟨h'.trans (le_mul_of_one_le_left (by positivity) (by linarith [abs_nonneg K])),
      (norm_mul_le _ _).trans (mul_le_mul (((hK s hs).trans (le_abs_self K)).trans (by simp)) h'
        (norm_nonneg _) (by positivity))⟩
  have hsum : ∀ s, Summable fun m => F m s := fun s => by
    obtain ⟨u, hu, hb⟩ := bound |s|
    exact Summable.of_norm_bounded hu fun m => (hb m s ⟨neg_abs_le s, le_abs_self s⟩).1
  refine ⟨fun s => ∑' m, F m s, fun s => (hsum s).hasSum, ?_, fun s => ?_⟩
  · exact (tsum_eq_single 0 fun m hm => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      exact hz k).trans (h0 0)
  obtain ⟨u, hu, hb⟩ := bound (|s| + 1)
  have hmem : s ∈ Ioo (-(|s| + 1)) (|s| + 1) :=
    ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
  have hder := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (g := fun m => F (m + 1)) (g' := fun m y => ω y * F m y)
    (fun m y _ => hd m y) (fun m y hy => (hb m y (Ioo_subset_Icc_self hy)).2) hmem
    ((summable_nat_add_iff 1).2 (hsum s)) hmem
  rw [(hsum s).tsum_mul_left] at hder
  refine (hder.const_add 1).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  beta_reduce
  rw [(hsum y).tsum_eq_zero_add, h0]

/-- A linear differential equation with continuous coefficient has a solution on the whole line
that starts at `1`. -/
theorem exists_solution {ω : ℝ → 𝔸} (hω : Continuous ω) :
    ∃ G : ℝ → 𝔸, G 0 = 1 ∧ ∀ s, HasDerivAt G (ω s * G s) s :=
  have ⟨_, h0, hz, hd⟩ := exists_expansion hω
  have ⟨G, _, hG⟩ := exists_hasSum_expansion hω h0 hz hd
  ⟨G, hG⟩

end LinearEquationLine
