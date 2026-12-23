import Canon.Algebra.ContinuedFractions.Value
import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
import Mathlib.Algebra.ContinuedFractions.Computation.Translations
import Mathlib.Algebra.ContinuedFractions.TerminatedStable
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.FractionRing

namespace ContinuedFractionsValueSanity

open GenContFract Real Polynomial intervalIntegral

/-- The terms of a sequence built from a stream are the stream's values. -/
theorem seq_get?_ofStream {α : Type*} (f : ℕ → α) (n : ℕ) :
    (Stream'.Seq.ofStream f).get? n = some (f n) :=
  rfl

/-- If `⌊w⌋ = b`, `w ≠ 0` and `(fract w)⁻¹ = w`, every partial denominator of the continued
fraction expansion of `w` is `b`. -/
theorem of_s_get?_of_fixed {w : ℝ} {b : ℤ} (hfl : ⌊w⌋ = b) (hfix : (Int.fract w)⁻¹ = w)
    (hw : w ≠ 0) (n : ℕ) : (GenContFract.of w).s.get? n = some ⟨1, (b : ℝ)⟩ := by
  have hfr : Int.fract w ≠ 0 := by
    intro h
    rw [h, inv_zero] at hfix
    exact hw hfix.symm
  induction n with
  | zero =>
    show (GenContFract.of w).s.head = _
    rw [GenContFract.of_s_head hfr, hfix, hfl]
  | succ n ih => rw [GenContFract.of_s_succ, hfix, ih]

/-- Agreement with Mathlib: the value of the continued fraction expansion `GenContFract.of v` of a
real number `v` is `v`.
See more: Stein, *Elementary Number Theory*, §5.3, p. 104, prose.
Catalogue: nt-def-value-of-an-infinite-continued-fraction. -/
theorem value_of (v : ℝ) : value (GenContFract.of v) = v := by
  rw [value, ← GenContFract.of_convs_eq_convs']
  exact (GenContFract.of_convergence v).limUnder_eq

/-- The infinite continued fraction `[1, 1, 1, …]` has value the golden ratio `(1 + √5)/2`.
See more: Stein, *Elementary Number Theory*, §5.3, p. 104, prose.
Catalogue: nt-def-value-of-an-infinite-continued-fraction. -/
theorem value_ofSeq_one : value (ofSeq fun _ ↦ (1 : ℝ)) = goldenRatio := by
  have hfl : ⌊goldenRatio⌋ = 1 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith [one_lt_goldenRatio, goldenRatio_lt_two]
  have hfix : (Int.fract goldenRatio)⁻¹ = goldenRatio := by
    rw [← Int.self_sub_floor, hfl]
    push_cast
    apply inv_eq_of_mul_eq_one_right
    linear_combination goldenRatio_sq
  have hs := of_s_get?_of_fixed hfl hfix goldenRatio_ne_zero
  have heq : GenContFract.of goldenRatio = ofSeq fun _ ↦ (1 : ℝ) := by
    rcases hg : GenContFract.of goldenRatio with ⟨h, s⟩
    have hh := GenContFract.of_h_eq_floor (v := goldenRatio)
    rw [hg, hfl] at hh
    unfold ofSeq
    congr 1
    · simpa using hh
    · refine Stream'.Seq.ext fun n ↦ ?_
      rw [seq_get?_ofStream]
      have := hs n
      rw [hg] at this
      simpa using this
  rw [← heq]
  exact value_of goldenRatio

/-- The infinite continued fraction `[1, 2, 2, 2, …]` has value `√2`.
See more: Stein, *Elementary Number Theory*, §5.3, p. 104, prose.
Catalogue: nt-def-value-of-an-infinite-continued-fraction. -/
theorem value_ofSeq_one_two : value (ofSeq fun n ↦ if n = 0 then (1 : ℝ) else 2) = √2 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have h1 : 1 < √2 := by nlinarith
  have hlt : √2 < 2 := by nlinarith
  have hfl1 : ⌊√2⌋ = 1 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hfl2 : ⌊√2 + 1⌋ = 2 := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hA : (Int.fract √2)⁻¹ = √2 + 1 := by
    rw [← Int.self_sub_floor, hfl1]
    push_cast
    apply inv_eq_of_mul_eq_one_right
    linear_combination h2
  have hB : (Int.fract (√2 + 1))⁻¹ = √2 + 1 := by
    rw [← Int.self_sub_floor, hfl2]
    push_cast
    apply inv_eq_of_mul_eq_one_right
    linear_combination h2
  have hfr : Int.fract √2 ≠ 0 := by
    intro h
    rw [h, inv_zero] at hA
    linarith
  have hs : ∀ n, (GenContFract.of √2).s.get? n = some ⟨1, ((2 : ℤ) : ℝ)⟩ := by
    intro n
    cases n with
    | zero =>
      show (GenContFract.of √2).s.head = _
      rw [GenContFract.of_s_head hfr, hA, hfl2]
    | succ n =>
      rw [GenContFract.of_s_succ, hA]
      exact of_s_get?_of_fixed hfl2 hB (by positivity) n
  have heq : GenContFract.of √2 = ofSeq fun n ↦ if n = 0 then (1 : ℝ) else 2 := by
    rcases hg : GenContFract.of √2 with ⟨h, s⟩
    have hh := GenContFract.of_h_eq_floor (v := √2)
    rw [hg, hfl1] at hh
    unfold ofSeq
    congr 1
    · simpa using hh
    · refine Stream'.Seq.ext fun n ↦ ?_
      rw [seq_get?_ofStream]
      have := hs n
      rw [hg] at this
      simpa using this
  rw [← heq]
  exact value_of √2

/-- Degenerate case: the terminating continued fraction `[1, 2]` has value its last convergent
`3/2` (the convergents are eventually constant).
See more: Stein, *Elementary Number Theory*, §5.3, p. 104, prose.
Catalogue: nt-def-value-of-an-infinite-continued-fraction. -/
theorem value_ofList_one_two : value (ofList (1 : ℝ) [2]) = 3 / 2 := by
  have ht : (ofList (1 : ℝ) [2]).TerminatedAt 1 := rfl
  have h : ∀ n, 1 ≤ n → (ofList (1 : ℝ) [2]).convs' n = 3 / 2 := by
    intro n hn
    rw [convs'_stable_of_terminated hn ht]
    norm_num [ofList, convs', convs'Aux, Stream'.Seq.head, Stream'.Seq.tail]
  rw [value]
  exact (tendsto_atTop_of_eventually_const (i₀ := 1) h).limUnder_eq

/-- The golden ratio `(1 + √5)/2` is a quadratic irrational (a root of `x² − x − 1`).
See more: Stein, *Elementary Number Theory*, Definition 5.5.1 (Quadratic Irrational).
Catalogue: nt-def-quadratic-irrational. -/
theorem isQuadraticIrrational_goldenRatio : IsQuadraticIrrational goldenRatio :=
  ⟨goldenRatio_irrational, 1, -1, -1, one_ne_zero, by
    push_cast
    linear_combination goldenRatio_sq⟩

/-- `√2` is a quadratic irrational (a root of `x² − 2`).
See more: Stein, *Elementary Number Theory*, Definition 5.5.1 (Quadratic Irrational).
Catalogue: nt-def-quadratic-irrational. -/
theorem isQuadraticIrrational_sqrt_two : IsQuadraticIrrational √2 :=
  ⟨irrational_sqrt_two, 1, 0, -2, one_ne_zero, by
    push_cast
    linear_combination Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)⟩

/-- Non-instance: the rational number `1/2`, a root of `x² − 1/4`, is not a quadratic irrational.
See more: Stein, *Elementary Number Theory*, Definition 5.5.1 (Quadratic Irrational).
Catalogue: nt-def-quadratic-irrational. -/
theorem not_isQuadraticIrrational_half : ¬ IsQuadraticIrrational (1 / 2) :=
  fun h ↦ h.1 ⟨1 / 2, by norm_num⟩

/-- Non-instance: Liouville's number `∑ 2^(-k!)`, irrational but transcendental, is not a quadratic
irrational.
See more: Stein, *Elementary Number Theory*, Definition 5.5.1 (Quadratic Irrational).
Catalogue: nt-def-quadratic-irrational. -/
theorem not_isQuadraticIrrational_liouvilleNumber :
    ¬ IsQuadraticIrrational (liouvilleNumber 2) := by
  rintro ⟨-, a, b, c, ha, h⟩
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  refine ((transcendental_liouvilleNumber (m := 2) le_rfl).extendScalars ℚ)
    ⟨C a * X ^ 2 + C b * X + C c, ?_, ?_⟩
  · exact ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_quadratic ha]; norm_num)
  · simpa using h

/-- `T₀ = ∫₀¹ eᵗ dt = e − 1`.
See more: Stein, *Elementary Number Theory*, §5.4.3, prose.
Catalogue: nt-def-integral-sequence-t-n-for-the-continued-fraction-of-e. -/
theorem expContFracIntegral_zero : expContFracIntegral 0 = exp 1 - 1 := by
  simp [expContFracIntegral, integral_exp]

/-- `T₁ = ∫₀¹ t (t − 1) eᵗ dt = e − 3` (negative: the sign of `(t − 1)ⁿ` is kept).
See more: Stein, *Elementary Number Theory*, §5.4.3, prose.
Catalogue: nt-def-integral-sequence-t-n-for-the-continued-fraction-of-e. -/
theorem expContFracIntegral_one : expContFracIntegral 1 = exp 1 - 3 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ exp t * (t ^ 2 - 3 * t + 3)) (x * (x - 1) * exp x) x := by
    intro x _
    refine ((hasDerivAt_exp x).fun_mul
      (((hasDerivAt_pow 2 x).fun_sub ((hasDerivAt_id' x).const_mul 3)).add_const 3)).congr_deriv ?_
    simp only [Nat.reduceSub, Nat.cast_ofNat]
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ x * (x - 1) * exp x) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ x * (x - 1) * exp x).intervalIntegrable _ _
  rw [expContFracIntegral, integral_congr (g := fun x ↦ x * (x - 1) * exp x) (fun x _ ↦ by simp),
    integral_eq_sub_of_hasDerivAt hd hint]
  norm_num

/-- `T₂ = ∫₀¹ t² (t − 1)² / 2 · eᵗ dt = 7e − 19` (the factor `1/n!` matters from `n = 2` on).
See more: Stein, *Elementary Number Theory*, §5.4.3, prose.
Catalogue: nt-def-integral-sequence-t-n-for-the-continued-fraction-of-e. -/
theorem expContFracIntegral_two : expContFracIntegral 2 = 7 * exp 1 - 19 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ exp t * (t ^ 4 - 6 * t ^ 3 + 19 * t ^ 2 - 38 * t + 38) / 2)
        (x ^ 2 * (x - 1) ^ 2 / 2 * exp x) x := by
    intro x _
    refine (((hasDerivAt_exp x).fun_mul
      (((((hasDerivAt_pow 4 x).fun_sub ((hasDerivAt_pow 3 x).const_mul 6)).fun_add
        ((hasDerivAt_pow 2 x).const_mul 19)).fun_sub ((hasDerivAt_id' x).const_mul 38)).add_const
          38)).div_const 2).congr_deriv ?_
    simp only [Nat.reduceSub, Nat.cast_ofNat]
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ 2 * (x - 1) ^ 2 / 2 * exp x)
      MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 * (x - 1) ^ 2 / 2 * exp x).intervalIntegrable _ _
  rw [expContFracIntegral,
    integral_congr (g := fun x ↦ x ^ 2 * (x - 1) ^ 2 / 2 * exp x)
      (fun x _ ↦ by norm_num [Nat.factorial]),
    integral_eq_sub_of_hasDerivAt hd hint]
  norm_num
  ring

/-- `k` times the herd `(10366482, 7460514, 7358060, 4149387; 7206360, 4893246, 3515820,
5439213)` of white, black, dappled, brown bulls and cows. -/
def scaledHerd (k : ℕ) : CattleHerd :=
  ⟨10366482 * k, 7460514 * k, 7358060 * k, 4149387 * k, 7206360 * k, 4893246 * k, 3515820 * k,
    5439213 * k⟩

/-- Every positive multiple of the herd `(10366482, 7460514, 7358060, 4149387; 7206360, 4893246,
3515820, 5439213)` is a competent solution of the cattle problem.
See more: Lenstra, *Solving the Pell equation* (MSRI Publ. 44), §2, unnumbered (lines 8–40 of the
poem).
Catalogue: nt-con-cattle-problem-of-archimedes. -/
theorem scaledHerd_isCompetentSolution (k : ℕ) (hk : 0 < k) :
    (scaledHerd k).IsCompetentSolution := by
  refine ⟨by simp only [scaledHerd]; omega, ?_⟩
  simp only [scaledHerd]
  push_cast
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- The minimal competent herd of Archimedes' cattle problem: `10366482, 7460514, 7358060,
4149387` white, black, dappled, brown bulls and `7206360, 4893246, 3515820, 5439213` cows; every
competent solution is a positive multiple of it.
See more: Lenstra, *Solving the Pell equation* (MSRI Publ. 44), §2, unnumbered (lines 8–40 of the
poem).
Catalogue: nt-con-cattle-problem-of-archimedes. -/
def minimalCompetentHerd : CattleHerd :=
  scaledHerd 1

/-- The minimal herd is a competent solution of the cattle problem.
See more: Lenstra, *Solving the Pell equation* (MSRI Publ. 44), §2, unnumbered (lines 8–40 of the
poem).
Catalogue: nt-con-cattle-problem-of-archimedes. -/
theorem minimalCompetentHerd_isCompetentSolution : minimalCompetentHerd.IsCompetentSolution :=
  scaledHerd_isCompetentSolution 1 one_pos

/-- Degenerate case: the empty herd, which satisfies the seven linear equations, is not a competent
solution (every count must be positive).
See more: Lenstra, *Solving the Pell equation* (MSRI Publ. 44), §2, unnumbered (lines 8–40 of the
poem).
Catalogue: nt-con-cattle-problem-of-archimedes. -/
theorem zero_not_isCompetentSolution : ¬ (scaledHerd 0).IsCompetentSolution := fun h ↦ by
  have := h.1.1
  simp [scaledHerd] at this

/-- Non-instance: for `k = 4456749` the competent herd has `x + y = 8913498²` white and black bulls,
but `z + t` is not triangular, so it is not a solution.
See more: Lenstra, *Solving the Pell equation* (MSRI Publ. 44), §2, unnumbered (lines 8–40 of the
poem).
Catalogue: nt-con-cattle-problem-of-archimedes. -/
theorem scaledHerd_square_not_isSolution :
    IsSquare ((scaledHerd 4456749).whiteBulls + (scaledHerd 4456749).blackBulls) ∧
      ¬ (scaledHerd 4456749).IsSolution := by
  refine ⟨⟨8913498, by norm_num [scaledHerd]⟩, ?_⟩
  rintro ⟨-, -, m, hm⟩
  simp only [scaledHerd] at hm
  rcases le_or_gt m 10127763 with h | h
  · have := Nat.mul_le_mul h (Nat.add_le_add_right h 1)
    rw [← hm] at this
    norm_num at this
  · have h' : 10127764 ≤ m := by omega
    have := Nat.mul_le_mul h' (Nat.add_le_add_right h' 1)
    rw [← hm] at this
    norm_num at this

/-- Non-instance: for `k = 23014893` the competent herd has `z + t = m (m + 1)/2` dappled and brown
bulls with `m = 23014893`, but `x + y` is not a square, so it is not a solution.
See more: Lenstra, *Solving the Pell equation* (MSRI Publ. 44), §2, unnumbered (lines 8–40 of the
poem).
Catalogue: nt-con-cattle-problem-of-archimedes. -/
theorem scaledHerd_triangular_not_isSolution :
    (∃ m : ℕ, 2 * ((scaledHerd 23014893).dappledBulls + (scaledHerd 23014893).brownBulls) =
      m * (m + 1)) ∧ ¬ (scaledHerd 23014893).IsSolution := by
  refine ⟨⟨23014893, by norm_num [scaledHerd]⟩, ?_⟩
  rintro ⟨-, ⟨r, hr⟩, -⟩
  simp only [scaledHerd] at hr
  rcases le_or_gt r 20255527 with h | h
  · have := Nat.mul_le_mul h h
    rw [← hr] at this
    norm_num at this
  · have h' : 20255528 ≤ r := by omega
    have := Nat.mul_le_mul h' h'
    rw [← hr] at this
    norm_num at this

end ContinuedFractionsValueSanity
