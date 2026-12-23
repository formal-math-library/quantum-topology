import Canon.Complexity.ComputableNumber
import Canon.Complexity.Basic.Sanity
import Canon.Complexity.Encoding.Sanity
import Canon.Lemmas.Complexity.SqrtTwoBinary
import Canon.Lemmas.TM2.Countable
import Canon.Lemmas.TM2.SqrtTwoMachine
import Canon.Lemmas.UnitaryApprox.ApproxDecimal
import Canon.Quantum.Circuit.Sanity
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tests for efficiently computable complex numbers

For `Complexity.IsEfficientlyComputable`: Gaussian rationals are efficiently computable; so are
the irrational numbers `± 1/√2` and `e^{πi/4}`, hence all entries of the standard gates; the
approximations of an efficiently computable number are polynomially short and determine it; there
are only countably many efficiently computable numbers, so some real number is not efficiently
computable, but they are dense in `ℂ`; they are closed under sums, products and powers, are
given by their real and imaginary parts, and for real numbers are the numbers with a decimal
black box that answers in polynomial time; with the accuracy written in binary instead of unary, not
even `1/√2` could be approximated in polynomial time.
-/

namespace Complexity

open Turing Computability

/-- The word that writes a pair of rational numbers determines the pair. -/
theorem ratPairCode_injective : Function.Injective
    fun q : ℚ × ℚ => intListCode [q.1.num, q.1.den, q.2.num, q.2.den] := by
  intro q q' h
  have h' := intListCode_injective h
  simp only [List.cons.injEq, Nat.cast_inj, and_true] at h'
  exact Prod.ext (Rat.ext h'.1 h'.2.1) (Rat.ext h'.2.2.1 h'.2.2.2)

/-- Example: every Gaussian rational `a + b i` is efficiently computable; the machine erases its
input and writes the numerators and denominators of `a` and `b`. -/
theorem isEfficientlyComputable_gaussianRat (a b : ℚ) :
    IsEfficientlyComputable (a + b * Complex.I) := by
  refine ⟨fun _ => (a, b), ?_, fun n => by simp⟩
  exact inFP_const (fun n : ℕ => List.replicate n true)
    (fun q : ℚ × ℚ => intListCode [q.1.num, q.1.den, q.2.num, q.2.den])
    (List.replicate_left_injective true) ratPairCode_injective (a, b)

/-- Value: `0` is efficiently computable. -/
theorem isEfficientlyComputable_zero : IsEfficientlyComputable 0 := by
  simpa using isEfficientlyComputable_gaussianRat 0 0

/-- Value: `1` is efficiently computable. -/
theorem isEfficientlyComputable_one : IsEfficientlyComputable 1 := by
  simpa using isEfficientlyComputable_gaussianRat 1 0

/-- Value: the imaginary unit is efficiently computable. -/
theorem isEfficientlyComputable_I : IsEfficientlyComputable Complex.I := by
  simpa using isEfficientlyComputable_gaussianRat 0 1

/-- Value: `-3/4 + i/2`, a matrix entry that is no Gaussian integer, is efficiently
computable. -/
theorem isEfficientlyComputable_neg_three_quarters_add_half_I :
    IsEfficientlyComputable (-3 / 4 + 1 / 2 * Complex.I) := by
  have h := isEfficientlyComputable_gaussianRat (-3 / 4) (1 / 2)
  have e : (((-3 / 4 : ℚ) : ℂ) + ((1 / 2 : ℚ) : ℂ) * Complex.I) = -3 / 4 + 1 / 2 * Complex.I := by
    norm_num
  rwa [e] at h

/-! ### The entries of the standard gates -/

/-- The rational number `± q / p` for the `n`-th pair `(p, q)` of `Complexity.sqrtTwoPair`, in
lowest terms; the sign is negative when `sg` holds. -/
def sqrtTwoRat (sg : Bool) (n : ℕ) : ℚ :=
  Rat.mk' (bif sg then -((sqrtTwoPair n).2 : ℤ) else (sqrtTwoPair n).2) (sqrtTwoPair n).1
    (sqrtTwoPair_pos n).1.ne' (by
      have h := (coprime_sqrtTwoPair n).symm
      cases sg <;> simpa using h)

/-- The word that writes the numerator and the denominator of `sqrtTwoRat sg n`. -/
theorem binaryInt_sqrtTwoRat (sg : Bool) (n : ℕ) (w : List Γ') :
    binaryInt (sqrtTwoRat sg n).num ++
        Γ'.comma :: (binaryInt (sqrtTwoRat sg n).den ++ Γ'.comma :: w) =
      Γ'.bit sg :: FinTM2.SqrtTwo.numeral (sqrtTwoPair n).2 ++
        Γ'.comma ::
          (Γ'.bit false :: FinTM2.SqrtTwo.numeral (sqrtTwoPair n).1 ++ Γ'.comma :: w) := by
  have hp := (sqrtTwoPair_pos n).1
  have hq := (sqrtTwoPair_pos n).2
  have e₁ : (sqrtTwoRat sg n).num = bif sg then -((sqrtTwoPair n).2 : ℤ) else (sqrtTwoPair n).2 :=
    rfl
  have e₂ : (sqrtTwoRat sg n).den = (sqrtTwoPair n).1 := rfl
  rw [e₁, e₂]
  cases sg <;>
    simp [binaryInt, binaryNat, FinTM2.SqrtTwo.numeral, hp.ne', hq.ne', hq]

/-- The approximations `± q / p`, with imaginary part `0` or `± q / p`, are written in polynomial
time: the machine `Turing.FinTM2.sqrtTwoAux` adds in binary. -/
theorem inFP_sqrtTwoRat (sg : Bool) (im : Option Bool) :
    InFP (fun n : ℕ => List.replicate n true)
      (fun q : ℚ × ℚ => intListCode [q.1.num, q.1.den, q.2.num, q.2.den])
      fun n => (sqrtTwoRat sg n, match im with
        | none => 0
        | some t => sqrtTwoRat t n) := by
  refine ⟨List.replicate_left_injective true, ratPairCode_injective, FinTM2.sqrtTwoAux sg im,
    (2 * Polynomial.X + 9) ^ 2, fun n => ?_⟩
  have h := FinTM2.sqrtTwoAux_outputsInTime sg im n
  have e : intListCode [(sqrtTwoRat sg n).num, ((sqrtTwoRat sg n).den : ℤ),
      (match im with
        | none => (0 : ℚ)
        | some t => sqrtTwoRat t n).num,
      ((match im with
        | none => (0 : ℚ)
        | some t => sqrtTwoRat t n).den : ℤ)] =
      FinTM2.SqrtTwo.word sg im (sqrtTwoPair n).1 (sqrtTwoPair n).2 := by
    cases im with
    | none =>
      simp only [intListCode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.append_assoc, List.singleton_append, FinTM2.SqrtTwo.word,
        FinTM2.SqrtTwo.tailWord]
      rw [binaryInt_sqrtTwoRat]
      simp [binaryInt, binaryNat]
    | some t =>
      simp only [intListCode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.append_assoc, List.singleton_append, FinTM2.SqrtTwo.word,
        FinTM2.SqrtTwo.tailWord]
      rw [binaryInt_sqrtTwoRat, binaryInt_sqrtTwoRat]
  unfold OutputsWithin
  beta_reduce
  rw [e]
  simpa using h

/-- The number `sqrtTwoRat sg n` is `± q / p`. -/
theorem cast_sqrtTwoRat (sg : Bool) (n : ℕ) :
    ((sqrtTwoRat sg n : ℚ) : ℝ) =
      (bif sg then -1 else 1) * (((sqrtTwoPair n).2 : ℝ) / (sqrtTwoPair n).1) := by
  have e₁ : (sqrtTwoRat sg n).num = bif sg then -((sqrtTwoPair n).2 : ℤ) else (sqrtTwoPair n).2 :=
    rfl
  have e₂ : (sqrtTwoRat sg n).den = (sqrtTwoPair n).1 := rfl
  rw [Rat.cast_def, e₁, e₂]
  cases sg <;> simp [neg_div]

/-- The numbers `q / p` tend to `1/√2`, faster than `2⁻ⁿ / √2`. -/
theorem sqrt_two_mul_abs_sqrtTwoRat_sub_le (n : ℕ) :
    Real.sqrt 2 * |((sqrtTwoRat false n : ℚ) : ℝ) - (Real.sqrt 2)⁻¹| ≤ 2⁻¹ ^ n := by
  have h := sqrt_two_mul_abs_sqrtTwoPair_sub_le n
  rw [cast_sqrtTwoRat]
  simp only [cond_false, one_mul]
  have h1 : (0 : ℝ) ≤ 2⁻¹ ^ n := by positivity
  have h2 : (2⁻¹ : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

/-- Value: `1/√2`, an irrational number and an entry of the Hadamard gate, is efficiently
computable. The fractions `q / p` with `(p, q) = (1, 1), (3, 2), (7, 5), (17, 12), …`, each pair
`(p, q)` followed by `(p + 2 q, p + q)`, are in lowest terms, are written in polynomial time and
tend to `1/√2` fast enough. -/
theorem isEfficientlyComputable_inv_sqrt_two :
    IsEfficientlyComputable ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  refine ⟨_, inFP_sqrtTwoRat false none, fun n => ?_⟩
  have h := sqrt_two_mul_abs_sqrtTwoRat_sub_le n
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  have e : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ -
      (((sqrtTwoRat false n : ℚ) : ℂ) + ((0 : ℚ) : ℂ) * Complex.I) =
      (((Real.sqrt 2)⁻¹ - ((sqrtTwoRat false n : ℚ) : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  nlinarith [abs_nonneg (((sqrtTwoRat false n : ℚ) : ℝ) - (Real.sqrt 2)⁻¹)]

/-- Value: `-1/√2`, an entry of the Hadamard gate, is efficiently computable. -/
theorem isEfficientlyComputable_neg_inv_sqrt_two :
    IsEfficientlyComputable (-((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
  refine ⟨_, inFP_sqrtTwoRat true none, fun n => ?_⟩
  have h := sqrt_two_mul_abs_sqrtTwoRat_sub_le n
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  have e : -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ -
      (((sqrtTwoRat true n : ℚ) : ℂ) + ((0 : ℚ) : ℂ) * Complex.I) =
      ((((sqrtTwoRat false n : ℚ) : ℝ) - (Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    have c : ((sqrtTwoRat true n : ℚ) : ℝ) = -((sqrtTwoRat false n : ℚ) : ℝ) := by
      rw [cast_sqrtTwoRat, cast_sqrtTwoRat]
      simp
    have c' : ((sqrtTwoRat true n : ℚ) : ℂ) = -((sqrtTwoRat false n : ℚ) : ℂ) := by
      exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) c
    rw [c']
    push_cast
    ring
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  nlinarith [abs_nonneg (((sqrtTwoRat false n : ℚ) : ℝ) - (Real.sqrt 2)⁻¹)]

/-- Value: `e^{πi/4} = (1 + i)/√2`, the entry of the `π/8` gate, is efficiently computable: the
real and the imaginary part are both approximated by the fractions `q / p`. -/
theorem isEfficientlyComputable_exp_pi_div_four :
    IsEfficientlyComputable (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)) := by
  refine ⟨_, inFP_sqrtTwoRat false (some false), fun n => ?_⟩
  have h := sqrt_two_mul_abs_sqrtTwoRat_sub_le n
  have hs : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    field_simp
    linarith
  have e : Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) -
      (((sqrtTwoRat false n : ℚ) : ℂ) + ((sqrtTwoRat false n : ℚ) : ℂ) * Complex.I) =
      ((((Real.sqrt 2)⁻¹ - ((sqrtTwoRat false n : ℚ) : ℝ) : ℝ) : ℂ)) * (1 + Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
      Real.sin_pi_div_four, hs]
    push_cast
    ring
  have h11 : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
    have := Complex.norm_add_mul_I 1 1
    norm_num at this
    exact this
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, h11, abs_sub_comm, mul_comm]
  exact h

/-- The entries of the Hadamard matrix are efficiently computable. -/
theorem isEfficientlyComputable_hMatrix (x y : Fin 1 → Bool) :
    IsEfficientlyComputable (Quantum.hMatrix x y) := by
  unfold Quantum.hMatrix
  rw [Matrix.of_apply]
  split_ifs
  · simpa using isEfficientlyComputable_neg_inv_sqrt_two
  · simpa using isEfficientlyComputable_inv_sqrt_two

/-- The entries of the `π/8` matrix are efficiently computable. -/
theorem isEfficientlyComputable_tMatrix (x y : Fin 1 → Bool) :
    IsEfficientlyComputable (Quantum.tMatrix x y) := by
  unfold Quantum.tMatrix
  rw [Matrix.diagonal_apply]
  split_ifs
  · exact isEfficientlyComputable_exp_pi_div_four
  · exact isEfficientlyComputable_one
  · exact isEfficientlyComputable_zero

/-- The entries of the controlled NOT matrix are efficiently computable. -/
theorem isEfficientlyComputable_cnotMatrix (x y : Fin 2 → Bool) :
    IsEfficientlyComputable (Quantum.cnotMatrix x y) := by
  unfold Quantum.cnotMatrix
  rw [Matrix.of_apply]
  split_ifs
  · exact isEfficientlyComputable_one
  · exact isEfficientlyComputable_zero

/-- Example: every entry of the matrices of the standard gate set (Hadamard, `π/8`, controlled
NOT) is efficiently computable: the entries are `0`, `1`, `± 1/√2` and `e^{πi/4}`. -/
theorem isEfficientlyComputable_standardGates (i : Fin 3)
    (x y : Fin (Quantum.standardGates i).1 → Bool) :
    IsEfficientlyComputable ((Quantum.standardGates i).2.1 x y) := by
  revert x y
  fin_cases i
  · exact isEfficientlyComputable_hMatrix
  · exact isEfficientlyComputable_tMatrix
  · exact isEfficientlyComputable_cnotMatrix

/-! ### The decimal black box, and closure properties -/

/-- Comparison: the notion of the real numbers with a decimal black box. A real number is
efficiently computable exactly when some machine, on `m` in unary, writes in time polynomial in
`m` an integer `N` with `|x - N / 10 ^ m| ≤ 10⁻ᵐ`. -/
theorem isEfficientlyComputable_iff_decimal_box (x : ℝ) :
    IsEfficientlyComputable (x : ℂ) ↔ ∃ N : ℕ → ℤ,
      InFP (fun m : ℕ => List.replicate m true) (fun z : ℤ => intListCode [z]) N ∧
        ∀ m : ℕ, |x - (N m : ℝ) / 10 ^ m| ≤ ((10 : ℝ) ^ m)⁻¹ :=
  isEfficientlyComputable_ofReal_iff_decimal

/-- Comparison: a complex number is efficiently computable exactly when its real and its
imaginary part have decimal black boxes that answer in polynomial time. -/
theorem isEfficientlyComputable_iff_decimal_boxes (z : ℂ) :
    IsEfficientlyComputable z ↔
      (∃ N : ℕ → ℤ, InFP (fun m : ℕ => List.replicate m true) (fun a : ℤ => intListCode [a]) N ∧
        ∀ m : ℕ, |z.re - (N m : ℝ) / 10 ^ m| ≤ ((10 : ℝ) ^ m)⁻¹) ∧
      ∃ N : ℕ → ℤ, InFP (fun m : ℕ => List.replicate m true) (fun a : ℤ => intListCode [a]) N ∧
        ∀ m : ℕ, |z.im - (N m : ℝ) / 10 ^ m| ≤ ((10 : ℝ) ^ m)⁻¹ := by
  rw [isEfficientlyComputable_iff_re_im, isEfficientlyComputable_ofReal_iff_decimal,
    isEfficientlyComputable_ofReal_iff_decimal]

/-- Property: a sum of efficiently computable numbers is efficiently computable. -/
theorem IsEfficientlyComputable.add {z w : ℂ} (hz : IsEfficientlyComputable z)
    (hw : IsEfficientlyComputable w) : IsEfficientlyComputable (z + w) :=
  isEfficientlyComputable_iff_isApproxComputable.2
    ((isEfficientlyComputable_iff_isApproxComputable.1 hz).add
      (isEfficientlyComputable_iff_isApproxComputable.1 hw))

/-- Property: the opposite of an efficiently computable number is efficiently computable. -/
theorem IsEfficientlyComputable.neg {z : ℂ} (hz : IsEfficientlyComputable z) :
    IsEfficientlyComputable (-z) :=
  isEfficientlyComputable_iff_isApproxComputable.2
    (isEfficientlyComputable_iff_isApproxComputable.1 hz).neg

/-- Property: a product of efficiently computable numbers is efficiently computable. -/
theorem IsEfficientlyComputable.mul {z w : ℂ} (hz : IsEfficientlyComputable z)
    (hw : IsEfficientlyComputable w) : IsEfficientlyComputable (z * w) :=
  isEfficientlyComputable_iff_isApproxComputable.2
    ((isEfficientlyComputable_iff_isApproxComputable.1 hz).mul
      (isEfficientlyComputable_iff_isApproxComputable.1 hw))

/-- Property: the powers of an efficiently computable number are efficiently computable. -/
theorem IsEfficientlyComputable.pow {z : ℂ} (hz : IsEfficientlyComputable z) (v : ℕ) :
    IsEfficientlyComputable (z ^ v) := by
  induction v with
  | zero => simpa using isEfficientlyComputable_one
  | succ v ih => rw [pow_succ]; exact ih.mul hz

/-- Value: the third power `e^{3πi/4}` of the entry of the `π/8` gate is efficiently
computable. -/
theorem isEfficientlyComputable_exp_three_pi_div_four :
    IsEfficientlyComputable (Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) ^ 3) :=
  isEfficientlyComputable_exp_pi_div_four.pow 3

/-! ### Properties -/

/-- Property: two numbers with the same approximations to within `2⁻ⁿ` for every `n` are
equal. -/
theorem eq_of_forall_norm_sub_le {z z' : ℂ} (u : ℕ → ℂ) (h : ∀ n, ‖z - u n‖ ≤ 2⁻¹ ^ n)
    (h' : ∀ n, ‖z' - u n‖ ≤ 2⁻¹ ^ n) : z = z' := by
  have key : ∀ n : ℕ, ‖z - z'‖ ≤ 2 * 2⁻¹ ^ n := fun n => by
    have e : z - z' = (z - u n) - (z' - u n) := by ring
    have := norm_sub_le (z - u n) (z' - u n)
    rw [e]
    linarith [h n, h' n]
  have lim : Filter.Tendsto (fun n : ℕ => 2 * (2⁻¹ : ℝ) ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul 2
  have h0 : ‖z - z'‖ ≤ 0 := ge_of_tendsto' lim key
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

/-- Property: an efficiently computable number has approximations to within `2⁻ⁿ` whose
numerators and denominators have polynomially many digits in `n`. -/
theorem IsEfficientlyComputable.exists_short_approximation {z : ℂ}
    (h : IsEfficientlyComputable z) :
    ∃ (f : ℕ → ℚ × ℚ) (q : Polynomial ℕ), ∀ n,
      ‖z - ((f n).1 + (f n).2 * Complex.I)‖ ≤ 2⁻¹ ^ n ∧
      (intListCode [(f n).1.num, (f n).1.den, (f n).2.num, (f n).2.den]).length ≤ q.eval n := by
  obtain ⟨f, hf, hz⟩ := h
  obtain ⟨q, hq⟩ := hf.exists_length_out_le
  refine ⟨f, q, fun n => ⟨hz n, ?_⟩⟩
  simpa using hq n

/-- Non-example (why the accuracy is given in unary): `1/√2` is efficiently computable, but no
function in FP gives approximations of it to within `2⁻ⁿ` when `n` is written in binary. A
fraction that close to `1/√2` has a denominator of at least `n / 2 - 2` digits, and a machine
that runs in time polynomial in the number of digits of `n` cannot write it. -/
theorem isEfficientlyComputable_inv_sqrt_two_and_not_binary :
    IsEfficientlyComputable ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ∧
      ¬ ∃ f : ℕ → ℚ × ℚ,
        InFP binaryNat (fun q : ℚ × ℚ => intListCode [q.1.num, q.1.den, q.2.num, q.2.den]) f ∧
          ∀ n : ℕ, ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹ - ((f n).1 + (f n).2 * Complex.I)‖ ≤ 2⁻¹ ^ n :=
  ⟨isEfficientlyComputable_inv_sqrt_two, fun ⟨_, hf, h⟩ => not_inFP_binaryNat_inv_sqrt_two hf h⟩

/-- Property: there are only countably many efficiently computable numbers, since there are
only countably many machines and the approximations determine the number. -/
theorem countable_setOf_isEfficientlyComputable :
    {z : ℂ | IsEfficientlyComputable z}.Countable := by
  have hS := TM2ComputableAux.countable_computed (fun n : ℕ => List.replicate n true)
    (fun q : ℚ × ℚ => intListCode [q.1.num, q.1.den, q.2.num, q.2.den]) ratPairCode_injective
  refine (hS.biUnion (t := fun f _ => {z : ℂ | ∀ n : ℕ,
    ‖z - ((f n).1 + (f n).2 * Complex.I)‖ ≤ 2⁻¹ ^ n}) fun f _ => ?_).mono ?_
  · exact Set.Subsingleton.countable fun z hz z' hz' => eq_of_forall_norm_sub_le _ hz hz'
  · rintro z ⟨f, ⟨-, -, M, p, hM⟩, hz⟩
    exact Set.mem_biUnion (x := f) ⟨M, fun n => ⟨_, hM n⟩⟩ hz

/-- Property: the efficiently computable numbers are dense in `ℂ`, since they contain the
Gaussian rationals. -/
theorem dense_setOf_isEfficientlyComputable : Dense {z : ℂ | IsEfficientlyComputable z} := by
  rw [Metric.dense_iff]
  intro z r hr
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show z.re - r / 2 < z.re + r / 2 by linarith)
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (show z.im - r / 2 < z.im + r / 2 by linarith)
  refine ⟨a + b * Complex.I, ?_, isEfficientlyComputable_gaussianRat a b⟩
  rw [Metric.mem_ball, dist_comm, Complex.dist_eq]
  have hre : (z - (a + b * Complex.I)).re = z.re - a := by simp
  have him : (z - (a + b * Complex.I)).im = z.im - b := by simp
  calc ‖z - (a + b * Complex.I)‖
      ≤ |(z - (a + b * Complex.I)).re| + |(z - (a + b * Complex.I)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ < r / 2 + r / 2 := by
        rw [hre, him]
        exact add_lt_add (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
    _ = r := by ring

/-- Non-example: some real number is not efficiently computable. -/
theorem exists_real_not_isEfficientlyComputable : ∃ x : ℝ, ¬ IsEfficientlyComputable x := by
  by_contra hall
  simp only [not_exists, not_not] at hall
  refine Cardinal.not_countable_real ?_
  have := countable_setOf_isEfficientlyComputable.preimage_of_injOn
    (f := fun x : ℝ => (x : ℂ)) (Complex.ofReal_injective.injOn)
  exact this.mono fun x _ => hall x

end Complexity
