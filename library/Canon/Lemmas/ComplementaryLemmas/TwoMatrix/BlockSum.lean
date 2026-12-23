import Canon.Lemmas.ComplementaryLemmas.TwoMatrix.Traces

/-!
# The Schwinger–Dyson equation, summed over the powers in one block

* `blockFactor`: the weight of a block in the mixed trace of the two matrices.
* `block_equation`: the equation for a power series in the matrix of one block.
-/

open MvPolynomial Finset Matrix

noncomputable section

namespace ComplementaryLemmas.TwoMatrix

open RandomMatrix

variable {m : TwoMatrixModel}

/-- The factor of the block `i`: `1` for `k = l = 0`, and `-(T/n) Tr A^(k-1) B^(l-1)` for positive
`k` and `l`. -/
def blockFactor (s : Bool) (i : Fin m.d) : ℕ → ℕ → PowerSeries (MvPolynomial m.Var ℂ)
  | 0, 0 => 1
  | k + 1, l + 1 => -(m.size : ℂ)⁻¹ •
      (PowerSeries.X ^ 2 * scale (m.entryMatrix s i ^ k * m.entryMatrix (!s) i ^ l).trace)
  | _, _ => 0

/-- `-(T/n) ⟨Tr h(A) B^l · f r⟩`, up to `s^N`. -/
def blockSum (N : ℕ) (s : Bool) (a : Fin m.d) (h : PowerSeries ℂ) (l : ℕ)
    (f r : PowerSeries (MvPolynomial m.Var ℂ)) : ℂ :=
  -(m.size : ℂ)⁻¹ * jetAverage m N (jet N f * (jet N PowerSeries.X ^ 2 *
    (nilValue N (jetMatrix m N s a) h * jetMatrix m N (!s) a ^ l).trace * jet N r))

/-- The sum over the powers of the first matrix. -/
theorem sum_average_blockFactor (N : ℕ) (s : Bool) (a : Fin m.d) (h : PowerSeries ℂ) (l : ℕ)
    (f r : PowerSeries (MvPolynomial m.Var ℂ)) :
    ∑ k ∈ range (N + 1), (if k = 0 then 0 else PowerSeries.coeff (k - 1) h) *
      average m N (f * (blockFactor s a k (l + 1) * r)) =
        blockSum N s a h l f r := by
  have h1 (k : ℕ) : average m N (f * (blockFactor s a (k + 1) (l + 1) * r)) =
      -(m.size : ℂ)⁻¹ * jetAverage m N (jet N f * (jet N PowerSeries.X ^ 2 *
        (jetMatrix m N s a ^ k * jetMatrix m N (!s) a ^ l).trace * jet N r)) := by
    rw [jetMatrix_pow_mul_pow, ← jetScale_trace, ← jetAverage_jet]
    simp only [blockFactor, map_mul, smul_mul_assoc, mul_smul_comm, map_smul, map_pow, smul_eq_mul]
    rfl
  have h2 : (nilValue N (jetMatrix m N s a) h * jetMatrix m N (!s) a ^ l).trace =
      ∑ k ∈ range (N + 1), PowerSeries.coeff k h •
        (jetMatrix m N s a ^ k * jetMatrix m N (!s) a ^ l).trace := by
    rw [nilValue, Finset.sum_mul, trace_sum]
    exact sum_congr rfl fun k _ => by rw [smul_mul_assoc, trace_smul]
  have h3 : jet N PowerSeries.X ^ 2 *
      (jetMatrix m N s a ^ N * jetMatrix m N (!s) a ^ l).trace = 0 := by
    rw [jetMatrix_pow_mul_pow, ← jetScale_trace]
    exact jet_X_pow_mul_jetScale (isHomogeneous_trace s (!s) a N l) (by omega)
  rw [blockSum, Finset.sum_range_succ', if_pos rfl, zero_mul, add_zero, h2, Finset.sum_range_succ,
    mul_add, mul_smul_comm, h3, smul_zero, add_zero, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
    map_sum, Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [if_neg k.succ_ne_zero, h1, Nat.add_sub_cancel]
  simp only [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
  ring

/-- The sum over the powers of both matrices. -/
theorem sum_sum_average_blockFactor (N : ℕ) (s : Bool) (a : Fin m.d) (h : PowerSeries ℂ)
    (g : ℕ → ℂ) (f r : PowerSeries (MvPolynomial m.Var ℂ)) :
    ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1), (if k = 0 then 0 else PowerSeries.coeff (k - 1) h) *
      g l * average m N (f * (blockFactor s a k l * r)) =
        ∑ l ∈ range N, g (l + 1) * blockSum N s a h l f r := by
  rw [Finset.sum_comm, Finset.sum_range_succ']
  have h1 : ∑ k ∈ range (N + 1), (if k = 0 then 0 else PowerSeries.coeff (k - 1) h) *
      g 0 * average m N (f * (blockFactor s a k 0 * r)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    cases k with
    | zero => rw [if_pos rfl, zero_mul, zero_mul]
    | succ k =>
      rw [show blockFactor s a (k + 1) 0 = 0 from rfl, zero_mul, mul_zero, map_zero, mul_zero]
  rw [h1, add_zero]
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_average_blockFactor, Finset.mul_sum]
  exact sum_congr rfl fun k _ => by ring

/-- The sum vanishes in high degree. -/
theorem blockSum_self (N : ℕ) (s : Bool) (a : Fin m.d) (h : PowerSeries ℂ)
    (f r : PowerSeries (MvPolynomial m.Var ℂ)) : blockSum N s a h N f r = 0 := by
  have h1 : jet N PowerSeries.X ^ 2 *
      (nilValue N (jetMatrix m N s a) h * jetMatrix m N (!s) a ^ N).trace = 0 := by
    rw [nilValue, Finset.sum_mul, trace_sum, Finset.mul_sum]
    refine sum_eq_zero fun k _ => ?_
    rw [smul_mul_assoc, trace_smul, mul_smul_comm, jetMatrix_pow_mul_pow, ← jetScale_trace,
      jet_X_pow_mul_jetScale (isHomogeneous_trace s (!s) a k N) (by omega), smul_zero]
  rw [blockSum, h1, zero_mul, mul_zero, map_zero, mul_zero]

/-- `(T/n) Tr A_b^i`. -/
def traceFactor (s : Bool) (b : Fin m.d) (i : ℕ) : PowerSeries (MvPolynomial m.Var ℂ) :=
  (m.size : ℂ)⁻¹ • (PowerSeries.X ^ 2 * scale (m.entryMatrix s b ^ i).trace)

/-- The series without its first `i + 1` terms, divided by `u^(i + 1)`. -/
def shiftSeries (i : ℕ) (h : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => PowerSeries.coeff (k + (i + 1)) h

/-- The sum with the trace of another power. -/
theorem blockSum_traceFactor (N : ℕ) (s : Bool) (a b : Fin m.d) (h : PowerSeries ℂ) (l i : ℕ)
    (r : PowerSeries (MvPolynomial m.Var ℂ)) : blockSum N s a h l (traceFactor s b i) r =
      -(m.size : ℂ)⁻¹ * (m.size : ℂ)⁻¹ * jetAverage m N (jet N PowerSeries.X ^ 2 *
        ((jetMatrix m N s b ^ i).trace * (nilValue N (jetMatrix m N s a) h *
          jetMatrix m N (!s) a ^ l).trace) * jet N (PowerSeries.X ^ 2 * r)) := by
  have h1 : jet N (scale (m.entryMatrix s b ^ i).trace) = (jetMatrix m N s b ^ i).trace := by
    rw [jetMatrix_pow, ← jetScale_trace]
    rfl
  rw [blockSum, traceFactor, map_smul, map_mul (jet N), h1, smul_mul_assoc, map_smul, smul_eq_mul,
    ← mul_assoc, map_pow, map_mul (jet N), map_pow]
  refine congrArg _ (congrArg _ ?_)
  ring

/-- A derivation of the coefficients does not see powers of `s`. -/
theorem coeffDerivation_X_pow_mul {R : Type*} [CommRing R] [Algebra ℂ R] (D : Derivation ℂ R R)
    (k : ℕ) {r : PowerSeries R} (hr : coeffDerivation D r = 0) :
    coeffDerivation D (PowerSeries.X ^ k * r) = 0 := by
  ext1 n
  have h := congrArg (PowerSeries.coeff (n - k)) hr
  rw [coeff_coeffDerivation, map_zero] at h
  rw [coeff_coeffDerivation, PowerSeries.coeff_X_pow_mul', map_zero]
  split_ifs
  · exact h
  · exact map_zero D

/-- **The Schwinger–Dyson equation** for the sums over the powers. -/
theorem blockSum_potential_mul (N : ℕ) (s : Bool) (a : Fin m.d) (h : PowerSeries ℂ) (l : ℕ)
    {r : PowerSeries (MvPolynomial m.Var ℂ)}
    (hr : ∀ p q, coeffDerivation (pderiv (⟨a, s, p, q⟩ : m.Var)) r = 0) :
    blockSum N s a (potential m s a * h) l 1 r - saddle m (!s) a * blockSum N s a h l 1 r -
      blockSum N s a h (l + 1) 1 r =
      ∑ i ∈ range (N + 1), blockSum N s a (shiftSeries i h) l (traceFactor s a i) r +
        ∑ b ∈ univ.erase a, ∑ i ∈ range (N + 1), blockSum N s a
          ((PowerSeries.C (saddle m s a - saddle m s b) + PowerSeries.X)⁻¹ ^ (i + 1) * h) l
            (traceFactor s b i) r := by
  have h1 := jetAverage_nilValue N s a h l
    (f := PowerSeries.X ^ 2 * r) fun p q => coeffDerivation_X_pow_mul _ 2 (hr p q)
  have h2 : blockSum N s a (potential m s a * h) l 1 r -
      saddle m (!s) a * blockSum N s a h l 1 r - blockSum N s a h (l + 1) 1 r =
      -(m.size : ℂ)⁻¹ * jetAverage m N (((nilValue N (jetMatrix m N s a) (potential m s a) -
        saddle m (!s) a • 1 - jetMatrix m N (!s) a) * (nilValue N (jetMatrix m N s a) h *
          jetMatrix m N (!s) a ^ l)).trace * jet N (PowerSeries.X ^ 2 * r)) := by
    have h4 : ((nilValue N (jetMatrix m N s a) (potential m s a) - saddle m (!s) a • 1 -
        jetMatrix m N (!s) a) * (nilValue N (jetMatrix m N s a) h *
          jetMatrix m N (!s) a ^ l)).trace =
        (nilValue N (jetMatrix m N s a) (potential m s a * h) * jetMatrix m N (!s) a ^ l).trace -
        saddle m (!s) a • (nilValue N (jetMatrix m N s a) h * jetMatrix m N (!s) a ^ l).trace -
        (nilValue N (jetMatrix m N s a) h * jetMatrix m N (!s) a ^ (l + 1)).trace := by
      rw [nilValue_mul (jetMatrix_pow_eq_zero m s a N.lt_succ_self), sub_mul, sub_mul, trace_sub,
        trace_sub, trace_mul_comm (jetMatrix m N (!s) a),
        Matrix.mul_assoc _ _ (jetMatrix m N (!s) a), ← pow_succ, Matrix.smul_mul, Matrix.one_mul,
        trace_smul, Matrix.mul_assoc]
    rw [h4, map_mul (jet N), map_pow, sub_mul, sub_mul, map_sub, map_sub, smul_mul_assoc, map_smul,
      blockSum, blockSum, blockSum, map_one, smul_eq_mul]
    simp only [one_mul]
    have h5 (t : JetRing m.Var N) : t * (jet N PowerSeries.X ^ 2 * jet N r) =
      jet N PowerSeries.X ^ 2 * t * jet N r := by ring
    simp only [h5]
    ring
  have h3 (i : ℕ) : ∑ j ∈ range (N + 1), PowerSeries.coeff (i + j + 1) h •
      ((jetMatrix m N s a ^ i).trace * (jetMatrix m N s a ^ j * jetMatrix m N (!s) a ^ l).trace) =
      (jetMatrix m N s a ^ i).trace * (nilValue N (jetMatrix m N s a) (shiftSeries i h) *
          jetMatrix m N (!s) a ^ l).trace := by
    rw [nilValue, Finset.sum_mul, trace_sum, Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [shiftSeries, PowerSeries.coeff_mk, smul_mul_assoc, trace_smul, mul_smul_comm,
      show j + (i + 1) = i + j + 1 by omega]
  simp only [blockSum_traceFactor, ← mul_sum, ← map_sum, ← Finset.sum_mul, ← mul_add, ← map_add,
    ← add_mul]
  rw [h2]
  by_cases hn : (m.size : ℂ) = 0
  · simp [hn]
  · simp only [h3] at h1
    rw [← h1]
    field_simp

/-- The terms without the block `a`. -/
theorem sum_coeff_mul_average (N : ℕ) (s : Bool) (a : Fin m.d) (h : PowerSeries ℂ)
    (r : PowerSeries (MvPolynomial m.Var ℂ)) :
    ∑ i ∈ range (N + 1), PowerSeries.coeff i h * average m N (traceFactor s a i * r) =
      -blockSum N s a h 0 1 r := by
  have h1 (i : ℕ) : average m N (traceFactor s a i * r) = (m.size : ℂ)⁻¹ * jetAverage m N
      (jet N PowerSeries.X ^ 2 * (jetMatrix m N s a ^ i).trace * jet N r) := by
    rw [traceFactor, smul_mul_assoc, map_smul, ← jetAverage_jet, map_mul (jet N), map_mul (jet N),
      map_pow, jetMatrix_pow, ← jetScale_trace]
    rfl
  rw [blockSum, map_one, one_mul, pow_zero, Matrix.mul_one, nilValue, trace_sum, Finset.mul_sum,
    Finset.sum_mul, map_sum, Finset.mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [h1, trace_smul, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
  ring

/-- The sum over the powers of both matrices, with the trace of another power of the first. -/
theorem sum_sum_coeff_add (N : ℕ) (s : Bool) (a : Fin m.d) (h : PowerSeries ℂ) (i : ℕ)
    (g : ℕ → ℂ) (f r : PowerSeries (MvPolynomial m.Var ℂ)) :
    ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1), PowerSeries.coeff (k + i) h *
      g l * average m N (f * (blockFactor s a k l * r)) =
        g 0 * (PowerSeries.coeff i h * average m N (f * r)) +
          ∑ l ∈ range N, g (l + 1) * blockSum N s a (shiftSeries i h) l f r := by
  have h1 : ∑ l ∈ range (N + 1), PowerSeries.coeff (0 + i) h * g l *
      average m N (f * (blockFactor s a 0 l * r)) =
        g 0 * (PowerSeries.coeff i h * average m N (f * r)) := by
    rw [Finset.sum_range_succ', Finset.sum_eq_zero, zero_add, zero_add]
    · rw [show blockFactor s a 0 0 = 1 from rfl, one_mul]
      ring
    · intro l _
      rw [show blockFactor s a 0 (l + 1) = 0 from rfl, zero_mul, mul_zero, map_zero, mul_zero]
  rw [← sum_sum_average_blockFactor, Finset.sum_range_succ', h1, add_comm]
  refine congrArg _ ?_
  rw [Finset.sum_range_succ' (n := N)]
  simp only [if_pos, zero_mul, sum_const_zero, add_zero, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, if_false, Nat.add_sub_cancel, shiftSeries, PowerSeries.coeff_mk]
  refine sum_congr rfl fun k _ => ?_
  rw [show k + 1 + i = k + (i + 1) by omega]

/-- **The equation of the block `a`.** -/
theorem block_equation (N : ℕ) (s : Bool) (a : Fin m.d) (h : PowerSeries ℂ) {g g' : ℕ → ℂ}
    (hg : ∀ l, g' (l + 1) = saddle m (!s) a * g (l + 1) + g l)
    {r : PowerSeries (MvPolynomial m.Var ℂ)}
    (hr : ∀ p q, coeffDerivation (pderiv (⟨a, s, p, q⟩ : m.Var)) r = 0) :
    ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1),
        (if k = 0 then 0 else PowerSeries.coeff (k - 1) (potential m s a * h)) * g l *
          average m N (1 * (blockFactor s a k l * r)) -
      ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1),
        (if k = 0 then 0 else PowerSeries.coeff (k - 1) h) * g' l *
          average m N (1 * (blockFactor s a k l * r)) =
      ∑ i ∈ range (N + 1), ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1),
        PowerSeries.coeff (k + i) h * g l *
          average m N (traceFactor s a i * (blockFactor s a k l * r)) +
      ∑ b ∈ univ.erase a, ∑ i ∈ range (N + 1), ∑ k ∈ range (N + 1), ∑ l ∈ range (N + 1),
        (if k = 0 then 0 else PowerSeries.coeff (k - 1)
          ((PowerSeries.C (saddle m s a - saddle m s b) + PowerSeries.X)⁻¹ ^ (i + 1) * h)) * g l *
            average m N (traceFactor s b i * (blockFactor s a k l * r)) := by
  simp only [sum_sum_average_blockFactor, sum_sum_coeff_add, sum_add_distrib, ← Finset.mul_sum,
    sum_coeff_mul_average, hg]
  have h1 (l : ℕ) := blockSum_potential_mul N s a h l hr
  have h2 : ∑ l ∈ range N, (g (l + 1) * blockSum N s a h (l + 1) 1 r -
      g l * blockSum N s a h l 1 r) = -(g 0 * blockSum N s a h 0 1 r) := by
    rw [Finset.sum_range_sub fun l => g l * blockSum N s a h l 1 r, blockSum_self, mul_zero,
      zero_sub]
  rw [add_assoc, mul_neg, ← h2, Finset.sum_comm,
    sum_congr rfl fun b _ => Finset.sum_comm (s := range (N + 1)), Finset.sum_comm (t := range N)]
  simp only [← Finset.mul_sum, ← sum_add_distrib, ← mul_add, ← h1, ← sum_sub_distrib]
  exact sum_congr rfl fun l _ => by ring

end ComplementaryLemmas.TwoMatrix
