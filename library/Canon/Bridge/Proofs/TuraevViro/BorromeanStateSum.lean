/-
The state sum of the closed braid whose closure is the Borromean rings.
-/
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.BraidCut

/-!
# The state sum of `(σ₁⁻¹ σ₂)³`

Cut at the first strand with the label `0`, the state sum of this pure braid has four free
indices and the sum over each is a q-binomial identity. What is left is Habiro's sum: with
`v = A²`, `{1}` times the state sum in the dimensions `n` is
`∑_j (-1)^j {n₀ + j}_(2j+1) s_j(n₁ - 1) s_j(n₂ - 1)`.

## Main results

* `Canon.Borromean.sum_qBinom_mul_zpow`: the q-binomial theorem.
* `Canon.Borromean.sum_qBinom_convolution`: the convolution of two rows.
* `Canon.Borromean.qBrace_one_mul_braidValue`: the value of the state sum.
-/

noncomputable section

open Finset

namespace Canon.Borromean

open BraidWord BraidGroup

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- The q-binomial theorem `∑ (-1)^i v^(i z) [n, i] = ∏ (1 - v^(z + n - 1 - 2l))`. -/
theorem sum_qBinom_mul_zpow : ∀ (n : ℕ) (z : ℤ),
    ∑ i ∈ range (n + 1), (-1 : R) ^ i * ((v ^ ((i : ℤ) * z) : Rˣ) : R) * qBinom v n i =
      ∏ l ∈ range n, (1 - ((v ^ (z + n - 1 - 2 * l) : Rˣ) : R))
  | 0, z => by simp
  | n + 1, z => by
    let g : ℕ → R := fun i => (-1 : R) ^ i * ((v ^ ((i : ℤ) * (z + 1)) : Rˣ) : R) * qBinom v n i
    have hg : ∀ i : ℕ, (-1 : R) ^ (i + 1) * ((v ^ (((i + 1 : ℕ) : ℤ) * z) : Rˣ) : R) *
        qBinom v (n + 1) (i + 1) = g (i + 1) - ((v ^ (z - n) : Rˣ) : R) * g i := by
      intro i
      have e₁ : ((v ^ (((i + 1 : ℕ) : ℤ) * z) : Rˣ) : R) * ((v ^ ((i : ℤ) + 1) : Rˣ) : R) =
          ((v ^ (((i + 1 : ℕ) : ℤ) * (z + 1)) : Rˣ) : R) := by
        rw [← Units.val_mul, ← zpow_add]; congr 2; push_cast; ring
      have e₂ : ((v ^ (((i + 1 : ℕ) : ℤ) * z) : Rˣ) : R) * ((v ^ ((i : ℤ) - n) : Rˣ) : R) =
          ((v ^ (z - n) : Rˣ) : R) * ((v ^ ((i : ℤ) * (z + 1)) : Rˣ) : R) := by
        rw [← Units.val_mul, ← zpow_add, ← Units.val_mul, ← zpow_add]; congr 2; push_cast; ring
      simp only [g, qBinom_succ_succ, pow_succ (-1 : R) i]
      linear_combination (-(-1 : R) ^ i * qBinom v n (i + 1)) * e₁ -
        ((-1 : R) ^ i * qBinom v n i) * e₂
    have ih := sum_qBinom_mul_zpow n (z + 1)
    have hlast : g (n + 1) = 0 := by simp [g, qBinom_eq_zero_of_lt v (Nat.lt_succ_self n)]
    have h0 : ∑ i ∈ range (n + 1), g (i + 1) + 1 = ∑ i ∈ range (n + 1), g i := by
      have h := sum_range_succ' g (n + 1)
      rw [sum_range_succ g (n + 1), hlast, add_zero] at h
      rw [h]
      simp [g]
    rw [sum_range_succ', sum_congr rfl fun i _ => hg i, sum_sub_distrib, ← mul_sum, ← h0,
      prod_range_succ]
    have hp : ∏ l ∈ range n, (1 - ((v ^ (z + ((n + 1 : ℕ) : ℤ) - 1 - 2 * l) : Rˣ) : R)) =
        ∑ i ∈ range (n + 1), g i := by
      rw [ih]
      exact prod_congr rfl fun l _ => by congr 3; push_cast; ring
    rw [hp, ← h0, show z + ((n + 1 : ℕ) : ℤ) - 1 - 2 * (n : ℤ) = z - n by push_cast; ring]
    simp
    ring

/-- The row sums `∑_{q + r = M} v^((b+1) q - (a+1) r) [q + a, a] [r + b, b]`. -/
def convolution (a b M : ℕ) : R :=
  ∑ q ∈ range (M + 1), ((v ^ (((b : ℤ) + 1) * q - ((a : ℤ) + 1) * ((M - q : ℕ) : ℤ)) : Rˣ) : R) *
    qBinom v (q + a) a * qBinom v (M - q + b) b

/-- The convolution of two rows of q-binomials is a q-binomial. -/
theorem sum_qBinom_convolution : ∀ b a M : ℕ,
    convolution v a b M = qBinom v (M + a + b + 1) (a + b + 1)
  | 0, a, 0 => by simp [convolution]
  | 0, a, M + 1 => by
    have ih := sum_qBinom_convolution 0 a M
    rw [convolution, sum_range_succ, show M + 1 + a + 0 + 1 = (M + a + 1) + 1 by ring,
      qBinom_succ_succ', add_zero, ← ih, convolution, mul_sum]
    refine congrArg₂ (· + ·) (sum_congr rfl fun q hq => ?_) ?_
    · have := mem_range.1 hq
      simp only [qBinom_zero_right, mul_one, ← mul_assoc, ← Units.val_mul, ← zpow_add]
      congr 3
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    · simp only [qBinom_zero_right, mul_one, Nat.sub_self, show M + 1 + a = M + a + 1 by ring]
      congr 3
      push_cast
      ring
  | b + 1, a, 0 => by simp [convolution]
  | b + 1, a, M + 1 => by
    have ih₁ := sum_qBinom_convolution (b + 1) a M
    have ih₂ := sum_qBinom_convolution b a (M + 1)
    rw [show M + 1 + a + b + 1 = M + a + b + 1 + 1 by ring] at ih₂
    rw [show M + a + (b + 1) + 1 = M + a + b + 1 + 1 by ring,
      show a + (b + 1) + 1 = a + b + 1 + 1 by ring] at ih₁
    rw [show M + 1 + a + (b + 1) + 1 = (M + a + b + 1 + 1) + 1 by ring,
      show a + (b + 1) + 1 = (a + b + 1) + 1 by ring, qBinom_succ_succ', ← ih₁, ← ih₂]
    simp only [convolution]
    rw [sum_range_succ (n := M + 1), sum_range_succ (n := M + 1), mul_add, mul_sum, mul_sum,
      ← add_assoc (Finset.sum _ _) (Finset.sum _ _) _, ← sum_add_distrib]
    refine congrArg₂ (· + ·) (sum_congr rfl fun q hq => ?_) ?_
    · have := mem_range.1 hq
      obtain ⟨r, rfl⟩ : ∃ r, M = q + r := ⟨M - q, by omega⟩
      rw [show q + r + 1 - q = r + 1 by omega, show q + r - q = r by omega,
        show r + 1 + (b + 1) = (r + b + 1) + 1 by ring, qBinom_succ_succ' v (r + b + 1) b,
        show r + 1 + b = r + b + 1 by ring]
      have e₁ : ((v ^ ((((b + 1 : ℕ) : ℤ) + 1) * q - ((a : ℤ) + 1) * ((r + 1 : ℕ) : ℤ)) : Rˣ) : R) *
          ((v ^ (-((b : ℤ) + 1)) : Rˣ) : R) = ((v ^ (-(((a + b + 1 : ℕ) : ℤ) + 1)) : Rˣ) : R) *
            ((v ^ ((((b + 1 : ℕ) : ℤ) + 1) * q - ((a : ℤ) + 1) * (r : ℤ)) : Rˣ) : R) := by
        rw [← Units.val_mul, ← zpow_add, ← Units.val_mul, ← zpow_add]; congr 2; push_cast; ring
      have e₂ : ((v ^ ((((b + 1 : ℕ) : ℤ) + 1) * q - ((a : ℤ) + 1) * ((r + 1 : ℕ) : ℤ)) : Rˣ) : R) *
          ((v ^ (((r + b + 1 : ℕ) : ℤ) - b) : Rˣ) : R) =
          ((v ^ (((q + r + a + b + 1 + 1 : ℕ) : ℤ) - ((a + b + 1 : ℕ) : ℤ)) : Rˣ) : R) *
            ((v ^ (((b : ℤ) + 1) * q - ((a : ℤ) + 1) * ((r + 1 : ℕ) : ℤ)) : Rˣ) : R) := by
        rw [← Units.val_mul, ← zpow_add, ← Units.val_mul, ← zpow_add]; congr 2; push_cast; ring
      linear_combination (qBinom v (q + a) a * qBinom v (r + b + 1) (b + 1)) * e₁ +
        (qBinom v (q + a) a * qBinom v (r + b + 1) b) * e₂
    · simp only [Nat.sub_self, zero_add, qBinom_self, mul_one, ← mul_assoc, ← Units.val_mul,
        ← zpow_add]
      congr 3
      push_cast
      ring

/-- The sum over the label of one of the other two strands. -/
def strandSum (j N : ℕ) : R :=
  ∑ q ∈ range (N + 1 - j), ((v ^ (-(((j : ℤ) + 1) * ((N : ℤ) - 2 * q))) : Rˣ) : R) *
    qBinom v (q + j) j * qBraceProd v ((N : ℤ) - q) j

/-- The sum over the label of a strand is Habiro's basis element. -/
theorem strandSum_eq (j N : ℕ) :
    strandSum v j N = ((v ^ (-((j : ℤ) * (j + 1))) : Rˣ) : R) * cyclotomicBasis v j N := by
  rcases lt_or_ge N j with h | h
  · rw [strandSum, show N + 1 - j = 0 by omega, cyclotomicBasis_eq_zero_of_lt v h]
    simp
  obtain ⟨M, rfl⟩ : ∃ M, N = M + j := ⟨N - j, by omega⟩
  rw [cyclotomicBasis, show M + j + j + 1 = M + j + j + 1 from rfl,
    show 2 * j + 1 = j + j + 1 by ring, ← sum_qBinom_convolution v j j M, strandSum, convolution,
    show M + j + 1 - j = M + 1 by omega, sum_mul, mul_sum]
  refine sum_congr rfl fun q hq => ?_
  have := mem_range.1 hq
  obtain ⟨r, rfl⟩ : ∃ r, M = q + r := ⟨M - q, by omega⟩
  rw [show ((q + r + j : ℕ) : ℤ) - q = ((r + j : ℕ) : ℤ) by push_cast; ring,
    qBraceProd_eq_qBinom_mul, Nat.add_sub_cancel_left]
  have e : ((v ^ (-(((j : ℤ) + 1) * (((q + r + j : ℕ) : ℤ) - 2 * q))) : Rˣ) : R) =
      ((v ^ (-((j : ℤ) * (j + 1))) : Rˣ) : R) *
        ((v ^ (((j : ℤ) + 1) * q - ((j : ℤ) + 1) * (r : ℤ)) : Rˣ) : R) := by
    rw [← Units.val_mul, ← zpow_add]; congr 2; push_cast; ring
  rw [e]
  ring

/-- The braid word `(σ₁⁻¹ σ₂)³`. -/
abbrev word : BraidWord 3 :=
  [(0, false), (1, true), (0, false), (1, true), (0, false), (1, true)]

theorem toPerm_word (p : Fin 3) : toPerm (ofWord word) p = p := by
  simp only [toPerm_ofWord_cons_apply]
  fin_cases p <;> decide

/-- The labels at the bottom of the word. -/
theorem afterLabels_word (k : Fin word.length → ℕ) (x : Fin 3 → ℤ) :
    afterLabels word k x = ![x 0 - k 0 + k 1 - k 3 + k 4, x 1 + k 0 - k 2 + k 3 - k 5,
      x 2 - k 1 + k 2 - k 4 + k 5] := by
  funext p
  fin_cases p <;>
    simp [afterLabels, stepLabels, letterSwap, upperPos, lowerPos, left, right,
      Equiv.swap_apply_def] <;> ring

variable {K : Type*} [Field K] [CharZero K] (A : Kˣ)

omit [CharZero K] in
/-- The term of a state of the word. -/
theorem stateTerm_word (k : Fin word.length → ℕ) (N x : Fin 3 → ℤ) :
    stateTerm A word k N x =
      crossingEntry A false (N 0) (N 1) (x 0) (x 1) (k 0) *
      crossingEntry A true (N 2) (N 0) (x 2) (x 0 - k 0) (k 1) *
      crossingEntry A false (N 1) (N 2) (x 1 + k 0) (x 2 - k 1) (k 2) *
      crossingEntry A true (N 0) (N 1) (x 0 - k 0 + k 1) (x 1 + k 0 - k 2) (k 3) *
      crossingEntry A false (N 2) (N 0) (x 2 - k 1 + k 2) (x 0 - k 0 + k 1 - k 3) (k 4) *
      crossingEntry A true (N 1) (N 2) (x 1 + k 0 - k 2 + k 3) (x 2 - k 1 + k 2 - k 4) (k 5) := by
  simp [stateTerm, stepLabels, letterSwap, upperPos, lowerPos, left, right,
    Equiv.swap_apply_def, sub_eq_add_neg, mul_assoc]

/-- The summand of the indices `(j, i, q, s)`. -/
theorem stateTerm_word_eq (N : Fin 3 → ℕ) (hN : ∀ p, 0 < N p) {j i : ℕ} (hi : i ≤ j) (q s : ℕ) :
    ((A ^ (-(2 * ((((N 1 : ℤ) - 1) - 2 * ((q + i : ℕ) : ℤ))) +
        2 * (((N 2 : ℤ) - 1) - 2 * ((s + j : ℕ) : ℤ)))) : Kˣ) : K) *
      stateTerm A word ![0, j, i, j, 0, j - i] (fun p => (N p : ℤ))
        ![0, ((q + i : ℕ) : ℤ), ((s + j : ℕ) : ℤ)] =
      ((A ^ (-(2 * j * ((N 0 : ℤ) - 1)) + 3 * (j : ℤ) ^ 2 + j) : Kˣ) : K) *
        qBraceProd (A ^ 2) ((N 0 : ℤ) - 1) j *
        ((-1) ^ i * (((A ^ 2) ^ ((i : ℤ) * (2 * ((N 0 : ℤ) - 1) + j + 3)) : Kˣ) : K) *
          qBinom (A ^ 2) j i) *
        ((((A ^ 2) ^ (-(((j : ℤ) + 1) * (((N 1 - 1 : ℕ) : ℤ) - 2 * q))) : Kˣ) : K) *
          qBinom (A ^ 2) (q + j) j * qBraceProd (A ^ 2) (((N 1 - 1 : ℕ) : ℤ) - q) j) *
        ((((A ^ 2) ^ (-(((j : ℤ) + 1) * (((N 2 - 1 : ℕ) : ℤ) - 2 * s))) : Kˣ) : K) *
          qBinom (A ^ 2) (s + j) j * qBraceProd (A ^ 2) (((N 2 - 1 : ℕ) : ℤ) - s) j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [stateTerm_word, Nat.add_sub_cancel_left]
  simp only [crossingEntry, fallFactor, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.cast_zero, sub_zero, zero_add, add_zero, pow_zero, qBraceProd_zero, qChoose_zero_right,
    mul_one, one_mul, Bool.false_eq_true, if_false, if_true, one_pow]
  rw [show ((q + i : ℕ) : ℤ) - i + ((i + d : ℕ) : ℤ) = ((q + (i + d) : ℕ) : ℤ) by push_cast; ring,
    qChoose_natCast, qChoose_natCast, qChoose_natCast, qChoose_natCast, qBinom_self]
  have hb : qBinom (A ^ 2) (q + i) i * qBinom (A ^ 2) (q + (i + d)) d =
      qBinom (A ^ 2) (q + (i + d)) (i + d) * qBinom (A ^ 2) (i + d) i := by
    have h := qBinom_mul_qBinom_add (A ^ 2) (M := q + i) (t := i) d (by omega)
    rw [show q + i + d = q + (i + d) by ring, show d + i = i + d by ring] at h
    linear_combination -h
  have hQ : qBraceProd (A ^ 2) ((N 1 : ℤ) - 1 - ((q + i : ℕ) : ℤ) + i) i *
      qBraceProd (A ^ 2) ((N 1 : ℤ) - 1 - ((q + (i + d) : ℕ) : ℤ) + d) d =
      qBraceProd (A ^ 2) (((N 1 - 1 : ℕ) : ℤ) - q) (i + d) := by
    rw [qBraceProd_add, Nat.cast_sub (hN 1)]
    congr 2 <;> push_cast <;> ring
  have hP : qBraceProd (A ^ 2) ((N 0 : ℤ) - 1 - ((i + d : ℕ) : ℤ) + ((i + d : ℕ) : ℤ)) (i + d) =
      qBraceProd (A ^ 2) ((N 0 : ℤ) - 1) (i + d) := by ring_nf
  have hS : qBraceProd (A ^ 2) ((N 2 : ℤ) - 1 - ((s + (i + d) : ℕ) : ℤ) + ((i + d : ℕ) : ℤ))
      (i + d) = qBraceProd (A ^ 2) (((N 2 - 1 : ℕ) : ℤ) - s) (i + d) := by
    rw [Nat.cast_sub (hN 2)]
    push_cast
    ring_nf
  rw [hP, hS, ← hQ]
  have key : ∀ {e₁ e₂ e₃ e₄ e₅ e₆ e₇ f₁ f₂ f₃ f₄ : ℤ},
      e₁ + e₂ + e₃ + e₄ + e₅ + e₆ + e₇ = f₁ + 2 * f₂ + 2 * f₃ + 2 * f₄ →
      ∀ {g S T Q₀ Q₁ Q₂ c₁ c₂ d₁ d₂ : K}, c₁ * c₂ = d₁ * d₂ →
      ((A ^ e₁ : Kˣ) : K) * (((A ^ e₂ : Kˣ) : K) * (((A ^ e₃ : Kˣ) : K) * (S * T)) *
        (g * ((A ^ e₄ : Kˣ) : K) * (c₁ * Q₁)) * (((A ^ e₅ : Kˣ) : K) * (1 * Q₀)) *
          ((A ^ e₆ : Kˣ) : K) * (((A ^ e₇ : Kˣ) : K) * (c₂ * Q₂))) =
        ((A ^ f₁ : Kˣ) : K) * Q₀ * (g * (((A ^ 2) ^ f₂ : Kˣ) : K) * d₂) *
          ((((A ^ 2) ^ f₃ : Kˣ) : K) * d₁ * (Q₁ * Q₂)) *
          ((((A ^ 2) ^ f₄ : Kˣ) : K) * S * T) := by
    intro e₁ e₂ e₃ e₄ e₅ e₆ e₇ f₁ f₂ f₃ f₄ he g S T Q₀ Q₁ Q₂ c₁ c₂ d₁ d₂ hc
    have h2 : ∀ f : ℤ, ((A ^ 2) ^ f : Kˣ) = A ^ (2 * f) := fun f => by
      rw [zpow_mul]
      rfl
    have hu : ((A ^ e₁ : Kˣ) : K) * ((A ^ e₂ : Kˣ) : K) * ((A ^ e₃ : Kˣ) : K) *
        ((A ^ e₄ : Kˣ) : K) * ((A ^ e₅ : Kˣ) : K) * ((A ^ e₆ : Kˣ) : K) * ((A ^ e₇ : Kˣ) : K) =
        ((A ^ f₁ : Kˣ) : K) * ((A ^ (2 * f₂) : Kˣ) : K) * ((A ^ (2 * f₃) : Kˣ) : K) *
          ((A ^ (2 * f₄) : Kˣ) : K) := by
      simp only [← Units.val_mul, ← zpow_add, he]
    rw [h2, h2, h2]
    linear_combination (g * S * T * Q₀ * Q₁ * Q₂ * (d₁ * d₂)) * hu +
      (((A ^ e₁ : Kˣ) : K) * ((A ^ e₂ : Kˣ) : K) * ((A ^ e₃ : Kˣ) : K) * ((A ^ e₄ : Kˣ) : K) *
        ((A ^ e₅ : Kˣ) : K) * ((A ^ e₆ : Kˣ) : K) * ((A ^ e₇ : Kˣ) : K) *
          g * S * T * Q₀ * Q₁ * Q₂) * hc
  refine key ?_ hb
  simp only [QHolonomicity.entryExponent, Bool.false_eq_true, if_false, if_true,
    Nat.cast_sub (hN 1), Nat.cast_sub (hN 2)]
  push_cast
  ring

omit [CharZero K] in
/-- A product of factors `1 - v ^ (2 (m - l))` is a falling product of braces. -/
theorem prod_one_sub_zpow (m : ℤ) : ∀ j : ℕ,
    ∏ l ∈ range j, (1 - (((A ^ 2) ^ (2 * (m - l)) : Kˣ) : K)) =
      (-1) ^ j * ((A ^ ((j : ℤ) * (2 * m - j + 1)) : Kˣ) : K) * qBraceProd (A ^ 2) m j
  | 0 => by simp
  | j + 1 => by
    have e₁ : ((A ^ ((j : ℤ) * (2 * m - j + 1)) : Kˣ) : K) *
        (((A ^ 2) ^ (m - j) : Kˣ) : K) =
        ((A ^ (((j + 1 : ℕ) : ℤ) * (2 * m - ((j + 1 : ℕ) : ℤ) + 1)) : Kˣ) : K) := by
      rw [← zpow_natCast A 2, ← zpow_mul, ← Units.val_mul, ← zpow_add]
      congr 2
      push_cast
      ring
    have e₂ : (((A ^ 2) ^ (m - j) : Kˣ) : K) * qBrace (A ^ 2) (m - j) =
        (((A ^ 2) ^ (2 * (m - j)) : Kˣ) : K) - 1 := by
      rw [qBrace, mul_sub, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, add_neg_cancel,
        zpow_zero, Units.val_one, two_mul]
    rw [prod_range_succ, prod_one_sub_zpow m j, qBraceProd_succ, pow_succ (-1 : K) j, ← e₁]
    linear_combination ((-1) ^ j * ((A ^ ((j : ℤ) * (2 * m - j + 1)) : Kˣ) : K) *
      qBraceProd (A ^ 2) m j) * e₂

variable {C : Type*} [Fintype C] [DecidableEq C] (c : Fin 3 → C) (n : C → ℕ)

omit [DecidableEq C] in
/-- The state sum cut at the first position in the label `0`. -/
theorem cutValue_word (hn : ∀ p, 0 < n (c p)) :
    cutValue A word c n 0 0 = ∑ j ∈ range (n (c 0)),
      (-1) ^ j * (qBraceProd (A ^ 2) (((n (c 0) - 1 : ℕ) : ℤ)) j *
        qBraceProd (A ^ 2) ((n (c 0) : ℤ) + j) j) *
          cyclotomicBasis (A ^ 2) j (n (c 1) - 1) * cyclotomicBasis (A ^ 2) j (n (c 2) - 1) := by
  classical
  set N : Fin 3 → ℕ := fun p => n (c p)
  let T : Finset (Σ _ : ℕ, ℕ × ℕ × ℕ) := (range (N 0)).sigma fun j =>
    range (j + 1) ×ˢ (range (N 1 - j) ×ˢ range (N 2 - j))
  let e : (Σ _ : ℕ, ℕ × ℕ × ℕ) → (Fin 3 → ℤ) × (Fin word.length → ℕ) := fun t =>
    (![0, ((t.2.2.1 + t.2.1 : ℕ) : ℤ), ((t.2.2.2 + t.1 : ℕ) : ℤ)],
      ![0, t.1, t.2.1, t.1, 0, t.1 - t.2.1])
  let F : (Fin 3 → ℤ) × (Fin word.length → ℕ) → K := fun u =>
    if afterLabels word u.2 u.1 = u.1 then
      (∏ p ∈ univ.erase 0, pivot A (N p) (u.1 p)) *
        stateTerm A word u.2 (fun p => (N p : ℤ)) u.1 else 0
  let f : (Σ _ : ℕ, ℕ × ℕ × ℕ) → K := fun t =>
    ((A ^ (-(2 * ((((N 1 : ℤ) - 1) - 2 * ((t.2.2.1 + t.2.1 : ℕ) : ℤ))) +
        2 * (((N 2 : ℤ) - 1) - 2 * ((t.2.2.2 + t.1 : ℕ) : ℤ)))) : Kˣ) : K) *
      stateTerm A word (e t).2 (fun p => (N p : ℤ)) (e t).1
  have hcut : cutValue A word c n 0 0 = ∑ t ∈ T, f t := by
    rw [cutValue]
    simp only [closedSum, mul_sum, mul_ite, mul_zero]
    rw [← sum_product']
    refine (sum_of_injOn e ?_ ?_ ?_ ?_).symm
    · rintro ⟨j, i, q, s⟩ h ⟨j', i', q', s'⟩ - he
      simp only [e, Prod.mk.injEq] at he
      have h₁ := congrFun he.2 1
      have h₂ := congrFun he.2 2
      have h₃ := congrFun he.1 1
      have h₄ := congrFun he.1 2
      simp at h₁ h₂ h₃ h₄
      obtain rfl : j = j' := h₁
      obtain rfl : i = i' := h₂
      obtain rfl : q = q' := by omega
      obtain rfl : s = s' := by omega
      rfl
    · rintro ⟨j, i, q, s⟩ h
      simp only [T, coe_sigma, coe_product, Set.mem_sigma_iff, Set.mem_prod, coe_range,
        Set.mem_Iio] at h
      obtain ⟨hj, hi, hq, hs⟩ := h
      simp only [coe_product, coe_filter, Set.mem_prod, Set.mem_ofPred_eq, colourBox,
        Fintype.mem_piFinset, mem_coe, mem_range, mem_Ico, e]
      have hsup := le_sup (f := n) (mem_univ (c 0))
      generalize univ.sup n = S at hsup ⊢
      refine ⟨⟨fun p => ?_, rfl⟩, fun p => ?_⟩
      · fin_cases p <;> simp <;> have := hn 0 <;> simp only [N] at * <;> omega
      · fin_cases p <;> simp <;> have := hn 0 <;> simp only [N] at * <;> omega
    · rintro ⟨x, k⟩ hmem hT
      show F (x, k) = 0
      simp only [F]
      split_ifs with hafter
      swap
      · rfl
      simp only [mem_product, mem_filter, colourBox, Fintype.mem_piFinset, mem_Ico] at hmem
      obtain ⟨⟨hx, hx0⟩, -⟩ := hmem
      by_contra hne
      have hterm := right_ne_zero_of_mul hne
      rw [stateTerm_word] at hterm
      simp only [mul_ne_zero_iff] at hterm
      obtain ⟨⟨⟨⟨⟨t0, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩ := hterm
      have hfall : ∀ {pos M a b kk} {Q : ℕ}, crossingEntry A pos (Q : ℤ) M a b kk ≠ 0 → 0 ≤ a →
          (kk : ℤ) ≤ a ∧ (0 < Q → a < Q ∨ (Q : ℤ) + kk ≤ a) := by
        intro pos M a b kk Q h ha
        have h' := right_ne_zero_of_mul h
        refine ⟨not_lt.1 fun hlt => h' (fallFactor_eq_zero_of_lt _ ha hlt), fun _ => ?_⟩
        by_contra hor
        push Not at hor
        exact h' (fallFactor_eq_zero_of_cross _ hor.1 hor.2)
      rw [afterLabels_word] at hafter
      have a0 := congrFun hafter 0
      have a1 := congrFun hafter 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hx0, zero_sub] at a0 a1
      rw [hx0] at t0 t1 t3 t4
      have k0 : k 0 = 0 := by
        have := (hfall t0 le_rfl).1
        omega
      have x1 := (hx 1).1
      have x2 := (hx 2).1
      have k1 := (hfall t1 x2).1
      have k2 := (hfall t2 (by omega)).1
      obtain ⟨k3, j_lt⟩ := hfall t3 (by omega)
      have j_lt' := j_lt (hn 0)
      have n0 := hn 0
      have k4 := (hfall t4 (by omega)).1
      obtain ⟨k5, q_lt⟩ := hfall t5 (by omega)
      have q_lt' := q_lt (hn 1)
      have x1' := (hx 1).2
      have x2' := (hx 2).2
      refine hT ⟨⟨k 1, k 2, ((x 1) - k 2).toNat, ((x 2) - k 1).toNat⟩, ?_, ?_⟩
      · simp only [T, coe_sigma, coe_product, Set.mem_sigma_iff, Set.mem_prod, coe_range,
          Set.mem_Iio]
        simp only [N] at *
        omega
      · simp only [e, Prod.mk.injEq]
        constructor <;> funext p <;> fin_cases p <;> simp <;> omega
    · rintro ⟨j, i, q, s⟩ h
      simp only [T, mem_sigma, mem_product, mem_range] at h
      show f ⟨j, i, q, s⟩ = F (e ⟨j, i, q, s⟩)
      simp only [F, f]
      rw [if_pos]
      · rw [show univ.erase (0 : Fin 3) = {1, 2} by decide, prod_pair (by decide)]
        simp only [pivot, e, ← zpow_natCast A 2, ← zpow_mul, ← Units.val_mul, ← zpow_add,
          Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_zero]
        congr 3
        push_cast
        ring
      · rw [afterLabels_word]
        funext p
        fin_cases p <;> simp [e] <;> omega
  rw [hcut, sum_sigma]
  refine sum_congr rfl fun j hj => ?_
  have hsum : ∀ t ∈ range (j + 1) ×ˢ (range (N 1 - j) ×ˢ range (N 2 - j)), f ⟨j, t⟩ = _ :=
    fun t ht => stateTerm_word_eq A N hn
      (Nat.le_of_lt_succ (mem_range.1 (mem_product.1 ht).1)) t.2.1 t.2.2
  rw [sum_congr rfl hsum, sum_product]
  simp only [sum_product, ← mul_sum, ← sum_mul]
  have hb := sum_qBinom_mul_zpow (A ^ 2) j (2 * ((N 0 : ℤ) - 1) + j + 3)
  rw [prod_congr rfl (g := fun l : ℕ => 1 - (((A ^ 2) ^ (2 * ((N 0 : ℤ) + j - l)) : Kˣ) : K))
    (fun l _ => by congr 3; ring), prod_one_sub_zpow] at hb
  rw [hb, show N 1 - j = N 1 - 1 + 1 - j by have := hn 1; simp only [N] at *; omega,
    show N 2 - j = N 2 - 1 + 1 - j by have := hn 2; simp only [N] at *; omega]
  rw [← strandSum, ← strandSum, strandSum_eq, strandSum_eq]
  have hA : ((A ^ (-(2 * (j : ℤ) * ((N 0 : ℤ) - 1)) + 3 * (j : ℤ) ^ 2 + j) : Kˣ) : K) *
      ((A ^ ((j : ℤ) * (2 * ((N 0 : ℤ) + j) - j + 1)) : Kˣ) : K) *
      (((A ^ 2) ^ (-((j : ℤ) * (j + 1))) : Kˣ) : K) *
      (((A ^ 2) ^ (-((j : ℤ) * (j + 1))) : Kˣ) : K) = 1 := by
    simp only [← zpow_natCast A 2, ← zpow_mul, ← Units.val_mul, ← zpow_add]
    convert Units.val_one
    rw [← zpow_zero A]
    congr 1
    push_cast
    ring
  have hN : ((N 0 - 1 : ℕ) : ℤ) = (N 0 : ℤ) - 1 := by
    have := hn 0
    simp only [N] at *
    omega
  rw [hN]
  linear_combination ((-1) ^ j * (qBraceProd (A ^ 2) ((N 0 : ℤ) - 1) j *
    qBraceProd (A ^ 2) ((N 0 : ℤ) + j) j) * cyclotomicBasis (A ^ 2) j (N 1 - 1) *
      cyclotomicBasis (A ^ 2) j (N 2 - 1)) * hA

omit [CharZero K] [Fintype C] [DecidableEq C] in
/-- `{1}` times the weighted count of the labels of a strand is `{N}`. -/
theorem qBrace_one_mul_sum_pivot : ∀ N : ℕ,
    qBrace (A ^ 2) 1 * ∑ a ∈ range N, pivot A N a = qBrace (A ^ 2) N
  | 0 => by simp
  | N + 1 => by
    have hstep : ∀ a : ℕ, pivot A (N + 1) a = (((A ^ 2) ^ (-1 : ℤ) : Kˣ) : K) * pivot A N a := by
      intro a
      rw [pivot, pivot, ← Units.val_mul, ← zpow_add]
      congr 2
      push_cast
      ring
    rw [sum_range_succ, sum_congr rfl fun a _ => hstep a, ← mul_sum, mul_add, mul_left_comm,
      qBrace_one_mul_sum_pivot N, pivot]
    simp only [qBrace, mul_sub, sub_mul, ← Units.val_mul, ← zpow_add]
    push_cast
    ring_nf

/-- **The value of the state sum**: `{1}` times it is Habiro's sum for the Borromean rings. -/
theorem qBrace_one_mul_braidValue (hn : ∀ p, 0 < n (c p)) :
    qBrace (A ^ 2) 1 * braidValue A word c n = ∑ j ∈ range (n (c 0)),
      (-1) ^ j * qBraceProd (A ^ 2) ((n (c 0) : ℤ) + j) (2 * j + 1) *
        cyclotomicBasis (A ^ 2) j (n (c 1) - 1) * cyclotomicBasis (A ^ 2) j (n (c 2) - 1) := by
  classical
  have hc : c ∘ toPerm (ofWord word) = c := funext fun p => congrArg c (toPerm_word p)
  have hsplit : braidValue A word c n =
      ∑ a ∈ range (n (c 0)), pivot A (n (c 0)) a * cutValue A word c n 0 a := by
    rw [braidValue, ← sum_fiberwise_of_maps_to (g := fun x : Fin 3 → ℤ => (x 0).toNat)
      (t := range (n (c 0))) fun x hx => ?_]
    · refine sum_congr rfl fun a ha => ?_
      rw [cutValue, mul_sum]
      refine sum_congr (filter_congr fun x hx => ?_) fun x hx => ?_
      · have := (mem_Ico.1 (Fintype.mem_piFinset.1 hx 0)).1
        omega
      · rw [← mul_prod_erase univ _ (mem_univ (0 : Fin 3)), (mem_filter.1 hx).2, mul_assoc]
    · have := mem_Ico.1 (Fintype.mem_piFinset.1 hx 0)
      rw [mem_range]
      omega
  rw [hsplit, sum_congr rfl fun a ha => by
      rw [cutValue_eq_cutValue A n hc rfl (a' := 0) (by simpa using ha) (by simpa using hn 0)],
    ← sum_mul, ← mul_assoc, qBrace_one_mul_sum_pivot, cutValue_word A c n hn, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [show 2 * j + 1 = j + (1 + j) by ring, qBraceProd_add, add_sub_cancel_right, qBraceProd_add,
    show qBraceProd (A ^ 2) (n (c 0) : ℤ) 1 = qBrace (A ^ 2) (n (c 0)) by simp [qBraceProd],
    show (n (c 0) : ℤ) - ((1 : ℕ) : ℤ) = ((n (c 0) - 1 : ℕ) : ℤ) by
      have := hn 0; omega]
  ring

end Canon.Borromean

end
