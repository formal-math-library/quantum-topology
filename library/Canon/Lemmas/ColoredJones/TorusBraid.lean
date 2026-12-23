/-
The coloured Jones polynomial of a torus braid.
-/
import Canon.Lemmas.ColoredJones.ClassicalLimit
import Canon.Lemmas.ColoredJones.TorusBraidSpectral
import Canon.Lemmas.ColoredJones.WeightTraceCharacter
import Canon.Lemmas.LaurentPolynomial.FiniteRange

/-!
# The coloured Jones polynomial of a torus braid

For a word `w` of the torus braid on `p` strands with `q` twists, `q` coprime to `p`, the matrix
of `w` on the `p`-th tensor power of the Weyl module of highest weight `n` has `p`-th power a
scalar on the highest weight vectors of each weight.  Its trace there is therefore, at every real
point `u > 1`, a power of `u` times a sum of roots of unity
(`ColoredJones.exists_eval₂_weightTrace_sub_eq`); a Laurent polynomial with this property is a
monomial (`LaurentPolynomial.eq_zero_or_eq_C_mul_T_of_finite`), and its coefficient is read off
at `T = 1` (`ColoredJones.eval₂_one_weightTrace_torusBraid`).

The character formula `ColoredJones.sum_braidMatrix_diag_mul_T` writes the quantum trace of the
matrix of `w` as the sum of these traces times the characters of the irreducible
representations, which gives the formula of Rosso–Jones and Morton for the coloured Jones
polynomial of the closure of `w`, a torus knot.

## Main results

* `ColoredJones.weightTrace_sub_weightTrace_torusBraid`: the trace of a torus braid on the
  highest weight vectors of weight `l`.
* `ColoredJones.unnormalized_torusBraid`: the unnormalised coloured Jones polynomial of a word
  of the torus braid on `p ≥ 2` strands with `q` twists.
-/

open LaurentPolynomial

namespace ColoredJones

/-- **The trace of a torus braid on highest weight vectors.**  Let `w` be a word of the torus
braid on `p ≥ 2` strands with `q` twists, `q` coprime to `p`.  The difference of the traces of
its matrix over the labellings of weight `l` and of weight `l + 2`, which is its trace on the
highest weight vectors of weight `l`, is the monomial `ε T ^ (q a / p)`, where
`a = p (n² + 2 n) - (l² + 2 l)` and `ε` is the number of `j ≤ n` with `p (n - 2 j) = l` minus the
number of those with `p (n - 2 j) = l + 2`.  (The quotient `q a / p` is the integer division; it
is exact whenever `ε ≠ 0`.) -/
theorem weightTrace_sub_weightTrace_torusBraid (n p : ℕ) (hp : 2 ≤ p) (q : ℤ)
    (hpq : IsCoprime (p : ℤ) q) (w : List (Fin (p - 1) × Bool))
    (hw : Braid.BraidGroup.mk p (FreeGroup.mk w) = Braid.torusBraid p q) (l : ℕ) :
    weightTrace n p w l - weightTrace n p w ((l : ℤ) + 2) =
      (((Finset.univ.filter fun j : Fin (n + 1) =>
            (p : ℤ) * ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) = l).card : ℤ) -
          ((Finset.univ.filter fun j : Fin (n + 1) =>
            (p : ℤ) * ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) = (l : ℤ) + 2).card : ℤ) : ℤ) •
        T (q * ((p : ℤ) * ((n : ℤ) ^ 2 + 2 * n) - ((l : ℤ) ^ 2 + 2 * l)) / p) := by
  have hp1 : 1 ≤ p := by omega
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  obtain ⟨α, hα⟩ : ∃ α : ℝ,
      α = (q : ℝ) * ((p : ℝ) * ((n : ℝ) ^ 2 + 2 * n) - ((l : ℝ) ^ 2 + 2 * l)) / p := ⟨_, rfl⟩
  -- the finite set of the possible values of `f(u) u ^ (-α)`
  have hval : ∀ u : ℝˣ, 1 < (u : ℝ) →
      LaurentPolynomial.eval₂ (Int.castRingHom ℝ) u
          (weightTrace n p w l - weightTrace n p w ((l : ℤ) + 2)) * (u : ℝ) ^ (-α) ∈
        Set.range fun m : Fin p → Fin ((n + 1) ^ p + 1) =>
          (∑ j : Fin p, ((m j : ℕ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (q.natAbs : ℕ) / p)).re := by
    intro u hu
    obtain ⟨m, hm, hEq⟩ := exists_eval₂_weightTrace_sub_eq n p hp1 q w hw l u hu
    rw [← hα] at hEq
    have hu0 : 0 < (u : ℝ) := zero_lt_one.trans hu
    have hmj : ∀ j, m j < (n + 1) ^ p + 1 := fun j =>
      Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun i _ => Nat.zero_le (m i)) (Finset.mem_univ j)).trans hm)
    have hpow : (u : ℝ) ^ α * (u : ℝ) ^ (-α) = 1 := by
      rw [← Real.rpow_add hu0, add_neg_cancel, Real.rpow_zero]
    have hre := congrArg Complex.re hEq
    rw [Complex.ofReal_re, Complex.re_ofReal_mul] at hre
    refine ⟨fun j => ⟨m j, hmj j⟩, ?_⟩
    rw [hre, mul_right_comm ((u : ℝ) ^ α), hpow, one_mul]
  -- the two traces at `T = 1`
  have h1 := eval₂_one_weightTrace_torusBraid n p hp1 q hpq w hw (l : ℤ)
  have h2 := eval₂_one_weightTrace_torusBraid n p hp1 q hpq w hw ((l : ℤ) + 2)
  have hev := congrArg₂ (· - ·) h1 h2
  simp only [← map_sub] at hev
  rcases LaurentPolynomial.eq_zero_or_eq_C_mul_T_of_finite _ α (Set.finite_range _) hval with
    h0 | ⟨k, hk, r, hr⟩
  · rw [h0, map_zero] at hev
    rw [h0, ← hev, zero_smul]
  · have hr1 : LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) (C r * T k) = r := by
      rw [LaurentPolynomial.eval₂_C_mul_T]
      simp
    rw [hr, hr1] at hev
    have hkp : k * p = q * ((p : ℤ) * ((n : ℤ) ^ 2 + 2 * n) - ((l : ℤ) ^ 2 + 2 * l)) := by
      have : (k : ℝ) * p =
          q * ((p : ℝ) * ((n : ℝ) ^ 2 + 2 * n) - ((l : ℝ) ^ 2 + 2 * l)) := by
        rw [hk, hα]
        field_simp
      exact_mod_cast this
    rw [hr, hev, ← hkp, Int.mul_ediv_cancel _ hp0, zsmul_eq_mul,
      ← map_intCast (C : ℤ →+* LaurentPolynomial ℤ), Int.cast_id]

/-! ### The coloured Jones polynomial of a torus braid -/

/-- The number of the labels `j ≤ n` with `p (n - 2 j) = μ`, as a sum of indicators over a
range. -/
theorem card_filter_mul_sub_eq_sum (n p : ℕ) (μ : ℤ) :
    ((Finset.univ.filter fun j : Fin (n + 1) =>
        (p : ℤ) * ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) = μ).card : ℤ) =
      ∑ j ∈ Finset.range (n + 1), if (p : ℤ) * ((n : ℤ) - 2 * (j : ℤ)) = μ then 1 else 0 := by
  rw [Finset.card_filter]
  push_cast
  exact Fin.sum_univ_eq_sum_range
    (fun j : ℕ => if (p : ℤ) * ((n : ℤ) - 2 * (j : ℤ)) = μ then (1 : ℤ) else 0) (n + 1)

/-- A sum over the weights `l ≤ p n`, each term taken as many times as there are constant
labellings of weight `l` minus those of weight `l + 2`, is a sum over the labels `j ≤ n`: a
label with `2 j ≤ n` gives the term of `l = p (n - 2 j)`, and a label with `2 j < n` gives also
the opposite of the term of `l = p (n - 2 j) - 2`. -/
theorem sum_card_sub_card_smul {M : Type*} [AddCommGroup M] (n p : ℕ) (hp : 2 ≤ p)
    (G : ℤ → M) :
    ∑ l ∈ Finset.range (p * n + 1),
        (((Finset.univ.filter fun j : Fin (n + 1) =>
            (p : ℤ) * ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) = l).card : ℤ) -
          ((Finset.univ.filter fun j : Fin (n + 1) =>
            (p : ℤ) * ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) = (l : ℤ) + 2).card : ℤ)) • G l =
      ∑ j ∈ Finset.range (n + 1),
        ((if 2 * j ≤ n then G ((p : ℤ) * ((n : ℤ) - 2 * (j : ℤ))) else 0) -
          if 2 * j < n then G ((p : ℤ) * ((n : ℤ) - 2 * (j : ℤ)) - 2) else 0) := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (by omega : 0 < p)
  simp only [card_filter_mul_sub_eq_sum, sub_smul, Finset.sum_smul, Finset.sum_sub_distrib,
    ite_smul, one_smul, zero_smul]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · have hc : ((p * (n - 2 * j) : ℕ) : ℤ) = (p : ℤ) * ((n : ℤ) - 2 * (j : ℤ)) := by
        push_cast [Nat.cast_sub h]
        ring
      rw [Finset.sum_eq_single (p * (n - 2 * j)), if_pos hc.symm, hc]
      · intro l _ hl
        rw [if_neg]
        intro heq
        apply hl
        rw [← hc] at heq
        exact_mod_cast heq.symm
      · intro hnot
        exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le
          (Nat.mul_le_mul_left p (Nat.sub_le n (2 * j))))) hnot
    · refine Finset.sum_eq_zero fun l _ => ?_
      rw [if_neg]
      intro heq
      have h1 : (n : ℤ) - 2 * (j : ℤ) < 0 := by omega
      have h2 : (p : ℤ) * ((n : ℤ) - 2 * (j : ℤ)) < 0 := mul_neg_of_pos_of_neg hp0 h1
      omega
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · have h2 : 2 ≤ p * (n - 2 * j) := by
        calc 2 = 2 * 1 := rfl
          _ ≤ p * (n - 2 * j) := Nat.mul_le_mul hp (by omega)
      have hc : ((p * (n - 2 * j) - 2 : ℕ) : ℤ) = (p : ℤ) * ((n : ℤ) - 2 * (j : ℤ)) - 2 := by
        push_cast [Nat.cast_sub h2, Nat.cast_sub h.le]
        ring
      rw [Finset.sum_eq_single (p * (n - 2 * j) - 2), if_pos (by rw [hc]; ring), hc]
      · intro l _ hl
        rw [if_neg]
        intro heq
        apply hl
        have h3 : ((p * (n - 2 * j) - 2 : ℕ) : ℤ) = (l : ℤ) := by rw [hc, heq]; ring
        exact_mod_cast h3.symm
      · intro hnot
        exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le
          ((Nat.sub_le _ 2).trans (Nat.mul_le_mul_left p (Nat.sub_le n (2 * j)))))) hnot
    · refine Finset.sum_eq_zero fun l _ => ?_
      rw [if_neg]
      intro heq
      have h1 : (n : ℤ) - 2 * (j : ℤ) ≤ 0 := by omega
      have h2 : (p : ℤ) * ((n : ℤ) - 2 * (j : ℤ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hp0.le h1
      omega

/-- The terms of the differences `n - 2 j ≥ 0` and of the differences `2 j - n < 0`, over the
labels `j ≤ n`, add up to the sum over all the differences `2 i - n`, `i ≤ n`. -/
theorem sum_range_ite_add_ite {M : Type*} [AddCommMonoid M] (n : ℕ) (h : ℤ → M) :
    ∑ j ∈ Finset.range (n + 1),
        ((if 2 * j ≤ n then h ((n : ℤ) - 2 * (j : ℤ)) else 0) +
          if 2 * j < n then h (2 * (j : ℤ) - (n : ℤ)) else 0) =
      ∑ i ∈ Finset.range (n + 1), h (2 * (i : ℤ) - (n : ℤ)) := by
  rw [Finset.sum_add_distrib]
  have h1 : ∑ j ∈ Finset.range (n + 1), (if 2 * j ≤ n then h ((n : ℤ) - 2 * (j : ℤ)) else 0) =
      ∑ i ∈ Finset.range (n + 1), if n ≤ 2 * i then h (2 * (i : ℤ) - (n : ℤ)) else 0 := by
    rw [← Finset.sum_range_reflect
      (fun i : ℕ => if n ≤ 2 * i then h (2 * (i : ℤ) - (n : ℤ)) else 0) (n + 1)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hc : 2 * (((n + 1 - 1 - j : ℕ) : ℤ)) - (n : ℤ) = (n : ℤ) - 2 * (j : ℤ) := by omega
    by_cases hjn : 2 * j ≤ n
    · rw [if_pos hjn, if_pos (by omega), hc]
    · rw [if_neg hjn, if_neg (by omega)]
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hin : n ≤ 2 * i
  · rw [if_pos hin, if_neg (by omega), add_zero]
  · rw [if_neg hin, if_pos (by omega), zero_add]

/-- The exponent sum of a word of the torus braid on `p ≥ 1` strands with `q` twists is
`q (p - 1)`. -/
theorem wordExponent_of_mk_eq_torusBraid {p : ℕ} (hp : 1 ≤ p) (q : ℤ)
    (w : List (Fin (p - 1) × Bool))
    (hw : Braid.BraidGroup.mk p (FreeGroup.mk w) = Braid.torusBraid p q) :
    wordExponent w = q * ((p : ℤ) - 1) := by
  rw [wordExponent_eq_exponentSum, hw, Braid.toAdd_exponentSum_torusBraid, Nat.cast_sub hp,
    Nat.cast_one]

/-- **The coloured Jones polynomial of a torus braid** (Rosso–Jones, Morton).  For a word `w` of
the torus braid on `p ≥ 2` strands with `q` twists, `q` coprime to `p`, the unnormalised coloured
Jones polynomial of colour `N` is, in the variable `T` with `v = T²`,

`T ^ (p q (N² - 1)) ∑ T ^ (-q (p j² + 2 j)) [p j + 1]`,

the sum over `j = -(N - 1), -(N - 3), …, N - 1`.  The closed quantum trace is the sum over the
weights `l` of the traces on the highest weight vectors times the quantum integers `[l + 1]`;
the traces are the monomials of `ColoredJones.weightTrace_sub_weightTrace_torusBraid`, and only
the weights `l = p J` and `l = p J - 2`, `J = n - 2 j > 0`, and `l = 0` contribute, with the
terms of `j = J` and `j = -J`. -/
theorem unnormalized_torusBraid (N p : ℕ) (hp : 2 ≤ p) (q : ℤ) (hpq : IsCoprime (p : ℤ) q)
    (w : List (Fin (p - 1) × Bool))
    (hw : Braid.BraidGroup.mk p (FreeGroup.mk w) = Braid.torusBraid p q) :
    unnormalized N p w =
      T ((p : ℤ) * q * ((N : ℤ) ^ 2 - 1)) *
        ∑ i ∈ Finset.range N,
          T (-(q * ((p : ℤ) * (2 * (i : ℤ) - ((N : ℤ) - 1)) ^ 2 +
              2 * (2 * (i : ℤ) - ((N : ℤ) - 1))))) *
            QuantumGroup.qInt v ((p : ℤ) * (2 * (i : ℤ) - ((N : ℤ) - 1)) + 1) := by
  rcases N with _ | n
  · obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    rw [unnormalized_zero, Finset.range_zero, Finset.sum_empty, mul_zero]
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have he := wordExponent_of_mk_eq_torusBraid (by omega : 1 ≤ p) q w hw
  have hN : ((n + 1 : ℕ) : ℤ) - 1 = n := by push_cast; ring
  -- the term of the weight `μ`, and the term of the difference `J`
  set G : ℤ → LaurentPolynomial ℤ := fun μ =>
    T (q * ((p : ℤ) * ((n : ℤ) ^ 2 + 2 * n) - (μ ^ 2 + 2 * μ)) / p) *
      QuantumGroup.qInt v (μ + 1) with hG
  set h : ℤ → LaurentPolynomial ℤ := fun J =>
    T (-(q * ((p : ℤ) * J ^ 2 + 2 * J))) * QuantumGroup.qInt v ((p : ℤ) * J + 1) with hh
  -- the closed quantum trace as a sum over the weights
  have hA : T (-((((n + 1 : ℕ) : ℤ) ^ 2 - 1) * wordExponent w)) * unnormalized (n + 1) p w =
      ∑ l ∈ Finset.range (p * n + 1),
        (weightTrace n p w l - weightTrace n p w ((l : ℤ) + 2)) *
          QuantumGroup.qInt v ((l : ℤ) + 1) := by
    rw [← sum_braidMatrix_diag_eq_unnormalized (n + 1) p (by omega) (by omega) w]
    have h2 := sum_braidMatrix_diag_mul_T n p w (-2)
    have hl : ∀ l : ℕ, ∑ i ∈ Finset.range (l + 1),
        (T (-2 * ((l : ℤ) - 2 * i)) : LaurentPolynomial ℤ) =
          QuantumGroup.qInt v ((l : ℤ) + 1) := by
      intro l
      rw [← Nat.cast_succ, ← sum_T_eq_qInt (l + 1)]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      push_cast
      ring
    simp only [hl] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 2
    simp only [QuantumGroup.Sl2RMatrix.weight, hN]
    ring
  -- the traces on the highest weight vectors are monomials
  have hB : ∑ l ∈ Finset.range (p * n + 1),
        (weightTrace n p w l - weightTrace n p w ((l : ℤ) + 2)) *
          QuantumGroup.qInt v ((l : ℤ) + 1) =
      ∑ l ∈ Finset.range (p * n + 1),
        (((Finset.univ.filter fun j : Fin (n + 1) =>
            (p : ℤ) * ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) = l).card : ℤ) -
          ((Finset.univ.filter fun j : Fin (n + 1) =>
            (p : ℤ) * ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) = (l : ℤ) + 2).card : ℤ)) • G l := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [weightTrace_sub_weightTrace_torusBraid n p hp q hpq w hw l, smul_mul_assoc]
  -- the terms of the weights `p J` and `p J - 2`
  have hD : ∀ j ∈ Finset.range (n + 1),
      ((if 2 * j ≤ n then G ((p : ℤ) * ((n : ℤ) - 2 * (j : ℤ))) else 0) -
          if 2 * j < n then G ((p : ℤ) * ((n : ℤ) - 2 * (j : ℤ)) - 2) else 0) =
      T (q * ((n : ℤ) ^ 2 + 2 * n)) * ((if 2 * j ≤ n then h ((n : ℤ) - 2 * (j : ℤ)) else 0) +
          if 2 * j < n then h (2 * (j : ℤ) - (n : ℤ)) else 0) := by
    intro j _
    have e1 : G ((p : ℤ) * ((n : ℤ) - 2 * (j : ℤ))) =
        T (q * ((n : ℤ) ^ 2 + 2 * n)) * h ((n : ℤ) - 2 * (j : ℤ)) := by
      have e : q * ((p : ℤ) * ((n : ℤ) ^ 2 + 2 * n) - (((p : ℤ) * ((n : ℤ) - 2 * (j : ℤ))) ^ 2 +
          2 * ((p : ℤ) * ((n : ℤ) - 2 * (j : ℤ))))) =
          p * (q * ((n : ℤ) ^ 2 + 2 * n) + -(q * ((p : ℤ) * ((n : ℤ) - 2 * (j : ℤ)) ^ 2 +
            2 * ((n : ℤ) - 2 * (j : ℤ))))) := by ring
      simp only [hG, hh]
      rw [e, Int.mul_ediv_cancel_left _ hp0, T_add, mul_assoc]
    have e2 : -G ((p : ℤ) * ((n : ℤ) - 2 * (j : ℤ)) - 2) =
        T (q * ((n : ℤ) ^ 2 + 2 * n)) * h (2 * (j : ℤ) - (n : ℤ)) := by
      have e : q * ((p : ℤ) * ((n : ℤ) ^ 2 + 2 * n) -
          (((p : ℤ) * ((n : ℤ) - 2 * (j : ℤ)) - 2) ^ 2 +
            2 * ((p : ℤ) * ((n : ℤ) - 2 * (j : ℤ)) - 2))) =
          p * (q * ((n : ℤ) ^ 2 + 2 * n) + -(q * ((p : ℤ) * (2 * (j : ℤ) - (n : ℤ)) ^ 2 +
            2 * (2 * (j : ℤ) - (n : ℤ))))) := by ring
      have hq : QuantumGroup.qInt v ((p : ℤ) * ((n : ℤ) - 2 * (j : ℤ)) - 2 + 1) =
          -QuantumGroup.qInt v ((p : ℤ) * (2 * (j : ℤ) - (n : ℤ)) + 1) := by
        rw [← QuantumGroup.qInt_neg]
        congr 1
        ring
      simp only [hG, hh]
      rw [e, Int.mul_ediv_cancel_left _ hp0, T_add, hq]
      ring
    by_cases h1 : 2 * j ≤ n <;> by_cases h2 : 2 * j < n
    · rw [if_pos h1, if_pos h2, if_pos h1, if_pos h2, sub_eq_add_neg, e1, e2]
      exact (mul_add _ _ _).symm
    · rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2, sub_zero, add_zero, e1]
    · omega
    · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, sub_zero, add_zero, mul_zero]
  rw [sum_card_sub_card_smul n p hp G, Finset.sum_congr rfl hD, ← Finset.mul_sum,
    sum_range_ite_add_ite n h] at hB
  have hU : unnormalized (n + 1) p w =
      T ((((n + 1 : ℕ) : ℤ) ^ 2 - 1) * wordExponent w) *
        (T (-((((n + 1 : ℕ) : ℤ) ^ 2 - 1) * wordExponent w)) * unnormalized (n + 1) p w) := by
    rw [← mul_assoc, ← T_add, add_neg_cancel, T_zero, one_mul]
  have e3 : (((n + 1 : ℕ) : ℤ) ^ 2 - 1) * (q * ((p : ℤ) - 1)) + q * ((n : ℤ) ^ 2 + 2 * n) =
      (p : ℤ) * q * (((n + 1 : ℕ) : ℤ) ^ 2 - 1) := by
    push_cast
    ring
  rw [hU, hA, hB, ← mul_assoc, ← T_add, he, e3]
  simp only [hh, hN]

end ColoredJones
