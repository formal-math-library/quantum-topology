/-
The coloured Jones value of a torus knot at the root of unity as a value `L(-1)`.
-/
import Canon.Lemmas.ColoredJones.TorusRootOfUnity
import Canon.Lemmas.EichlerIntegral.GaussianLimit

/-!
# Torus knots and Eichler integrals

For coprime `p, q ≥ 2` let `χ` be the even sign with period `2pq` that is `1` at `±(pq - p - q)`
and `-1` at `±(pq - p + q)`.  The Gaussian sums in the coloured Jones value of the torus knot
`T(p, q)` at `exp (2πi/N)` are the second moments of `χ(n) exp (πi n² / (2pqN))`, so the value is
a root of unity times the radial limit at `1/N` of the Eichler integral `∑ n χ(n) exp (πi τ n²/(2pq))`.

* `EichlerIntegral.conj_eval₂_of_torus_formula`: the value as a finite sum;
* `EichlerIntegral.tendsto_torusEichler_natInv`: this finite sum is that radial limit.
-/

open Finset Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace EichlerIntegral

/-- The indicator of a residue modulo `M`, as an integer. -/
def residueInd (M r n : ℕ) : ℤ := if n % M = r then 1 else 0

/-- The sign of the torus knot `T(p, q)`, periodic modulo `2pq`. -/
def torusSign (p q n : ℕ) : ℤ :=
  residueInd (2 * p * q) (p * q - p - q) n + residueInd (2 * p * q) (p * q + p + q) n -
    residueInd (2 * p * q) (p * q + p - q) n - residueInd (2 * p * q) (p * q + q - p) n

/-- The sign times the phase `exp (πi n² / (2pqN))`. -/
def torusCoeff (p q N n : ℕ) : ℂ :=
  (torusSign p q n : ℂ) * Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 / (2 * p * q * N))

/-- The torus sign is periodic. -/
theorem torusSign_periodic (p q : ℕ) : Function.Periodic (torusSign p q) (2 * p * q) := fun n => by
  simp [torusSign, residueInd]

variable {p q N : ℕ}

/-- The two sums of `p` and `q` against `p q`. -/
theorem add_lt_mul_of_coprime (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q) :
    p + q < p * q := by
  have hne : p ≠ q := fun h => by
    subst h
    rw [Nat.coprime_self] at hpq
    omega
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · nlinarith [Nat.mul_le_mul_right q hp]
  · nlinarith [Nat.mul_le_mul_left p hq]

/-- The phase times the sign has period `2pqN`. -/
theorem torusCoeff_periodic (hp : 1 ≤ p) (hq : 1 ≤ q) (hN : 1 ≤ N) :
    Function.Periodic (torusCoeff p q N) (2 * p * q * N) := by
  intro n
  have h : torusSign p q (n + 2 * p * q * N) = torusSign p q n := by
    rw [mul_comm (2 * p * q) N]
    exact (torusSign_periodic p q).nat_mul N n
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [torusCoeff, torusCoeff, h]
  congr 1
  rw [show Real.pi * Complex.I * ((n + 2 * p * q * N : ℕ) : ℂ) ^ 2 / (2 * p * q * N) =
      Real.pi * Complex.I * (n : ℂ) ^ 2 / (2 * p * q * N) +
        ((n + p * q * N : ℕ) : ℤ) * (2 * Real.pi * Complex.I) by
    push_cast; field_simp; ring]
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- A sum over a range of a multiple, by blocks. -/
theorem sum_range_mul_blocks {M : Type*} [AddCommMonoid M] (f : ℕ → M) (P K : ℕ) :
    ∑ n ∈ range (P * K), f n = ∑ i ∈ range K, ∑ r ∈ range P, f (P * i + r) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Nat.mul_succ, sum_range_add, sum_range_succ, ih]

/-- A weighted sum of the sign and phase over a period, by the four residues. -/
theorem sum_torusCoeff_mul (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q) (g : ℕ → ℂ) :
    ∑ n ∈ range (2 * p * q * N), g n * torusCoeff p q N n =
      ∑ i ∈ range N,
        ((fun n => g n * Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 / (2 * p * q * N)))
            (2 * p * q * i + (p * q - p - q)) +
          (fun n => g n * Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 / (2 * p * q * N)))
            (2 * p * q * i + (p * q + p + q)) -
          (fun n => g n * Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 / (2 * p * q * N)))
            (2 * p * q * i + (p * q + p - q)) -
          (fun n => g n * Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 / (2 * p * q * N)))
            (2 * p * q * i + (p * q + q - p))) := by
  have hlt := add_lt_mul_of_coprime hp hq hpq
  have h2 : 2 * p * q = p * q + p * q := by ring
  rw [sum_range_mul_blocks]
  refine sum_congr rfl fun i _ => ?_
  have hmod : ∀ r ∈ range (2 * p * q), (2 * p * q * i + r) % (2 * p * q) = r := fun r hr => by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.1 hr)]
  rw [sum_congr rfl fun r hr => by
    rw [torusCoeff, torusSign, residueInd, residueInd, residueInd, residueInd, hmod r hr]]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, add_mul,
    sub_mul, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ite_mul,
    mul_ite, one_mul, zero_mul, mul_zero, sum_ite_eq', mem_range]
  rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]

/-- A weight symmetric about the middle of the period and the phase see two residues twice. -/
theorem sum_torusCoeff_mul_symm (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q) (g : ℕ → ℂ)
    (hg : ∀ a b, a + b = 2 * p * q * N → g a = g b) :
    ∑ n ∈ range (2 * p * q * N), g n * torusCoeff p q N n =
      2 * ∑ i ∈ range N,
        (g (2 * p * q * i + (p * q + p + q)) * Complex.exp (Real.pi * Complex.I *
            ((2 * p * q * i + (p * q + p + q) : ℕ) : ℂ) ^ 2 / (2 * p * q * N)) -
          g (2 * p * q * i + (p * q + q - p)) * Complex.exp (Real.pi * Complex.I *
            ((2 * p * q * i + (p * q + q - p) : ℕ) : ℂ) ^ 2 / (2 * p * q * N))) := by
  set G := fun n : ℕ => g n * Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 / (2 * p * q * N))
    with hG
  have hlt := add_lt_mul_of_coprime hp hq hpq
  have hsymm : ∀ a b, a + b = 2 * p * q * N → G a = G b := by
    intro a b h
    have hd : (2 : ℂ) * p * q * N = a + b := by exact_mod_cast congrArg (Nat.cast : ℕ → ℂ) h.symm
    rcases Nat.eq_zero_or_pos (a + b) with h0 | h0
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      rfl
    have hne : (a : ℂ) + b ≠ 0 := by exact_mod_cast h0.ne'
    simp only [hG, hg a b h, hd]
    congr 1
    rw [show Real.pi * Complex.I * (a : ℂ) ^ 2 / (a + b) =
        Real.pi * Complex.I * (b : ℂ) ^ 2 / (a + b) + Real.pi * Complex.I * ((a : ℂ) - b) by
      field_simp; ring, Complex.exp_add]
    have hev : Even ((a : ℤ) - b) := by
      refine ⟨(a : ℤ) - p * q * N, ?_⟩
      have := congrArg (Nat.cast : ℕ → ℤ) h
      push_cast at this
      linarith
    obtain ⟨k, hk⟩ := hev
    have hkc : (a : ℂ) - b = k + k := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hk
    rw [hkc, show Real.pi * Complex.I * ((k : ℂ) + k) = k * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [sum_torusCoeff_mul hp hq hpq]
  show ∑ i ∈ range N, (G (2 * p * q * i + (p * q - p - q)) + G (2 * p * q * i + (p * q + p + q)) -
      G (2 * p * q * i + (p * q + p - q)) - G (2 * p * q * i + (p * q + q - p))) =
    2 * ∑ i ∈ range N, (G (2 * p * q * i + (p * q + p + q)) - G (2 * p * q * i + (p * q + q - p)))
  have hfl : ∀ r r', r + r' = 2 * p * q →
      ∑ i ∈ range N, G (2 * p * q * i + r) = ∑ i ∈ range N, G (2 * p * q * i + r') := by
    intro r r' hr
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => hsymm _ _ ?_
    obtain ⟨j, rfl⟩ : ∃ j, N = i + 1 + j := ⟨N - i - 1, by have := mem_range.1 hi; omega⟩
    rw [show i + 1 + j - 1 - i = j by omega]
    linear_combination hr
  have h2 : 2 * p * q = p * q + p * q := by ring
  simp only [sum_sub_distrib, sum_add_distrib,
    hfl (p * q - p - q) (p * q + p + q) (by omega),
    hfl (p * q + p - q) (p * q + q - p) (by omega)]
  ring

/-- The phase of `chirp`, conjugated, after the shift by `pqN`. -/
theorem conj_chirp_shift (hp : 1 ≤ p) (hq : 1 ≤ q) (hN : 1 ≤ N) {a : ℤ} {n : ℕ}
    (h : (n : ℤ) = a + p * q * N) (hn : Odd n) :
    conj (GaussSum.chirp (2 * p * q * N) a) =
      -Complex.exp (Real.pi * Complex.I * (p * q * N) / 2) *
        Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 / (2 * p * q * N)) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨k, rfl⟩ := hn
  have ha : (a : ℂ) = ((2 * k + 1 : ℕ) : ℂ) - p * q * N := by
    have := congrArg (Int.cast : ℤ → ℂ) h
    push_cast at this ⊢
    linear_combination -this
  rw [GaussSum.chirp, ← Complex.exp_conj, neg_mul, ← Complex.exp_add,
    show -Complex.exp (Real.pi * Complex.I * (p * q * N) / 2 +
        Real.pi * Complex.I * ((2 * k + 1 : ℕ) : ℂ) ^ 2 / (2 * p * q * N)) =
      Complex.exp (Real.pi * Complex.I * (p * q * N) / 2 +
        Real.pi * Complex.I * ((2 * k + 1 : ℕ) : ℂ) ^ 2 / (2 * p * q * N) - Real.pi * Complex.I) by
      rw [Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(k : ℤ), ?_⟩
  simp only [map_div₀, map_mul, map_neg, map_pow, map_sub, Complex.conj_ofReal, Complex.conj_I,
    map_natCast, ha]
  push_cast
  field_simp
  ring

/-- The conjugate of the weighted Gaussian sums of a torus knot as a moment of the sign. -/
theorem conj_torusSum (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q) (hN : 1 ≤ N)
    (hzero : GaussSum.torusZero p q N = 0) :
    2 * conj (GaussSum.torusSum p q N) = Complex.exp (Real.pi * Complex.I * (p * q * N) / 2) *
      ∑ n ∈ range (2 * p * q * N),
        ((n : ℂ) ^ 2 - ((2 * p * q * N : ℕ) : ℂ) * n) * torusCoeff p q N n := by
  have hlt := add_lt_mul_of_coprime hp hq hpq
  rw [sum_torusCoeff_mul_symm hp hq hpq _ fun a b h => by
    rw [← h]; push_cast; ring]
  have hodd : Odd (p * q + p + q) := by
    rcases Nat.even_or_odd p with ⟨a, ha⟩ | ⟨a, ha⟩
    · rcases Nat.even_or_odd q with ⟨b, hb⟩ | ⟨b, hb⟩
      · exfalso
        have := Nat.dvd_gcd (⟨a, by omega⟩ : 2 ∣ p) (⟨b, by omega⟩ : 2 ∣ q)
        rw [hpq.gcd_eq_one] at this
        omega
      · exact ⟨a * q + a + b, by rw [ha, hb]; ring⟩
    · rcases Nat.even_or_odd q with ⟨b, hb⟩ | ⟨b, hb⟩
      · exact ⟨b * p + a + b, by rw [ha, hb]; ring⟩
      · exact ⟨2 * a * b + 2 * a + 2 * b + 1, by rw [ha, hb]; ring⟩
  have hev : ∀ i, Even (2 * p * q * i) := fun i => ⟨p * q * i, by ring⟩
  have hp2 : p ≤ p * q + q := by nlinarith
  have hodd' : Odd (p * q + q - p) := by
    obtain ⟨c, hc⟩ := hodd
    exact ⟨c - p, by omega⟩
  have hz := congrArg conj hzero
  rw [GaussSum.torusZero, map_zero, map_sum] at hz
  rw [GaussSum.torusSum, map_sum, mul_sum, mul_sum, mul_sum]
  set K := Complex.exp (Real.pi * Complex.I * (p * q * N) / 2)
  set C := ((p : ℂ) * q * N) ^ 2
  have hterm : ∀ i ∈ range N,
      conj ((((GaussSum.torusNPlus p q N i : ℤ) : ℂ) ^ 2 *
          GaussSum.chirp (2 * p * q * N) (GaussSum.torusNPlus p q N i) -
        ((GaussSum.torusNMinus p q N i : ℤ) : ℂ) ^ 2 *
          GaussSum.chirp (2 * p * q * N) (GaussSum.torusNMinus p q N i))) =
      K * ((((2 * p * q * i + (p * q + p + q) : ℕ) : ℂ) ^ 2 - ((2 * p * q * N : ℕ) : ℂ) *
          ((2 * p * q * i + (p * q + p + q) : ℕ) : ℂ)) * Complex.exp (Real.pi * Complex.I *
            ((2 * p * q * i + (p * q + p + q) : ℕ) : ℂ) ^ 2 / (2 * p * q * N)) -
        (((2 * p * q * i + (p * q + q - p) : ℕ) : ℂ) ^ 2 - ((2 * p * q * N : ℕ) : ℂ) *
          ((2 * p * q * i + (p * q + q - p) : ℕ) : ℂ)) * Complex.exp (Real.pi * Complex.I *
            ((2 * p * q * i + (p * q + q - p) : ℕ) : ℂ) ^ 2 / (2 * p * q * N))) +
      C * conj (GaussSum.chirp (2 * p * q * N) (GaussSum.torusNPlus p q N i) -
          GaussSum.chirp (2 * p * q * N) (GaussSum.torusNMinus p q N i)) := by
    intro i _
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, map_intCast, map_intCast, map_sub,
      conj_chirp_shift (by omega) (by omega) hN (a := GaussSum.torusNPlus p q N i)
        (n := 2 * p * q * i + (p * q + q - p))
        (by rw [GaussSum.torusNPlus]; push_cast [Nat.cast_sub hp2]; ring) ((hev i).add_odd hodd'),
      conj_chirp_shift (by omega) (by omega) hN (a := GaussSum.torusNMinus p q N i)
        (n := 2 * p * q * i + (p * q + p + q))
        (by rw [GaussSum.torusNMinus]; push_cast; ring) ((hev i).add_odd hodd),
      GaussSum.torusNPlus, GaussSum.torusNMinus]
    push_cast [Nat.cast_sub hp2]
    ring
  rw [← mul_sum, sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum, hz, mul_zero,
    add_zero]
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- **The value at the root of unity.**  The conjugate of the value of a Laurent polynomial that
satisfies the Rosso–Jones formula is a root of unity times the second moment of the sign. -/
theorem conj_eval₂_of_torus_formula (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q) (hN : 1 ≤ N)
    {J : LaurentPolynomial ℤ}
    (hJ : QuantumGroup.qInt ColoredJones.v N * J =
      LaurentPolynomial.T ((p : ℤ) * q * ((N : ℤ) ^ 2 - 1)) *
      ∑ i ∈ Finset.range N,
        LaurentPolynomial.T (-(q * ((p : ℤ) * (2 * (i : ℤ) - ((N : ℤ) - 1)) ^ 2 +
            2 * (2 * (i : ℤ) - ((N : ℤ) - 1))))) *
          QuantumGroup.qInt ColoredJones.v ((p : ℤ) * (2 * (i : ℤ) - ((N : ℤ) - 1)) + 1)) :
    conj (LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _)) J) =
      Complex.exp (2 * Real.pi * Complex.I / N) ^ ((p - 1) * (q - 1) / 2) *
        (-(1 / 2 : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) *
            (((p * q - p - q : ℕ) : ℂ) ^ 2) / (4 * p * q * N)) *
          (-(∑ n ∈ range (2 * p * q * N),
              ((n : ℂ) ^ 2 - ((2 * p * q * N : ℕ) : ℂ) * n) * torusCoeff p q N n) /
            (2 * ((2 * p * q * N : ℕ) : ℂ)))) := by
  have hlt := add_lt_mul_of_coprime hp hq hpq
  obtain ⟨hzero, hval⟩ := ColoredJones.eval₂_eq_of_torus_formula (by omega) (by omega) hN hJ
  have hS := conj_torusSum hp hq hpq hN hzero
  set S₂ := ∑ n ∈ range (2 * p * q * N),
    ((n : ℂ) ^ 2 - ((2 * p * q * N : ℕ) : ℂ) * n) * torusCoeff p q N n
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hh : (((p - 1) * (q - 1) / 2 : ℕ) : ℂ) * 2 = ((p : ℂ) - 1) * ((q : ℂ) - 1) := by
    have h2 : 2 ∣ (p - 1) * (q - 1) := by
      rcases Nat.even_or_odd p with ⟨a, ha⟩ | ⟨a, ha⟩
      · rcases Nat.even_or_odd q with ⟨b, hb⟩ | ⟨b, hb⟩
        · exfalso
          have := Nat.dvd_gcd (⟨a, by omega⟩ : 2 ∣ p) (⟨b, by omega⟩ : 2 ∣ q)
          rw [hpq.gcd_eq_one] at this
          omega
        · exact Dvd.dvd.mul_left ⟨b, by omega⟩ _
      · exact Dvd.dvd.mul_right ⟨a, by omega⟩ _
    have := congrArg (Nat.cast : ℕ → ℂ) (Nat.div_mul_cancel h2)
    push_cast [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_sub (show 1 ≤ q by omega)] at this ⊢
    linear_combination this
  rw [hval, map_div₀, map_mul, map_mul, map_mul, map_mul, map_natCast, map_natCast, map_natCast,
    map_ofNat, ← Complex.exp_conj, show conj (GaussSum.torusSum p q N) =
      Complex.exp (Real.pi * Complex.I * (p * q * N) / 2) * S₂ / 2 by
    rw [← hS, mul_div_cancel_left₀ _ two_ne_zero], ← Complex.exp_nat_mul]
  simp only [map_div₀, map_mul, map_add, map_sub, map_pow, Complex.conj_ofReal, Complex.conj_I,
    map_natCast, map_ofNat, map_one]
  have he : Complex.exp ((Real.pi : ℂ) * -Complex.I *
        ((p : ℂ) ^ 2 * q ^ 2 * ((N : ℂ) ^ 2 - 1) + p ^ 2 + q ^ 2) / (2 * p * q * N)) *
      Complex.exp (Real.pi * Complex.I * (p * q * N) / 2) =
      Complex.exp ((((p - 1) * (q - 1) / 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / N)) *
        Complex.exp (-(2 * Real.pi * Complex.I) *
            (((p * q - p - q : ℕ) : ℂ) ^ 2) / (4 * p * q * N)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast [Nat.cast_sub (show q ≤ p * q - p by omega), Nat.cast_sub (show p ≤ p * q by omega)]
    field_simp
    linear_combination (-8 * (p : ℂ) * q) * hh
  push_cast
  linear_combination (S₂ / (8 * p * q * N)) * he

/-- The finite sum is the limit of `∑ χ(n) n exp (πi n²/(2pqN) - s n²)` as `s → 0` in a cone. -/
theorem tendsto_torusEichler_natInv (hp : 2 ≤ p) (hq : 2 ≤ q) (hN : 1 ≤ N)
    (h0 : ∑ n ∈ range (2 * p * q * N), torusCoeff p q N n = 0) {ι : Type*} {l : Filter ι}
    {s : ι → ℂ} {C : ℝ} (hC : 0 < C) (hs : Tendsto s l (𝓝 0))
    (hcone : ∀ᶠ i in l, 0 < (s i).re ∧ ‖s i‖ ≤ C * (s i).re) :
    Tendsto (fun i => ∑' n : ℕ, torusCoeff p q N n * ((n : ℂ) * Complex.exp (-s i * (n : ℂ) ^ 2))) l
      (𝓝 (-(∑ n ∈ range (2 * p * q * N),
          ((n : ℂ) ^ 2 - ((2 * p * q * N : ℕ) : ℂ) * n) * torusCoeff p q N n) /
            (2 * ((2 * p * q * N : ℕ) : ℂ)))) :=
  tendsto_tsum_mul_nat_mul_exp_sq (by positivity) (torusCoeff_periodic (by omega) (by omega) hN)
    h0 hC hs hcone

end EichlerIntegral
