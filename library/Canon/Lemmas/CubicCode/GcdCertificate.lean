import Canon.Lemmas.CubicCode.BitPolynomial
import Canon.Lemmas.CubicCode.Curve
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Greatest common divisors on the curve of the cubic code

Over a field with four elements `{0, 1, ω, ω²}` a pair `(a, b)` of natural numbers stands for the
polynomial `a + ω b`. The extended Euclidean algorithm on pairs proposes a greatest common divisor
of the charges of `x ^ m - 1`, `y ^ m - 1`, `z ^ m - 1`, and `checkGcd` verifies that it divides
the three and is a combination of them.

## Main results

* `CubicCode.exists_gcd_of_checkGcd`: a successful check gives the greatest common divisor and its
  degree.
-/

namespace CubicCode

/-- Addition of pairs. -/
def pairAdd (p q : ℕ × ℕ) : ℕ × ℕ := (p.1 ^^^ q.1, p.2 ^^^ q.2)

/-- Multiplication of pairs, with `ω² = ω + 1`. -/
def pairMul (p q : ℕ × ℕ) : ℕ × ℕ :=
  (clmul p.1 q.1 ^^^ clmul p.2 q.2, clmul p.1 q.2 ^^^ clmul p.2 q.1 ^^^ clmul p.2 q.2)

/-- The three linear charges, of `x`, `y` and `z`, as pairs. -/
def linePair : Fin 3 → ℕ × ℕ := ![(1, 3), (2, 0), (2, 3)]

/-- The charge of `X i ^ m - 1` as a pair. -/
def periodPair (m : ℕ) (i : Fin 3) : ℕ × ℕ :=
  pairAdd (Nat.rec (1, 0) (fun _ q => pairMul q (linePair i)) m) (1, 0)

/-- Whether a pair is zero. -/
def pairIsZero (p : ℕ × ℕ) : Bool := p.1 ||| p.2 == 0

/-- The degree of a pair. -/
def pairDegree (p : ℕ × ℕ) : ℕ := Nat.log2 (p.1 ||| p.2)

/-- A pair multiplied by an element of the field. -/
def pairScale (c p : ℕ × ℕ) : ℕ × ℕ :=
  bif c.2 == 0 then (bif c.1 == 0 then (0, 0) else p)
  else bif c.1 == 0 then (p.2, p.1 ^^^ p.2) else (p.1 ^^^ p.2, p.1)

/-- The leading coefficient of a pair. -/
def pairLead (p : ℕ × ℕ) : ℕ × ℕ := ((p.1 >>> pairDegree p) % 2, (p.2 >>> pairDegree p) % 2)

/-- The monomial, as coefficient and exponent, that carries the leading term of `q` to that
of `p`. -/
def pairFactor (p q : ℕ × ℕ) : (ℕ × ℕ) × ℕ :=
  let c := pairLead q
  (pairScale (bif c.2 == 0 then (1, 0) else bif c.1 == 0 then (1, 1) else (0, 1)) (pairLead p),
    pairDegree p - pairDegree q)

/-- A pair multiplied by a monomial. -/
def pairMonomialMul (c : (ℕ × ℕ) × ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let s := pairScale c.1 p
  (s.1 <<< c.2, s.2 <<< c.2)

/-- The Euclidean algorithm on rows of four pairs, ordered by the first one: a row holds a
combination and its three coefficients. -/
def euclid (n : ℕ) (r s : Fin 4 → ℕ × ℕ) : Fin 4 → ℕ × ℕ :=
  Nat.rec (motive := fun _ => (Fin 4 → ℕ × ℕ) → (Fin 4 → ℕ × ℕ) → Fin 4 → ℕ × ℕ) (fun r _ => r)
    (fun _ f r s =>
      bif pairIsZero (s 0) then r
      else bif pairIsZero (r 0) then s
      else bif Nat.ble (pairDegree (s 0)) (pairDegree (r 0)) then
        let c := pairFactor (r 0) (s 0)
        f ![pairAdd (r 0) (pairMonomialMul c (s 0)), pairAdd (r 1) (pairMonomialMul c (s 1)),
          pairAdd (r 2) (pairMonomialMul c (s 2)), pairAdd (r 3) (pairMonomialMul c (s 3))] s
      else
        let c := pairFactor (s 0) (r 0)
        f ![pairAdd (s 0) (pairMonomialMul c (r 0)), pairAdd (s 1) (pairMonomialMul c (r 1)),
          pairAdd (s 2) (pairMonomialMul c (r 2)), pairAdd (s 3) (pairMonomialMul c (r 3))] r)
    n r s

/-- The quotient of two pairs. -/
def pairQuotient (n : ℕ) (p g : ℕ × ℕ) : ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ → ℕ × ℕ) (fun _ => (0, 0))
    (fun _ f p =>
      bif pairIsZero p || !Nat.ble (pairDegree g) (pairDegree p) then (0, 0)
      else
        pairAdd (pairMonomialMul (pairFactor p g) (1, 0))
          (f (pairAdd p (pairMonomialMul (pairFactor p g) g))))
    n p

/-- The check that the output of the Euclidean algorithm has degree `d`, divides the three
charges and is the stated combination of them. -/
def checkGcd (m d : ℕ) : Bool :=
  let x := periodPair m 0
  let y := periodPair m 1
  let z := periodPair m 2
  let r := euclid 1000 (euclid 1000 ![x, (1, 0), (0, 0), (0, 0)] ![y, (0, 0), (1, 0), (0, 0)])
    ![z, (0, 0), (0, 0), (1, 0)]
  let g := r 0
  !pairIsZero g && pairDegree g == d &&
    pairAdd (pairMul x (r 1)) (pairAdd (pairMul y (r 2)) (pairMul z (r 3))) == g &&
    pairMul (pairQuotient 1000 x g) g == x && pairMul (pairQuotient 1000 y g) g == y &&
    pairMul (pairQuotient 1000 z g) g == z

variable {K : Type*} [Field K] [Algebra (ZMod 2) K]

open Polynomial

/-- The polynomial `a + ω b` of a pair `(a, b)`. -/
noncomputable def pairPoly (ω : K) (p : ℕ × ℕ) : K[X] :=
  (bitPoly p.1).map (algebraMap (ZMod 2) K) + C ω * (bitPoly p.2).map (algebraMap (ZMod 2) K)

/-- The pair `(1, 0)` is one. -/
theorem pairPoly_one (ω : K) : pairPoly ω (1, 0) = 1 := by
  simp [pairPoly, bitPoly_zero, show bitPoly 1 = 1 from bitPoly_two_pow 0]

/-- Addition of pairs is addition. -/
theorem pairPoly_add (ω : K) (p q : ℕ × ℕ) :
    pairPoly ω (pairAdd p q) = pairPoly ω p + pairPoly ω q := by
  simp only [pairPoly, pairAdd, bitPoly_xor, Polynomial.map_add]
  ring

variable {ω : K} (hω : ω ^ 2 + ω + 1 = 0)
include hω

/-- Multiplication of pairs is multiplication. -/
theorem pairPoly_mul (p q : ℕ × ℕ) :
    pairPoly ω (pairMul p q) = pairPoly ω p * pairPoly ω q := by
  have hC : (C ω) ^ 2 = C ω + 1 := by rw [← map_pow, omega_sq hω, map_add, map_one]
  simp only [pairPoly, pairMul, bitPoly_xor, bitPoly_clmul, Polynomial.map_add,
    Polynomial.map_mul]
  linear_combination
    (-((bitPoly p.2).map (algebraMap (ZMod 2) K) * (bitPoly q.2).map (algebraMap (ZMod 2) K))) * hC

/-- The three pairs of `linePair` are the charges of the variables. -/
theorem pairPoly_linePair (i : Fin 3) :
    pairPoly ω (linePair i) = charge ω (MvPolynomial.X i) := by
  have h1 : bitPoly 1 = 1 := bitPoly_two_pow 0
  have h2 : bitPoly 2 = X := by simpa using bitPoly_two_pow 1
  have h3 : bitPoly 3 = X + 1 := by
    rw [show 3 = 2 ^^^ 1 from rfl, bitPoly_xor, h1, h2]
  have hC : (C ω) ^ 2 = C ω + 1 := by rw [← map_pow, omega_sq hω, map_add, map_one]
  fin_cases i <;>
    simp [pairPoly, linePair, bitPoly_zero, h1, h2, h3, charge_X_zero, charge_X_one,
      charge_X_two] <;> grind

/-- `periodPair m i` is the charge of `X i ^ m - 1`. -/
theorem pairPoly_periodPair (m : ℕ) (i : Fin 3) :
    pairPoly ω (periodPair m i) = charge ω (MvPolynomial.X i) ^ m - 1 := by
  have h2 := polynomial_two_eq_zero (K := K)
  have hp : pairPoly ω (Nat.rec (1, 0) (fun _ q => pairMul q (linePair i)) m) =
      charge ω (MvPolynomial.X i) ^ m := by
    induction m with
    | zero => exact pairPoly_one ω
    | succ m ih => rw [pow_succ, ← ih, ← pairPoly_linePair hω, ← pairPoly_mul hω]
  rw [periodPair, pairPoly_add, hp, pairPoly_one]
  linear_combination h2

/-- The degree of a non-zero pair is that of its polynomial. -/
theorem natDegree_pairPoly {p : ℕ × ℕ} (hp : pairIsZero p = false) :
    pairPoly ω p ≠ 0 ∧ (pairPoly ω p).natDegree = pairDegree p := by
  have h0 : p.1 ||| p.2 ≠ 0 := by simpa [pairIsZero] using hp
  have hc : ∀ i, (pairPoly ω p).coeff i = algebraMap (ZMod 2) K (if p.1.testBit i then 1 else 0) +
      ω * algebraMap (ZMod 2) K (if p.2.testBit i then 1 else 0) := fun i => by
    simp [pairPoly, coeff_bitPoly]
  have hne : (pairPoly ω p).coeff (pairDegree p) ≠ 0 := by
    intro h
    obtain ⟨ha, hb⟩ := eq_zero_of_add_omega_mul hω ((hc _).symm.trans h)
    have ht := Nat.testBit_log2 h0
    rw [Nat.testBit_or] at ht
    rcases Bool.or_eq_true_iff.1 ht with ht | ht
    · simp [pairDegree, ht] at ha
    · simp [pairDegree, ht] at hb
  refine ⟨fun h => hne (by simp [h]), natDegree_eq_of_le_of_coeff_ne_zero ?_ hne⟩
  refine natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
  have : (p.1 ||| p.2).testBit i = false := Nat.testBit_lt_two_pow
    (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right two_pos hi))
  rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
  simp [hc, this]

/-- A successful check gives a common divisor of the three charges which is a combination of
them, and its degree. -/
theorem exists_gcd_of_checkGcd {m d : ℕ} (h : checkGcd m d = true) :
    ∃ G : K[X], G.natDegree = d ∧ G ≠ 0 ∧
      (∀ i, G ∣ charge ω (MvPolynomial.X i) ^ m - 1) ∧
      ∃ a : Fin 3 → K[X], ∑ i, a i * (charge ω (MvPolynomial.X i) ^ m - 1) = G := by
  simp only [checkGcd, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨h0, hd⟩, ha⟩, hx⟩, hy⟩, hz⟩ := h
  generalize euclid 1000 _ _ = r at h0 hd ha hx hy hz
  obtain ⟨hne, hdeg⟩ := natDegree_pairPoly hω h0
  refine ⟨pairPoly ω (r 0), hdeg.trans hd, hne, fun i => ?_,
    ![pairPoly ω (r 1), pairPoly ω (r 2), pairPoly ω (r 3)], ?_⟩
  · rw [← pairPoly_periodPair hω]
    fin_cases i
    · exact ⟨_, ((congrArg (pairPoly ω) hx).symm.trans (pairPoly_mul hω _ _)).trans (mul_comm _ _)⟩
    · exact ⟨_, ((congrArg (pairPoly ω) hy).symm.trans (pairPoly_mul hω _ _)).trans (mul_comm _ _)⟩
    · exact ⟨_, ((congrArg (pairPoly ω) hz).symm.trans (pairPoly_mul hω _ _)).trans (mul_comm _ _)⟩
  · rw [Fin.sum_univ_three, ← congrArg (pairPoly ω) ha]
    simp only [pairPoly_add, pairPoly_mul hω, pairPoly_periodPair hω, Matrix.cons_val]
    ring

end CubicCode
