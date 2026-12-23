/-
Relations between neighbouring sums of Racah at a root of unity.
-/
import Canon.Lemmas.FurtherTheory.QuantumSixJ.Factorial
import Canon.Lemmas.TuraevViro.QNumber
import Canon.Lemmas.TuraevViro.RootOfUnity
import Canon.TuraevViro.Coefficient

/-!
# Relations between neighbouring quantum 6j-symbols

The quantum `6j`-symbol of the Turaev–Viro state sums is an alternating sum over one index, due to
Racah, that depends on seven half sums.  At a root of unity the sum may run over all indices below
the level, and then neighbouring sums satisfy relations with three terms.  Each of them is proved
term by term, up to a difference that telescopes.

## Main definitions

* `Checks.TuraevViroMoves.racah`: Racah's sum with integral half sums.

## Main results

* `Checks.TuraevViroMoves.sixJ_eq_racah`: the `6j`-symbol is such a sum.
* `Checks.TuraevViroMoves.racah_add_add`, `racah_add_sub`, `racah_sub_sub`: the relations.
-/

namespace Checks.TuraevViroMoves

open QuantumGroup _root_.TuraevViro Finset
open FurtherTheory.QuantumSixJ (ifac ifac_natCast ifac_of_neg)

/-- Two products of four quantum integers whose zeros have one sum differ by three products with
two common zeros. -/
theorem prod_qInt_sub_prod_qInt {R : Type*} [CommRing R] (v : Rˣ) {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℤ}
    (h : a₁ + a₂ + a₃ + a₄ = b₁ + b₂ + b₃ + b₄) (z : ℤ) :
    qInt v (z - a₁) * qInt v (z - a₂) * qInt v (z - a₃) * qInt v (z - a₄) -
        qInt v (z - b₁) * qInt v (z - b₂) * qInt v (z - b₃) * qInt v (z - b₄) =
      qInt v (b₁ - a₃) * qInt v (b₁ - a₄) * (qInt v (z - a₁) * qInt v (z - a₂)) -
        qInt v (a₁ - b₃) * qInt v (a₁ - b₄) * (qInt v (z - b₁) * qInt v (z - b₂)) -
        qInt v (a₂ - b₂) * qInt v (a₁ + a₂ - b₃ - b₄) *
          (qInt v (z - a₁) * qInt v (z - b₁)) := by
  -- `[x + s] [y + s] = [x] [y] + [s] [x + y + s]`
  have key (x y s : ℤ) : qInt v (x + s) * qInt v (y + s) =
      qInt v x * qInt v y + qInt v s * qInt v (x + y + s) := by
    have h := qInt_mul_qInt_sub_cyclic v (x + s) (x + y + s) x
    rw [show x + y + s - x = y + s by ring, show x - (x + s) = -s by ring,
      show x + s - (x + y + s) = -y by ring, qInt_neg, qInt_neg] at h
    linear_combination h
  have h1 := key (b₁ - a₃) (b₁ - a₄) (z - b₁)
  have h2 := key (a₁ - b₃) (a₁ - b₄) (z - a₁)
  have h3 := key (z - b₂) (-(z + a₁ - b₃ - b₄)) (b₂ - a₂)
  rw [show b₁ - a₃ + (z - b₁) = z - a₃ by ring, show b₁ - a₄ + (z - b₁) = z - a₄ by ring,
    show b₁ - a₃ + (b₁ - a₄) + (z - b₁) = z + a₁ + a₂ - b₂ - b₃ - b₄ by linear_combination -h] at h1
  rw [show a₁ - b₃ + (z - a₁) = z - b₃ by ring, show a₁ - b₄ + (z - a₁) = z - b₄ by ring,
    show a₁ - b₃ + (a₁ - b₄) + (z - a₁) = z + a₁ - b₃ - b₄ by ring] at h2
  rw [show z - b₂ + (b₂ - a₂) = z - a₂ by ring,
    show -(z + a₁ - b₃ - b₄) + (b₂ - a₂) = -(z + a₁ + a₂ - b₂ - b₃ - b₄) by ring,
    show z - b₂ + -(z + a₁ - b₃ - b₄) + (b₂ - a₂) = -(a₁ + a₂ - b₃ - b₄) by ring,
    show b₂ - a₂ = -(a₂ - b₂) by ring, qInt_neg, qInt_neg, qInt_neg, qInt_neg] at h3
  linear_combination qInt v (z - a₁) * qInt v (z - a₂) * h1 -
    qInt v (z - b₁) * qInt v (z - b₂) * h2 - qInt v (z - a₁) * qInt v (z - b₁) * h3

variable {K : Type*} [Field K] {v : Kˣ} {r : ℕ}

/-- Below the level `1 / [n]! = [n + 1] / [n + 1]!`, also for negative `n`. -/
theorem ifac_eq_mul (hq : QIntNeZero (K := K) v r) {n m : ℤ} (h : n + 1 = m) (hm : m < r) :
    ifac v n = qInt v m * ifac v m := by
  subst h
  rcases lt_trichotomy (n + 1) 0 with h | h | h
  · rw [ifac_of_neg v (by omega), ifac_of_neg v h, mul_zero]
  · rw [ifac_of_neg v (by omega), h, qInt_zero, zero_mul]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
    have h1 : qInt v ((m : ℤ) + 1) ≠ (0 : K) := by exact_mod_cast hq (m + 1) (by omega) (by omega)
    rw [← Nat.cast_succ, ifac_natCast, ifac_natCast, qFactorial_succ, Nat.cast_succ, mul_inv,
      mul_left_comm, mul_inv_cancel₀ h1, mul_one]

/-- The term of index `z` of Racah's sum. -/
def racahTerm (v : Kˣ) (T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ : ℤ) (z : ℕ) : K :=
  (-1) ^ z * qFactorial v (z + 1) *
    (ifac v (z - T₁) * ifac v (z - T₂) * ifac v (z - T₃) * ifac v (z - T₄)) *
    (ifac v (Q₁ - z) * ifac v (Q₂ - z) * ifac v (Q₃ - z))

/-- Racah's sum at a level. -/
def racah (v : Kˣ) (r : ℕ) (T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ : ℤ) : K :=
  ∑ z ∈ range r, racahTerm v T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ z

variable {T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ : ℤ}

/-- The sum of a shifted sequence that vanishes at both ends. -/
theorem sum_range_shift {f : ℕ → K} (h0 : f 0 = 0) (hr : f r = 0) :
    ∑ z ∈ range r, f (z + 1) = ∑ z ∈ range r, f z := by
  have h := (sum_range_succ' f r).symm.trans (sum_range_succ f r)
  rwa [h0, hr, add_zero, add_zero] at h

/-- Racah's sum is empty when a lower parameter is above an upper one or at the level. -/
theorem racah_eq_zero (hr : 0 < r) (hr0 : qInt v (r : ℤ) = (0 : K))
    (h : T₁ ≤ Q₁ → T₁ ≤ Q₂ → T₁ ≤ Q₃ → T₂ ≤ Q₁ → T₂ ≤ Q₂ → T₂ ≤ Q₃ → T₃ ≤ Q₁ → T₃ ≤ Q₂ → T₃ ≤ Q₃ →
      T₄ ≤ Q₁ → T₄ ≤ Q₂ → T₄ ≤ Q₃ → T₁ + 2 ≤ r → T₂ + 2 ≤ r → T₃ + 2 ≤ r → T₄ + 2 ≤ r → False) :
    racah v r T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ = 0 := by
  refine sum_eq_zero fun z _ => ?_
  by_contra h0
  have hi {n : ℤ} (hn : ifac v n ≠ 0) : 0 ≤ n := not_lt.1 fun h => hn (ifac_of_neg v h)
  simp only [racahTerm, mul_ne_zero_iff] at h0
  obtain ⟨⟨⟨-, h1⟩, ⟨⟨h2, h3⟩, h4⟩, h5⟩, ⟨h6, h7⟩, h8⟩ := h0
  have hz : z + 1 < r := not_le.1 fun h => h1 (qFactorial_eq_zero_of_qInt_eq_zero hr hr0 h)
  have := hi h2; have := hi h3; have := hi h4; have := hi h5; have := hi h6; have := hi h7
  have := hi h8
  exact h (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- The `6j`-symbol is Racah's sum. -/
theorem sixJ_eq_racah {A : Kˣ} (hr : 0 < r) (hr0 : qInt (A ^ 2) (r : ℤ) = (0 : K))
    {i j k l m n : ℕ} (h₁ : 2 * T₁ = i + j + k) (h₂ : 2 * T₂ = i + m + n) (h₃ : 2 * T₃ = j + l + n)
    (h₄ : 2 * T₄ = k + l + m) (g₁ : 2 * Q₁ = i + j + l + m) (g₂ : 2 * Q₂ = i + k + l + n)
    (g₃ : 2 * Q₃ = j + k + m + n) :
    sixJ A i j k l m n = racah (A ^ 2) r T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ := by
  have e₁ : (((i + j + k) / 2 : ℕ) : ℤ) = T₁ := by omega
  have e₂ : (((i + m + n) / 2 : ℕ) : ℤ) = T₂ := by omega
  have e₃ : (((j + l + n) / 2 : ℕ) : ℤ) = T₃ := by omega
  have e₄ : (((k + l + m) / 2 : ℕ) : ℤ) = T₄ := by omega
  have f₁ : (((i + j + l + m) / 2 : ℕ) : ℤ) = Q₁ := by omega
  have f₂ : (((i + k + l + n) / 2 : ℕ) : ℤ) = Q₂ := by omega
  have f₃ : (((j + k + m + n) / 2 : ℕ) : ℤ) = Q₃ := by omega
  simp only [sixJ, racah, ← e₁, ← e₂, ← e₃, ← e₄, ← f₁, ← f₂, ← f₃]
  refine sum_congr_of_eq_on_inter (fun z _ hz => ?_) (fun z _ hz => ?_) fun z hz _ => ?_
  · rw [qFactorial_eq_zero_of_qInt_eq_zero hr hr0 (show r ≤ z + 1 by
      have := mt mem_range.2 hz; omega)]
    simp
  · by_contra h0
    have hi {n : ℤ} (hn : ifac (A ^ 2) n ≠ (0 : K)) : 0 ≤ n :=
      not_lt.1 fun h => hn (ifac_of_neg _ h)
    simp only [racahTerm, mul_ne_zero_iff] at h0
    obtain ⟨⟨-, ⟨⟨h2, h3⟩, h4⟩, h5⟩, ⟨h6, h7⟩, h8⟩ := h0
    have := hi h2; have := hi h3; have := hi h4; have := hi h5; have := hi h6; have := hi h7
    have := hi h8
    exact hz (mem_Icc.2 ⟨by simp only [max_le_iff]; omega, by simp only [le_min_iff]; omega⟩)
  · obtain ⟨h1, h2⟩ := mem_Icc.1 hz
    simp only [max_le_iff, le_min_iff] at h1 h2
    obtain ⟨⟨h1, h3⟩, h4, h5⟩ := h1
    obtain ⟨⟨h2, h6⟩, h7⟩ := h2
    simp only [racahTerm, ← Nat.cast_sub h1, ← Nat.cast_sub h2, ← Nat.cast_sub h3,
      ← Nat.cast_sub h4, ← Nat.cast_sub h5, ← Nat.cast_sub h6, ← Nat.cast_sub h7, ifac_natCast,
      div_eq_mul_inv, mul_inv]
    ring

/-- The relation for the neighbours with one parameter below moved up on each side. -/
theorem racah_add_add (hr : 0 < r) (hq : QIntNeZero (K := K) v r) (hr0 : qInt v (r : ℤ) = (0 : K))
    (hsum : T₁ + T₂ + T₃ + T₄ = Q₁ + Q₂ + Q₃) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (hT₃ : 0 ≤ T₃)
    (hT₄ : 0 ≤ T₄) (h₁ : Q₁ - T₁ + 2 ≤ r) (h₂ : Q₂ - T₁ + 2 ≤ r) (h₃ : Q₃ - T₁ + 2 ≤ r) :
    -(qInt v (T₁ + T₂ - Q₁ + 1) * qInt v (T₄ + 2)) * racah v r T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ =
      qInt v (Q₂ - T₃ + 1) * qInt v (Q₃ - T₃ + 1) *
          racah v r (T₁ + 1) (T₂ + 1) T₃ (T₄ + 1) (Q₁ + 1) (Q₂ + 1) (Q₃ + 1) -
        qInt v (Q₁ - T₁ + 1) * qInt v (Q₁ - T₂ + 1) *
          racah v r T₁ T₂ T₃ (T₄ + 1) (Q₁ + 1) Q₂ Q₃ := by
  have hF : ∀ n, r ≤ n → qFactorial v n = (0 : K) := fun n hn =>
    qFactorial_eq_zero_of_qInt_eq_zero hr hr0 hn
  let G : ℕ → K := fun z => -((-1) ^ z * qFactorial v (z + 1) *
    (ifac v (z - 1 - T₁) * ifac v (z - 1 - T₂) * ifac v (z - T₃) * ifac v (z - 1 - T₄)) *
    (ifac v (Q₁ + 1 - z) * ifac v (Q₂ - z) * ifac v (Q₃ - z)))
  have key : ∀ z ∈ range r,
      -(qInt v (T₁ + T₂ - Q₁ + 1) * qInt v (T₄ + 2)) * racahTerm v T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ z -
        qInt v (Q₂ - T₃ + 1) * qInt v (Q₃ - T₃ + 1) *
          racahTerm v (T₁ + 1) (T₂ + 1) T₃ (T₄ + 1) (Q₁ + 1) (Q₂ + 1) (Q₃ + 1) (z + 1) +
        qInt v (Q₁ - T₁ + 1) * qInt v (Q₁ - T₂ + 1) *
          racahTerm v T₁ T₂ T₃ (T₄ + 1) (Q₁ + 1) Q₂ Q₃ z = G (z + 1) - G z := by
    intro z hz
    have hz := mem_range.1 hz
    simp only [racahTerm, G]
    by_cases h : (z : ℤ) < T₁ ∨ z + 1 = r
    · rcases h with h | h
      · rw [ifac_of_neg v (show (z : ℤ) - T₁ < 0 by omega),
          ifac_of_neg v (show ((z + 1 : ℕ) : ℤ) - (T₁ + 1) < 0 by push_cast; omega),
          ifac_of_neg v (show ((z + 1 : ℕ) : ℤ) - 1 - T₁ < 0 by push_cast; omega),
          ifac_of_neg v (show (z : ℤ) - 1 - T₁ < 0 by omega)]
        ring
      · rw [hF (z + 1) h.ge, hF (z + 1 + 1) (by omega)]
        ring
    push Not at h
    obtain ⟨hzT, hzr⟩ := h
    have hzr' : z + 1 < r := by omega
    have p := prod_qInt_sub_prod_qInt v (a₁ := T₃ - 1) (a₂ := T₄) (a₃ := T₁) (a₄ := T₂)
      (b₁ := Q₁ + 1) (b₂ := -2) (b₃ := Q₂) (b₄ := Q₃) (R := K) (by linarith) z
    have R {n m : ℤ} (h : n + 1 = m) (hm : m < r) := ifac_eq_mul hq h hm
    push_cast
    rw [show (z : ℤ) + 1 - (T₁ + 1) = z - T₁ by ring, show (z : ℤ) + 1 - (T₂ + 1) = z - T₂ by ring,
      show (z : ℤ) + 1 - (T₄ + 1) = z - T₄ by ring, show (z : ℤ) + 1 - 1 - T₁ = z - T₁ by ring,
      show (z : ℤ) + 1 - 1 - T₂ = z - T₂ by ring, show (z : ℤ) + 1 - 1 - T₄ = z - T₄ by ring,
      show Q₁ + 1 - ((z : ℤ) + 1) = Q₁ - z by ring, show Q₂ + 1 - ((z : ℤ) + 1) = Q₂ - z by ring,
      show Q₃ + 1 - ((z : ℤ) + 1) = Q₃ - z by ring,
      R (n := z - T₃) (m := z + 1 - T₃) (by ring) (by omega),
      R (n := z - (T₄ + 1)) (m := z - T₄) (by ring) (by omega),
      R (n := z - 1 - T₁) (m := z - T₁) (by ring) (by omega),
      R (n := z - 1 - T₂) (m := z - T₂) (by ring) (by omega),
      R (n := z - 1 - T₄) (m := z - T₄) (by ring) (by omega),
      R (n := Q₁ - z) (m := Q₁ + 1 - z) (by ring) (by omega),
      R (n := Q₂ - (z + 1)) (m := Q₂ - z) (by ring) (by omega),
      R (n := Q₃ - (z + 1)) (m := Q₃ - z) (by ring) (by omega), qFactorial_succ v (z + 1)]
    rw [show (z : ℤ) - (T₃ - 1) = z + 1 - T₃ by ring,
      show (z : ℤ) - (Q₁ + 1) = -(Q₁ + 1 - z) by ring,
      show (z : ℤ) - -2 = z + 2 by ring, show (z : ℤ) - Q₂ = -(Q₂ - z) by ring,
      show (z : ℤ) - Q₃ = -(Q₃ - z) by ring, show Q₁ + 1 - T₁ = Q₁ - T₁ + 1 by ring,
      show Q₁ + 1 - T₂ = Q₁ - T₂ + 1 by ring, show T₃ - 1 - Q₂ = -(Q₂ - T₃ + 1) by ring,
      show T₃ - 1 - Q₃ = -(Q₃ - T₃ + 1) by ring, show T₄ - -2 = T₄ + 2 by ring,
      show T₃ - 1 + T₄ - Q₂ - Q₃ = -(T₁ + T₂ - Q₁ + 1) by linarith] at p
    simp only [qInt_neg] at p
    push_cast
    rw [show (z : ℤ) + 1 + 1 = z + 2 by ring]
    linear_combination -(-1) ^ z * qFactorial v (z + 1) * (ifac v (z - T₁) * ifac v (z - T₂) *
      ifac v (z + 1 - T₃) * ifac v (z - T₄)) *
      (ifac v (Q₁ + 1 - z) * ifac v (Q₂ - z) * ifac v (Q₃ - z)) * p
  have hG := sum_range_sub G r
  rw [← sum_congr rfl key, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_range_shift (f := racahTerm v (T₁ + 1) (T₂ + 1) T₃ (T₄ + 1) (Q₁ + 1) (Q₂ + 1) (Q₃ + 1))
      (by simp only [racahTerm]; rw [ifac_of_neg v (by push_cast; omega)]; ring)
      (by simp only [racahTerm]; rw [hF _ (Nat.le_succ r)]; ring)] at hG
  have g0 : G 0 = 0 := by simp only [G]; rw [ifac_of_neg v (by push_cast; omega)]; ring
  have gr : G r = 0 := by simp only [G]; rw [hF _ (Nat.le_succ r)]; ring
  rw [g0, gr] at hG
  simp only [racah]
  linear_combination hG

/-- The relation for the neighbours with one parameter moved up and another one moved down. -/
theorem racah_add_sub (hr : 0 < r) (hq : QIntNeZero (K := K) v r) (hr0 : qInt v (r : ℤ) = (0 : K))
    (hsum : T₁ + T₂ + T₃ + T₄ = Q₁ + Q₂ + Q₃) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (hT₃ : 0 ≤ T₃)
    (hT₄ : 0 ≤ T₄) (h₁ : Q₁ - T₁ + 2 ≤ r) (h₂ : Q₂ - T₁ + 2 ≤ r) (h₃ : Q₃ - T₁ + 2 ≤ r) :
    qInt v (T₁ + T₂ - Q₁ + 1) * qInt v (Q₃ - T₁) * racah v r T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ =
      qInt v (Q₂ - T₃ + 1) * qInt v (Q₂ - T₄ + 1) *
          racah v r (T₁ + 1) T₂ T₃ T₄ Q₁ (Q₂ + 1) Q₃ +
        qInt v (Q₁ - T₂ + 1) * qInt v (T₂ + 1) *
          racah v r T₁ (T₂ - 1) T₃ T₄ Q₁ Q₂ (Q₃ - 1) := by
  have hF : ∀ n, r ≤ n → qFactorial v n = (0 : K) := fun n hn =>
    qFactorial_eq_zero_of_qInt_eq_zero hr hr0 hn
  let G : ℕ → K := fun z => -((-1) ^ z * qFactorial v (z + 1) *
    (ifac v (z - 1 - T₁) * ifac v (z - T₂) * ifac v (z - 1 - T₃) * ifac v (z - 1 - T₄)) *
    (ifac v (Q₁ - z) * ifac v (Q₂ + 1 - z) * ifac v (Q₃ - z)))
  have key : ∀ z ∈ range r,
      -(qInt v (T₁ + T₂ - Q₁ + 1) * qInt v (Q₃ - T₁)) * racahTerm v T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ z +
        qInt v (Q₂ - T₃ + 1) * qInt v (Q₂ - T₄ + 1) *
          racahTerm v (T₁ + 1) T₂ T₃ T₄ Q₁ (Q₂ + 1) Q₃ z +
        qInt v (Q₁ - T₂ + 1) * qInt v (T₂ + 1) *
          racahTerm v T₁ (T₂ - 1) T₃ T₄ Q₁ Q₂ (Q₃ - 1) z = G (z + 1) - G z := by
    intro z hz
    have hz := mem_range.1 hz
    simp only [racahTerm, G]
    by_cases h : (z : ℤ) < T₁ ∨ z + 1 = r
    · rcases h with h | h
      · rw [ifac_of_neg v (show (z : ℤ) - T₁ < 0 by omega),
          ifac_of_neg v (show (z : ℤ) - (T₁ + 1) < 0 by omega),
          ifac_of_neg v (show ((z + 1 : ℕ) : ℤ) - 1 - T₁ < 0 by push_cast; omega),
          ifac_of_neg v (show (z : ℤ) - 1 - T₁ < 0 by omega)]
        ring
      · rw [hF (z + 1) h.ge, hF (z + 1 + 1) (by omega)]
        ring
    push Not at h
    obtain ⟨hzT, hzr⟩ := h
    have hzr' : z + 1 < r := by omega
    have p := prod_qInt_sub_prod_qInt v (a₁ := T₂ - 1) (a₂ := T₁) (a₃ := T₃) (a₄ := T₄)
      (b₁ := Q₂ + 1) (b₂ := Q₃) (b₃ := -2) (b₄ := Q₁) (R := K) (by linarith) z
    have R {n m : ℤ} (h : n + 1 = m) (hm : m < r) := ifac_eq_mul hq h hm
    push_cast
    rw [show (z : ℤ) + 1 - 1 - T₁ = z - T₁ by ring, show (z : ℤ) + 1 - 1 - T₃ = z - T₃ by ring,
      show (z : ℤ) + 1 - 1 - T₄ = z - T₄ by ring, show (z : ℤ) - (T₂ - 1) = z + 1 - T₂ by ring,
      show Q₂ + 1 - ((z : ℤ) + 1) = Q₂ - z by ring, show Q₃ - 1 - (z : ℤ) = Q₃ - (z + 1) by ring,
      R (n := z - T₂) (m := z + 1 - T₂) (by ring) (by omega),
      R (n := z - (T₁ + 1)) (m := z - T₁) (by ring) (by omega),
      R (n := z - 1 - T₁) (m := z - T₁) (by ring) (by omega),
      R (n := z - 1 - T₃) (m := z - T₃) (by ring) (by omega),
      R (n := z - 1 - T₄) (m := z - T₄) (by ring) (by omega),
      R (n := Q₂ - z) (m := Q₂ + 1 - z) (by ring) (by omega),
      R (n := Q₁ - (z + 1)) (m := Q₁ - z) (by ring) (by omega),
      R (n := Q₃ - (z + 1)) (m := Q₃ - z) (by ring) (by omega), qFactorial_succ v (z + 1)]
    rw [show (z : ℤ) - (T₂ - 1) = z + 1 - T₂ by ring,
      show (z : ℤ) - (Q₂ + 1) = -(Q₂ + 1 - z) by ring,
      show (z : ℤ) - -2 = z + 2 by ring, show (z : ℤ) - Q₁ = -(Q₁ - z) by ring,
      show (z : ℤ) - Q₃ = -(Q₃ - z) by ring, show Q₂ + 1 - T₃ = Q₂ - T₃ + 1 by ring,
      show Q₂ + 1 - T₄ = Q₂ - T₄ + 1 by ring, show T₂ - 1 - Q₁ = -(Q₁ - T₂ + 1) by ring,
      show T₂ - 1 - -2 = T₂ + 1 by ring, show T₁ - Q₃ = -(Q₃ - T₁) by ring,
      show T₂ - 1 + T₁ - -2 - Q₁ = T₁ + T₂ - Q₁ + 1 by ring] at p
    simp only [qInt_neg] at p
    push_cast
    rw [show (z : ℤ) + 1 + 1 = z + 2 by ring]
    linear_combination -(-1) ^ z * qFactorial v (z + 1) * (ifac v (z - T₁) * ifac v (z + 1 - T₂) *
      ifac v (z - T₃) * ifac v (z - T₄)) *
      (ifac v (Q₁ - z) * ifac v (Q₂ + 1 - z) * ifac v (Q₃ - z)) * p
  have hG := sum_range_sub G r
  rw [← sum_congr rfl key, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hG
  have g0 : G 0 = 0 := by simp only [G]; rw [ifac_of_neg v (by push_cast; omega)]; ring
  have gr : G r = 0 := by simp only [G]; rw [hF _ (Nat.le_succ r)]; ring
  rw [g0, gr] at hG
  simp only [racah]
  linear_combination -hG

/-- The relation for the neighbours with parameters moved down. -/
theorem racah_sub_sub (hr : 0 < r) (hq : QIntNeZero (K := K) v r) (hr0 : qInt v (r : ℤ) = (0 : K))
    (hsum : T₁ + T₂ + T₃ + T₄ = Q₁ + Q₂ + Q₃) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (hT₃ : 0 ≤ T₃)
    (hT₄ : 1 ≤ T₄) (h₁ : Q₁ - T₁ + 2 ≤ r) (h₂ : Q₂ - T₁ + 2 ≤ r) (h₃ : Q₃ - T₁ + 2 ≤ r) :
    qInt v (T₁ + T₂ - Q₁ + 1) * qInt v (Q₁ - T₃) * racah v r T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ =
      qInt v (Q₂ - T₄ + 1) * qInt v (Q₃ - T₄ + 1) *
          racah v r T₁ T₂ T₃ (T₄ - 1) (Q₁ - 1) Q₂ Q₃ -
        qInt v (T₁ + 1) * qInt v (T₂ + 1) *
          racah v r (T₁ - 1) (T₂ - 1) T₃ (T₄ - 1) (Q₁ - 1) (Q₂ - 1) (Q₃ - 1) := by
  have hF : ∀ n, r ≤ n → qFactorial v n = (0 : K) := fun n hn =>
    qFactorial_eq_zero_of_qInt_eq_zero hr hr0 hn
  let G : ℕ → K := fun z => -((-1) ^ z * qFactorial v z *
    (ifac v (z - 1 - T₁) * ifac v (z - 1 - T₂) * ifac v (z - 1 - T₃) * ifac v (z - T₄)) *
    (ifac v (Q₁ - z) * ifac v (Q₂ - z) * ifac v (Q₃ - z)))
  let f : ℕ → K := fun z => -((-1) ^ z * qFactorial v z *
    (ifac v (z - T₁) * ifac v (z - T₂) * ifac v (z - 1 - T₃) * ifac v (z - T₄)) *
    (ifac v (Q₁ - z) * ifac v (Q₂ - z) * ifac v (Q₃ - z)))
  have hf : racah v r (T₁ - 1) (T₂ - 1) T₃ (T₄ - 1) (Q₁ - 1) (Q₂ - 1) (Q₃ - 1) =
      ∑ z ∈ range r, f z := by
    rw [← sum_range_shift (f := f)]
    · refine sum_congr rfl fun z _ => ?_
      simp only [racahTerm, f]
      push_cast
      rw [show (z : ℤ) - (T₁ - 1) = z + 1 - T₁ by ring,
        show (z : ℤ) - (T₂ - 1) = z + 1 - T₂ by ring,
        show (z : ℤ) - (T₄ - 1) = z + 1 - T₄ by ring, show (z : ℤ) + 1 - 1 - T₃ = z - T₃ by ring,
        show Q₁ - 1 - (z : ℤ) = Q₁ - (z + 1) by ring, show Q₂ - 1 - (z : ℤ) = Q₂ - (z + 1) by ring,
        show Q₃ - 1 - (z : ℤ) = Q₃ - (z + 1) by ring]
      ring
    · simp only [f]
      rw [ifac_of_neg v (show ((0 : ℕ) : ℤ) - 1 - T₃ < 0 by push_cast; omega)]
      ring
    · simp only [f]
      rw [hF r le_rfl]
      ring
  have key : ∀ z ∈ range r,
      -(qInt v (T₁ + T₂ - Q₁ + 1) * qInt v (Q₁ - T₃)) * racahTerm v T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ z +
        qInt v (Q₂ - T₄ + 1) * qInt v (Q₃ - T₄ + 1) *
          racahTerm v T₁ T₂ T₃ (T₄ - 1) (Q₁ - 1) Q₂ Q₃ z -
        qInt v (T₁ + 1) * qInt v (T₂ + 1) * f z = G (z + 1) - G z := by
    intro z hz
    have hz := mem_range.1 hz
    simp only [racahTerm, G, f]
    by_cases hzT : (z : ℤ) < T₁
    · rw [ifac_of_neg v (show (z : ℤ) - T₁ < 0 by omega),
        ifac_of_neg v (show ((z + 1 : ℕ) : ℤ) - 1 - T₁ < 0 by push_cast; omega),
        ifac_of_neg v (show (z : ℤ) - 1 - T₁ < 0 by omega)]
      ring
    have p := prod_qInt_sub_prod_qInt v (a₁ := T₄ - 1) (a₂ := T₃) (a₃ := T₁) (a₄ := T₂)
      (b₁ := -1) (b₂ := Q₁) (b₃ := Q₂) (b₄ := Q₃) (R := K) (by linarith) z
    have R {n m : ℤ} (h : n + 1 = m) (hm : m < r) := ifac_eq_mul hq h hm
    push_cast
    rw [show (z : ℤ) + 1 - 1 - T₁ = z - T₁ by ring, show (z : ℤ) + 1 - 1 - T₂ = z - T₂ by ring,
      show (z : ℤ) + 1 - 1 - T₃ = z - T₃ by ring, show (z : ℤ) - (T₄ - 1) = z + 1 - T₄ by ring,
      show Q₁ - 1 - (z : ℤ) = Q₁ - (z + 1) by ring,
      R (n := z - T₄) (m := z + 1 - T₄) (by ring) (by omega),
      R (n := z - 1 - T₁) (m := z - T₁) (by ring) (by omega),
      R (n := z - 1 - T₂) (m := z - T₂) (by ring) (by omega),
      R (n := z - 1 - T₃) (m := z - T₃) (by ring) (by omega),
      R (n := Q₁ - (z + 1)) (m := Q₁ - z) (by ring) (by omega),
      R (n := Q₂ - (z + 1)) (m := Q₂ - z) (by ring) (by omega),
      R (n := Q₃ - (z + 1)) (m := Q₃ - z) (by ring) (by omega), qFactorial_succ v z]
    rw [show (z : ℤ) - (T₄ - 1) = z + 1 - T₄ by ring, show (z : ℤ) - -1 = z + 1 by ring,
      show (z : ℤ) - Q₁ = -(Q₁ - z) by ring, show (z : ℤ) - Q₂ = -(Q₂ - z) by ring,
      show (z : ℤ) - Q₃ = -(Q₃ - z) by ring, show -1 - T₁ = -(T₁ + 1) by ring,
      show -1 - T₂ = -(T₂ + 1) by ring, show T₄ - 1 - Q₂ = -(Q₂ - T₄ + 1) by ring,
      show T₄ - 1 - Q₃ = -(Q₃ - T₄ + 1) by ring, show T₃ - Q₁ = -(Q₁ - T₃) by ring,
      show T₄ - 1 + T₃ - Q₂ - Q₃ = -(T₁ + T₂ - Q₁ + 1) by linarith] at p
    simp only [qInt_neg] at p
    linear_combination -(-1) ^ z * qFactorial v z * (ifac v (z - T₁) * ifac v (z - T₂) *
      ifac v (z - T₃) * ifac v (z + 1 - T₄)) *
      (ifac v (Q₁ - z) * ifac v (Q₂ - z) * ifac v (Q₃ - z)) * p
  have hG := sum_range_sub G r
  rw [← sum_congr rfl key, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← hf] at hG
  have g0 : G 0 = 0 := by simp only [G]; rw [ifac_of_neg v (by push_cast; omega)]; ring
  have gr : G r = 0 := by simp only [G]; rw [hF _ le_rfl]; ring
  rw [g0, gr] at hG
  simp only [racah] at hG ⊢
  linear_combination -hG

end Checks.TuraevViroMoves
