import Canon.Lemmas.ComplementaryLemmas.FormalGroup.LocalData
import Canon.RingTheory.FormalGroup.Universal

/-!
# The coefficients `d(q₁, …, q_t)` of Hazewinkel's universal logarithm

The `p`-adic denominators of `d(q₁, …, q_t)` (11.2.1): they are bounded by the length of the initial
run of powers of `p`. For a power `q₁` of `p`, the difference `d(q₁, …, q_t) - p⁻¹ d(q₂, …, q_t)` is
`p`-integral; for every other `q₁`, `d(q₁, …, q_t)` itself is. The decompositions `n = q₁ ⋯ q_t d`
over which the coefficients of the logarithm are summed are finite in number.
-/

noncomputable section

open Finset

namespace ComplementaryLemmas.FunctionalEquation

open MvFormalGroup

variable {p : ℕ}

/-- The length of the initial run of powers of `p`. -/
def runLength (p : ℕ) (l : List ℕ) : ℕ := (l.takeWhile fun x ↦ x.minFac = p).length

/-- The run of `q :: l` if `q` is a power of `p`. -/
theorem runLength_cons_of_eq {q : ℕ} (h : q.minFac = p) (l : List ℕ) :
    runLength p (q :: l) = runLength p l + 1 := by
  simp [runLength, h]

/-- The run of `q :: l` if `q` is no power of `p`. -/
theorem runLength_cons_of_ne {q : ℕ} (h : q.minFac ≠ p) (l : List ℕ) :
    runLength p (q :: l) = 0 := by
  simp [runLength, h]

/-- A congruence modulo `p ^ r` between integers, in `ℤ_(p)`. -/
theorem exists_eq_pow_mul_of_modEq {a b : ℤ} {r : ℕ} (h : a ≡ b [ZMOD (p : ℤ) ^ r]) :
    ∃ t : ℤ, (a : ℚ) - b = (p : ℚ) ^ r * t := by
  obtain ⟨t, ht⟩ := h.symm.dvd
  exact ⟨t, by exact_mod_cast ht⟩

variable [Fact p.Prime] (χ : HazewinkelChoice)

/-- The denominator of `d(q₁, …, q_t)` at `p` divides `p ^ r`, `r` the length of the initial run of
powers of `p`. -/
theorem pow_runLength_mul_seqCoeff_mem (l : List ℕ) (hl : ∀ x ∈ l, IsPrimePow x) :
    (p : ℚ) ^ runLength p l * χ.seqCoeff l ∈ localInt p := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  induction l with
  | nil => simp [runLength, HazewinkelChoice.seqCoeff, one_mem]
  | cons q l ih =>
    have ih' := ih fun x hx ↦ hl x (List.mem_cons_of_mem q hx)
    rw [HazewinkelChoice.seqCoeff]
    by_cases hq : q.minFac = p
    · rw [runLength_cons_of_eq hq, hq]
      have : (p : ℚ) ^ (runLength p l + 1) * ((χ.n (q :: l) : ℚ) / p * χ.seqCoeff l) =
          χ.n (q :: l) * ((p : ℚ) ^ runLength p l * χ.seqCoeff l) := by
        rw [pow_succ]
        field_simp
      rw [this]
      exact mul_mem (intCast_mem_localInt _) ih'
    · rw [runLength_cons_of_ne hq, pow_zero, one_mul]
      have hqp : ((q.minFac : ℤ) : ℚ)⁻¹ ∈ localInt p := by
        refine inv_intCast_mem_localInt fun h ↦ hq ?_
        have hprime : q.minFac.Prime :=
          Nat.minFac_prime (hl q List.mem_cons_self).one_lt.ne'
        exact ((Nat.prime_dvd_prime_iff_eq hp hprime).1 (Int.natCast_dvd_natCast.1 h)).symm
      obtain ⟨t, ht⟩ : ∃ t : ℤ, (χ.n (q :: l) : ℚ) = (p : ℚ) ^ runLength p l * t := by
        rcases l with _ | ⟨q₂, l⟩
        · exact ⟨χ.n [q], by simp [runLength]⟩
        by_cases hq₂ : q₂.minFac = p
        · have := χ.modEq_zero q q₂ l hl (by rw [hq₂]; exact hq)
          rw [hq₂] at this
          obtain ⟨t, ht⟩ := exists_eq_pow_mul_of_modEq this
          exact ⟨t, by rw [Int.cast_zero, sub_zero] at ht; exact ht⟩
        · exact ⟨χ.n (q :: q₂ :: l), by rw [runLength_cons_of_ne hq₂, pow_zero, one_mul]⟩
      have : (χ.n (q :: l) : ℚ) / q.minFac * χ.seqCoeff l =
          t * ((q.minFac : ℤ) : ℚ)⁻¹ * ((p : ℚ) ^ runLength p l * χ.seqCoeff l) := by
        rw [ht, Int.cast_natCast]
        ring
      rw [this]
      exact mul_mem (mul_mem (intCast_mem_localInt _) hqp) ih'

/-- `d(q₁, …, q_t)` is `p`-integral if `q₁` is no power of `p`. -/
theorem seqCoeff_cons_mem {q : ℕ} {l : List ℕ} (hl : ∀ x ∈ q :: l, IsPrimePow x)
    (hq : q.minFac ≠ p) : χ.seqCoeff (q :: l) ∈ localInt p := by
  have := pow_runLength_mul_seqCoeff_mem (p := p) χ (q :: l) hl
  rwa [runLength_cons_of_ne hq, pow_zero, one_mul] at this

/-- `d(q₁, …, q_t) - p⁻¹ d(q₂, …, q_t)` is `p`-integral if `q₁` is a power of `p`. -/
theorem seqCoeff_cons_sub_mem {q : ℕ} {l : List ℕ} (hl : ∀ x ∈ q :: l, IsPrimePow x)
    (hq : q.minFac = p) : χ.seqCoeff (q :: l) - (p : ℚ)⁻¹ * χ.seqCoeff l ∈ localInt p := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 := χ.modEq_one q l hl
  rw [hq] at h1
  obtain ⟨t, ht⟩ := exists_eq_pow_mul_of_modEq h1
  change _ = (p : ℚ) ^ runLength p (q :: l) * t at ht
  rw [runLength_cons_of_eq hq, Int.cast_one] at ht
  have : χ.seqCoeff (q :: l) - (p : ℚ)⁻¹ * χ.seqCoeff l =
      t * ((p : ℚ) ^ runLength p l * χ.seqCoeff l) := by
    rw [HazewinkelChoice.seqCoeff, hq, ← sub_eq_zero]
    field_simp
    linear_combination χ.seqCoeff l * ht
  rw [this]
  exact mul_mem (intCast_mem_localInt _)
    (pow_runLength_mul_seqCoeff_mem χ l fun x hx ↦ hl x (List.mem_cons_of_mem q hx))

end ComplementaryLemmas.FunctionalEquation
