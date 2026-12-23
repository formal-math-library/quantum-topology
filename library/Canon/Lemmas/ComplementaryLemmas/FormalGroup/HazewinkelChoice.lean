import Canon.RingTheory.FormalGroup.Universal
import Mathlib.FieldTheory.Finite.Basic

/-!
# Hazewinkel's integers `n(q₁, …, q_t)`

The congruences (11.1.1) for the integers `n(q₁, …, q_t)` have a solution: `1`, except that for
`p₁ ≠ p₂` it is the power of `p₂` with exponent `p₁ - 1` times the length of the run of `p₂`.
-/

noncomputable section

namespace ComplementaryLemmas

open MvFormalGroup

/-- A solution of the congruences (11.1.1). -/
def solutionN : List ℕ → ℤ
  | q₁ :: q₂ :: l => if q₁.minFac = q₂.minFac then 1 else
      (q₂.minFac : ℤ) ^
        ((q₁.minFac - 1) * ((q₂ :: l).takeWhile fun x ↦ x.minFac = q₂.minFac).length)
  | _ => 1

/-- Hazewinkel's integers `n(q₁, …, q_t)` exist, by Fermat's little theorem. -/
theorem nonempty_hazewinkelChoice : Nonempty HazewinkelChoice := ⟨{
  n := solutionN
  n_singleton := fun _ _ ↦ rfl
  modEq_one := fun q l hl ↦ by
    have hp : q.minFac.Prime := Nat.minFac_prime (hl q (List.mem_cons_self ..)).one_lt.ne'
    cases l with
    | nil => exact Int.ModEq.refl _
    | cons q₂ l =>
      have hp₂ : q₂.minFac.Prime := Nat.minFac_prime (hl q₂ (by simp)).one_lt.ne'
      by_cases h : q.minFac = q₂.minFac
      · simp only [solutionN, if_pos h]
        exact Int.ModEq.refl _
      · have ht : ((q :: q₂ :: l).takeWhile fun x ↦ x.minFac = q.minFac).length = 1 := by
          simp [Ne.symm h]
        simp only [solutionN, if_neg h]
        rw [ht, pow_one, pow_mul]
        have hc : IsCoprime (q₂.minFac : ℤ) q.minFac :=
          Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp₂ hp).2 (Ne.symm h))
        simpa only [one_pow] using (Int.ModEq.pow_card_sub_one_eq_one hp hc).pow _
  modEq_zero := fun q₁ q₂ l hl hne ↦ by
    have hp : q₁.minFac.Prime := Nat.minFac_prime (hl q₁ (List.mem_cons_self ..)).one_lt.ne'
    simp only [solutionN, if_neg hne]
    exact Int.modEq_zero_iff_dvd.2
      (pow_dvd_pow _ (Nat.le_mul_of_pos_left _ (by have := hp.two_le; omega))) }⟩

end ComplementaryLemmas
