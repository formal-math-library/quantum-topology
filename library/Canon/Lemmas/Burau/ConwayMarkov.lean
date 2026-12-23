import Canon.Lemmas.Burau.Conway
import Canon.Lemmas.Burau.Markov

/-!
# The Alexander and Conway polynomials of closed braids are Markov functions

The Alexander polynomial `Burau.alexander` and the Conway polynomial `Burau.conwayPolynomial`
of the closure of a braid do not change when the braid is conjugated or stabilised, positively
or negatively.  With the skein relation `Burau.conwayPolynomial_mul_σ_mul_sub` and the value
`Burau.conwayPolynomial_one_strand` this makes the Conway polynomial the Markov function with
Conway's skein relation.

* `Burau.alexander_mul_mul_inv`, `Burau.alexander_stab`, `Burau.alexander_stab_inv`:
  invariance of the Alexander polynomial.
* `Burau.conwayPolynomial_mul_mul_inv`, `Burau.conwayPolynomial_stab`,
  `Burau.conwayPolynomial_stab_inv`: invariance of the Conway polynomial.
-/

open LaurentPolynomial

namespace Burau

variable {m n : ℕ}

/-- The Alexander polynomial of a closed braid is invariant under conjugation of the braid. -/
theorem alexander_mul_mul_inv (α β : Braid.BraidGroup m) :
    alexander (α * β * α⁻¹) = alexander β := by
  rw [alexander_eq, alexander_eq, alex_conj, Braid.BraidGroup.exponentSum_conj]

/-- A positive stabilisation does not change the Alexander polynomial of a closed braid. -/
theorem alexander_stab (γ : Braid.BraidGroup (n + 1)) :
    alexander (Braid.BraidGroup.inclSucc (n + 1) γ *
      Braid.BraidGroup.σ (n := n + 2) (Fin.last n)) = alexander γ := by
  rw [alexander_eq, alexander_eq, alex_inclSucc_mul_σ,
    Braid.BraidGroup.toAdd_exponentSum_inclSucc_mul_σ]
  have h : (((n + 2 - 1 : ℕ) : ℤ) -
      (Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1) γ) + 1)) =
      ((n + 1 - 1 : ℕ) : ℤ) - Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1) γ) := by
    push_cast [Nat.add_sub_cancel]
    ring
  rw [h]

/-- A negative stabilisation does not change the Alexander polynomial of a closed braid. -/
theorem alexander_stab_inv (γ : Braid.BraidGroup (n + 1)) :
    alexander (Braid.BraidGroup.inclSucc (n + 1) γ *
      (Braid.BraidGroup.σ (n := n + 2) (Fin.last n))⁻¹) = alexander γ := by
  rw [alexander_eq, alexander_eq, alex_inclSucc_mul_σ_inv,
    Braid.BraidGroup.toAdd_exponentSum_inclSucc_mul_σ_inv, tUnit_inv_val, inv_one, Units.val_one,
    mul_one]
  have h : (((n + 2 - 1 : ℕ) : ℤ) -
      (Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1) γ) - 1)) / 2 =
      (((n + 1 - 1 : ℕ) : ℤ) -
        Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1) γ)) / 2 + 1 := by
    push_cast [Nat.add_sub_cancel]
    omega
  rw [h, T_add, mul_assoc, ← mul_assoc (T 1), ← T_add]
  simp

/-- The Conway polynomial of a closed braid is invariant under conjugation of the braid. -/
theorem conwayPolynomial_mul_mul_inv [NeZero m] (α β : Braid.BraidGroup m) :
    conwayPolynomial (α * β * α⁻¹) = conwayPolynomial β := by
  apply conwayPolynomial_eq_of_aeval
  rw [aeval_conwayPolynomial, alexander_mul_mul_inv, Braid.BraidGroup.exponentSum_conj]

/-- A positive stabilisation does not change the Conway polynomial of a closed braid. -/
theorem conwayPolynomial_stab (γ : Braid.BraidGroup (n + 1)) :
    conwayPolynomial (Braid.BraidGroup.inclSucc (n + 1) γ *
      Braid.BraidGroup.σ (n := n + 2) (Fin.last n)) = conwayPolynomial γ := by
  apply conwayPolynomial_eq_of_aeval
  rw [aeval_conwayPolynomial, alexander_stab,
    Braid.BraidGroup.toAdd_exponentSum_inclSucc_mul_σ]
  have h : (((n + 2 - 1 : ℕ) : ℤ) -
      (Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1) γ) + 1)) =
      ((n + 1 - 1 : ℕ) : ℤ) - Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1) γ) := by
    push_cast [Nat.add_sub_cancel]
    ring
  rw [h]

/-- A negative stabilisation does not change the Conway polynomial of a closed braid. -/
theorem conwayPolynomial_stab_inv (γ : Braid.BraidGroup (n + 1)) :
    conwayPolynomial (Braid.BraidGroup.inclSucc (n + 1) γ *
      (Braid.BraidGroup.σ (n := n + 2) (Fin.last n))⁻¹) = conwayPolynomial γ := by
  apply conwayPolynomial_eq_of_aeval
  rw [aeval_conwayPolynomial, alexander_stab_inv,
    Braid.BraidGroup.toAdd_exponentSum_inclSucc_mul_σ_inv]
  have h : Even (((n + 2 - 1 : ℕ) : ℤ) -
      (Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1) γ) - 1)) ↔
      Even (((n + 1 - 1 : ℕ) : ℤ) -
        Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1) γ)) := by
    push_cast [Nat.add_sub_cancel]
    rw [show (n : ℤ) + 1 - (Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1) γ) - 1) =
      (n : ℤ) - Multiplicative.toAdd (Braid.BraidGroup.exponentSum (n + 1) γ) + 2 by ring]
    rw [Int.even_add]
    simp
  simp only [h]

end Burau
