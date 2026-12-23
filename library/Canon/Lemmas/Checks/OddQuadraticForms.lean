/-
Quadratic forms on groups of odd order.
-/
import Canon.Algebra.QuadraticForm.MulQuadraticForms
import Mathlib.GroupTheory.OrderOfElement

/-!
# Quadratic forms on groups of odd order

Every quadratic form on a finite abelian group of odd order is the diagonal of a bicharacter. In
general this fails, as for the form with the value `i` on the group with two elements.

See more: Etingof–Gelaki–Nikshych–Ostrik, *Tensor categories*, 8.4.

## Main results

* `Checks.OddQuadraticForms.exists_bicharacter`.
-/

namespace Checks.OddQuadraticForms

variable {A M : Type*} [CommGroup A] [CommGroup M] {q : A → M}

/-- The bicharacter of a quadratic form. -/
def bicharacter (hq : q ∈ mulQuadraticForms A M) : A →* A →* M :=
  MonoidHom.mk' (fun a => MonoidHom.mk' (fun d => q (a * d) / (q a * q d)) fun b d => by
    have h := hq.2 b d a
    simpa only [mul_comm _ a, mul_comm _ (q a)] using h) fun a b =>
      MonoidHom.ext fun d => hq.2 a b d

/-- The square of a value is the value of the bicharacter at equal arguments. -/
theorem bicharacter_self (hq : q ∈ mulQuadraticForms A M) (a : A) :
    bicharacter hq a a = q a ^ 2 := by
  have h1 : q 1 = 1 := by
    have h : bicharacter hq 1 1 = q (1 * 1) / (q 1 * q 1) := rfl
    simpa using h
  have h : bicharacter hq a a⁻¹ = q (a * a⁻¹) / (q a * q a⁻¹) := rfl
  rw [map_inv, mul_inv_cancel, h1, hq.1, one_div, inv_inj] at h
  rw [h, sq]

/-- **Every quadratic form on a finite abelian group of odd order is the diagonal of a
bicharacter.** -/
theorem exists_bicharacter (hA : Odd (Nat.card A)) (hq : q ∈ mulQuadraticForms A M) :
    ∃ B : A →* A →* M, ∀ a, B a a = q a := by
  obtain ⟨k, hk⟩ := hA
  refine ⟨(((bicharacter hq).comp (powMonoidHom (k + 1))).compl₂ (powMonoidHom (k + 1))) ^ 2,
    fun a => ?_⟩
  have h : bicharacter hq (a ^ (k + 1)) (a ^ (k + 1)) =
    q (a ^ (k + 1) * a ^ (k + 1)) / (q (a ^ (k + 1)) * q (a ^ (k + 1))) := rfl
  have ha : a ^ (k + 1) * a ^ (k + 1) = a := by
    rw [← pow_add, show k + 1 + (k + 1) = Nat.card A + 1 by omega, pow_succ, pow_card_eq_one',
      one_mul]
  rw [ha, eq_div_iff_mul_eq', ← sq, ← bicharacter_self hq] at h
  exact (sq _).trans h

end Checks.OddQuadraticForms
