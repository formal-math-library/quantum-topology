/-
The polynomial of a sequence with a cyclic expansion.
-/
import Canon.Lemmas.CyclicExpansion.LinkPolynomial

/-!
# The polynomial of a cyclic expansion belongs to the sequence

A sequence may have many cyclic expansions, with different maps `f_α`.  All of them have the same
polynomial, so `CyclicExpansion.polynomial` does not depend on the expansion that is taken.

## Main results

* `CyclicExpansion.HasCyclicExpansion.polynomial_eq_iff`: the polynomial is that of every expansion.
-/

namespace CyclicExpansion

open Polynomial

/-- **The polynomial of a sequence with a cyclic expansion** is the only Laurent polynomial with
which the sequence has one. -/
theorem HasCyclicExpansion.polynomial_eq_iff {x : (p : ℕ) → AdjoinRoot (cyclotomic (2 * p) ℚ)}
    (h : HasCyclicExpansion x) {P : LaurentPolynomial ℤ} :
    polynomial x = P ↔ HasCyclicExpansionWith x P := by
  have hx : HasCyclicExpansionWith x (polynomial x) := by
    rw [polynomial, dif_pos h]
    exact h.choose_spec
  exact ⟨fun hP => hP ▸ hx, fun hP => hx.eq_of_forall_eq hP fun _ _ => rfl⟩

end CyclicExpansion
