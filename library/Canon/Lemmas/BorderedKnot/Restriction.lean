/-
Restricting complexes over `F[v]` to `F[v ^ 2]`.
-/
import Canon.Lemmas.BorderedKnot.TerminalLaws
import Mathlib.Tactic.LinearCombination

/-!
# Restriction to the square of the variable

A complex over `F[v]`, `v` of Alexander degree one half, whose basis has integral Alexander
gradings has only even powers of `v` in its differential, so it is the complex over `F[v]` of one
over `F[v ^ 2]`, in one way only, and that one has a variable of Alexander degree one.

## Main results

* `BorderedKnot.BigradedVComplex.coeff_even_of_integral`: only even powers occur.
* `BorderedKnot.BigradedVComplex.restrictToSquare_of_integral`: the restricted complex.
-/

namespace BorderedKnot.BigradedVComplex

open Polynomial

variable {C : BigradedVComplex (1 / 2)}

/-- With integral Alexander gradings on the basis only even powers of `v` occur. -/
theorem coeff_even_of_integral (hC : C.IsComplex)
    (hint : ∀ g, ∃ z : ℤ, C.alexander g = (z : ℚ)) (g h : C.Gen) (n : ℕ)
    (hn : (C.coefficient g h).coeff n ≠ 0) : Even n := by
  obtain ⟨-, hA⟩ := hC.2 g h n hn
  obtain ⟨a, ha⟩ := hint g
  obtain ⟨b, hb⟩ := hint h
  rw [ha, hb] at hA
  have e : ((n : ℤ) : ℚ) = ((2 * (a - b) : ℤ) : ℚ) := by
    push_cast
    linear_combination 2 * hA
  have e' : (n : ℤ) = 2 * (a - b) := Int.cast_injective e
  exact (Int.even_coe_nat _).1 ⟨a - b, by rw [e']; ring⟩

/-- **A complex over `F[v]` with integral Alexander gradings restricts to `F[v ^ 2]`**: the
restriction is a complex with the same basis and gradings, reading its matrix at `v ^ 2` gives
the matrix over `F[v]` back, and no other matrix does. -/
theorem restrictToSquare_of_integral (hC : C.IsComplex)
    (hint : ∀ g, ∃ z : ℤ, C.alexander g = (z : ℚ)) :
    C.restrictToSquare.IsComplex ∧
      (∀ g h, expand (ZMod 2) 2 (C.restrictToSquare.coefficient g h) = C.coefficient g h) ∧
      ∀ (M : C.Gen → C.Gen → Polynomial (ZMod 2)),
        (∀ g h, expand (ZMod 2) 2 (M g h) = C.coefficient g h) →
          M = C.restrictToSquare.coefficient := by
  have he := coeff_even_of_integral hC hint
  refine ⟨restrictToSquare_isComplex hC he, fun g h => expand_contract_of_even (he g h),
    fun M hM => funext fun g => funext fun h => ?_⟩
  refine Polynomial.expand_injective (R := ZMod 2) (by decide : 0 < 2) ?_
  exact (hM g h).trans (expand_contract_of_even (he g h)).symm

end BorderedKnot.BigradedVComplex
