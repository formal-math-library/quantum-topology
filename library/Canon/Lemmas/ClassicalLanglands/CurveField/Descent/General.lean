/-
Halves of divisor classes over an algebraically closed field of characteristic zero.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Complex.Torsion
import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.Transfer

/-!
# Halves over any constants

Over the complex numbers a class of even degree has a half, because the classes of degree zero are
divisible, and as many as there are classes killed by two.  By transfer the count holds over every
algebraically closed field of characteristic zero; in particular for the canonical class.

## Main results

* `CurveField.natCard_halves_of_degree_eq`, `CurveField.natCard_halves_formDivisor`.
-/

open AlgebraicSet KaehlerDifferential Module

namespace CurveField

variable {k K : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K]
  [IsCurveField k K]

/-- **A class of even degree has `2 ^ (2g)` halves.** -/
theorem natCard_halves_of_degree_eq {D : Place k K →₀ ℤ} {d : ℤ} (hD : degree D = 2 * d) :
    Nat.card (halves (D : DivisorClass k K)) = 2 ^ (2 * genus k K) := by
  refine Descent.natCard_halves_of_complex (fun K' _ _ _ G e hG => ?_) hD
  obtain ⟨c, hc⟩ := Complex.exists_nsmul_eq two_ne_zero hG
  rw [natCard_halves hc, ← Complex.natCard_torsion_divisorClass two_ne_zero]
  rfl

/-- **The canonical class has `2 ^ (2g)` halves.** -/
theorem natCard_halves_formDivisor {η : Ω[K⁄k]} (hη : η ≠ 0) :
    Nat.card (halves (formDivisor η : DivisorClass k K)) = 2 ^ (2 * genus k K) :=
  natCard_halves_of_degree_eq (d := genus k K - 1) (by rw [degree_formDivisor hη]; ring)

end CurveField
