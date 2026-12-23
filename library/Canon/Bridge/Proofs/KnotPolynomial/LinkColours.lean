/-
The value of a coloured circle in the two parts of the library.
-/
import Canon.Bridge.Proofs.KnotPolynomial.ColoredBracket
import Canon.Lemmas.WRT.BracketTools
import Canon.Other.Proofs.QuantumInvariant.WRT.KirbyColour
import Canon.WRT.Bracket

/-!
# The value of a coloured circle in the two parts of the library

The value at a unit `A` of the other part of the library's coloured circle `Canon.unknotColourValue k` is the
Chebyshev polynomial `S k` at `-A² - A⁻²`, the weight of the colour `k` in `WRT.colouredSum`.

## Main results

* `LinkPoly.eval₂_unknotColourValue`: the value at a unit of their coloured circle.
-/

open LaurentPolynomial

namespace LinkPoly

variable {R : Type*} [CommRing R]

/-- The value of their unknot colour is the value of the Chebyshev polynomial at a circle. -/
theorem eval₂_unknotColourValue (A : Rˣ) (k : ℕ) :
    eval₂ (Int.castRingHom R) A (Canon.unknotColourValue k) =
      (Polynomial.Chebyshev.S R (k : ℤ)).eval (-((A ^ 2 : Rˣ) : R) - ((A ^ 2)⁻¹ : Rˣ)) := by
  rw [Canon.unknotColourValue, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map,
    Polynomial.Chebyshev.map_S, Canon.circleValue, map_sub, map_neg, eval₂_T, eval₂_T]
  simp [zpow_ofNat]

end LinkPoly
