/-
The reduced coloured HOMFLY-PT invariants as quotients by those of the unknot.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.ValueFormula
import Canon.Lemmas.QuiverSeries.Bridge.Unique

/-!
# Reduced invariants

Kucharski, Reineke, Stošić and Sułkowski write the unreduced invariant of a knot as the product of
the reduced one with the invariant of the unknot. The library divides by a closed formula; here the
factor is the invariant of the unknot itself.

* `Checks.ReducedColoured.isReducedSymmetricColouredHomfly_iff`.
-/

namespace Checks.ReducedColoured

open Homfly
open scoped Manifold

/-- If `P'` are the unreduced invariants of a link and `U` those of the unknot, then the reduced
invariants of the link are the sequence `P` with `P' = U P`. -/
theorem isReducedSymmetricColouredHomfly_iff {k : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} {P' U : ℕ → AQField}
    (hL : IsSymmetricColouredHomfly L P') (hU : IsSymmetricColouredHomfly Knot.unknot U)
    (P : ℕ → AQField) : IsReducedSymmetricColouredHomfly L P ↔ ∀ r, P' r = U r * P r := by
  obtain rfl : U = symmetricUnknotValue :=
    QuiverSeries.eq_of_isSymmetricColouredHomfly hU SymColour.isSymmetricColouredHomfly_unknot
  refine ⟨fun h r => ?_, fun h => ?_⟩
  · rw [QuiverSeries.eq_of_isSymmetricColouredHomfly hL h, mul_comm]
  · rwa [IsReducedSymmetricColouredHomfly, funext fun r => (mul_comm (P r) _).trans (h r).symm]

end Checks.ReducedColoured
