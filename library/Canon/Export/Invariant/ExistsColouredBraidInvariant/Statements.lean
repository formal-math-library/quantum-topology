import Canon.Export.Invariant.ColouredBraidInvariant
import Mathlib.Algebra.CharZero.Defs

/-!
# Existence of the coloured braid invariant at a value of the parameter
-/

namespace Export

open QuantumGroup

/-- For a Cartan datum of finite type, a field of characteristic zero and a nonzero parameter `ζ`
with an `L`-th root `s`, `L` the denominator of the form on weights, every braid coloured by
Weyl modules of dominant weights, the colouring constant on its components, has a coloured
invariant.

Catalogue: qt-thm-w-export-exists-iscolouredinvariant-weylmodule -/
theorem exists_isColouredBraidInvariant {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsFiniteType) {k : Type} [Field k] [CharZero k] (ζ s : kˣ)
    (hs : s ^ C.formDenominator = ζ) {J : Type} (l : J → I → ℤ)
    (hl : ∀ j i, 0 ≤ l j i) {n : ℕ} (β : Braid.BraidGroup n) (colour : Fin n → J)
    (hcolour : ∀ p, colour (Braid.BraidGroup.toPerm n β p) = colour p) :
    ∃ x : k, IsColouredBraidInvariant C ζ s β (fun p => l (colour p)) x :=
  sorry

end Export
