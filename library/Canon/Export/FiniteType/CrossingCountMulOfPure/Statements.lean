/-
Crossing counts add when the first factor is pure.
-/
import Canon.Braid.Pure
import Canon.Export.FiniteType.CrossingCount

/-!
# Additivity of crossing counts

The crossing count of two colours is additive on a product whose first factor is a pure braid.
-/

namespace Export

open Braid

/-- If `a` is a pure braid, then for every braid `b`, every colouring `f` of the positions and
every unordered pair `z` of colours the crossing count of `a * b` is the sum of the crossing
counts of `a` and of `b`.

Catalogue: qt-thm-w-export-crossingcount-mul-of-pure -/
theorem crossingCount_mul_of_pure {n : ℕ} {κ : Type*} (a b : BraidGroup n)
    (ha : a ∈ PureBraidGroup n) (f : Fin n → κ) (z : Sym2 κ) :
    crossingCount (a * b) f z = crossingCount a f z + crossingCount b f z :=
  sorry

end Export
