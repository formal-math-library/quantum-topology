/-
The structure of Levine's algebraic concordance group: statement.
-/
import Canon.Knot.AlgebraicConcordanceGroup
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.ZMod.Defs

/-!
# The structure of the algebraic concordance group

Levine computed the algebraic concordance group: it is a direct sum of countably many copies
each of `ℤ`, `ℤ/2` and `ℤ/4`.
-/

namespace Knot

/-- **Structure of Levine's algebraic concordance group.**  The abelian group `G` of algebraic
concordance classes of abstract Seifert forms is isomorphic to the direct sum of countably
infinitely many copies of `ℤ`, countably infinitely many copies of `ℤ/2` and countably infinitely
many copies of `ℤ/4`.

Catalogue: qt-thm-w-structure-of-levine-s-algebraic-concordance-grou
First proved or stated (we believe): Levine (1969), Invariants of knot cobordism. -/
theorem nonempty_algebraicConcordanceGroup_addEquiv :
    Nonempty (AlgebraicConcordanceGroup ≃+ (ℕ →₀ ℤ) × (ℕ →₀ ZMod 2) × (ℕ →₀ ZMod 4)) :=
  sorry

end Knot
