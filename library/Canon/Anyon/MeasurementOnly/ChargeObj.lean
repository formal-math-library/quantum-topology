import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Data.List.OfFn

/-!
# The product of the charges at points on a line

## Main definitions

* `Anyon.chargeTensor l`: the product of a row of charges.
* `Anyon.chargeObj x`: the product `x₀ ⊗ ⋯ ⊗ x_{N-1}`.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Anyon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The product of a row of charges, listed from left to right: the first tensored with the
product of the others. Every other bracketing is canonically isomorphic to it
(`Anyon.existsUnique_iso_chargeTensor`).

Convention: the product is bracketed to the right and ends in the unit object; other bracketings are canonically isomorphic to it.

See more: bfn-measurement-only-topological p.7
See more: standard textbooks -/
def chargeTensor : List C → C
  | [] => 𝟙_ C
  | x :: l => x ⊗ chargeTensor l

/-- The product `x₀ ⊗ ⋯ ⊗ x_{N-1}` of the charges at `N` points on a line, from left to right. Any
other brackets give an isomorphic product (`Anyon.nonempty_iso_chargeObj`).

Convention: the product is bracketed to the right and ends in the unit object; other bracketings are canonically isomorphic to it.

See more: bfn-measurement-only-topological p.7
See more: standard textbooks -/
abbrev chargeObj {N : ℕ} (x : Fin N → C) : C :=
  chargeTensor (List.ofFn x)

end Anyon
