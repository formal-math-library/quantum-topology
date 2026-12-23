import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Order

/-!
# States of a unital C*-algebra

## Main definitions

* `CStarAlgebra.IsState φ`: a positive linear functional with value one at the unit.
-/

open scoped ComplexOrder

universe u

namespace CStarAlgebra

/-- A state of a unital C*-algebra: a linear functional `φ` with `φ (a* a) ≥ 0` for every `a` and
`φ 1 = 1`.

See more: standard textbooks -/
structure IsState {A : Type u} [CStarAlgebra A] (φ : A →ₗ[ℂ] ℂ) : Prop where
  /-- The functional is positive. -/
  apply_star_mul_self_nonneg : ∀ a, 0 ≤ φ (star a * a)
  /-- The functional is unital. -/
  apply_one : φ 1 = 1

end CStarAlgebra
