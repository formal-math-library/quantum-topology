import Canon.InfinityCat.DeltaMonoidal

/-!
# The shape of a chain of 1-morphisms

## Main definitions

* `Checks.PointedMorita.chainIndex`: the multi-index `([N], [0], …, [0])`.
-/

open CategoryTheory Simplicial

namespace Checks.PointedMorita

/-- The multi-index `([N], [0], …, [0])` of length `a`. -/
def chainIndex (N a : ℕ) : Fin a → SimplexCategory :=
  fun i => if (i : ℕ) = 0 then ⦋N⦌ else ⦋0⦌

end Checks.PointedMorita
