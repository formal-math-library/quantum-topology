/-
The elements of a von Neumann algebra as an algebra, found once.
-/
import Canon.ConformalNet.Net

/-!
# The elements of a von Neumann algebra as an algebra

Every homomorphism on the elements of a von Neumann algebra names their semiring and their algebra
structure. Found anew, both compare the rings of operators once more, so here each has a name.
Neither is an instance outside this file: a file that speaks of many homomorphisms makes them local
instances, `attribute [local instance] instElementsSemiring instElementsAlgebra`, and its
statements stay the same up to unfolding these names.

## Main definitions

* `ConformalNet.instElementsSemiring`: the semiring of the elements.
* `ConformalNet.instElementsAlgebra`: the algebra of the elements.
-/

noncomputable section

namespace ConformalNet

/-- The semiring of the elements, found once. -/
local instance instElementsSemiring (M : VonNeumannAlgCat.{0}) : Semiring M.Elements :=
  inferInstance

/-- The algebra of the elements, found once. -/
local instance instElementsAlgebra (M : VonNeumannAlgCat.{0}) : Algebra ℂ M.Elements :=
  inferInstance

end ConformalNet
