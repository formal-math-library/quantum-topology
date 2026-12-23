/-
Essentially self-adjoint operators on a Hilbert space.
-/
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# Essentially self-adjoint operators

## Main definitions

* `LinearPMap.IsEssentiallySelfAdjoint A`: the operator `A` is closable with self-adjoint closure.
-/

open scoped LinearPMap

namespace LinearPMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- A partially defined operator on a Hilbert space is **essentially self-adjoint** when it is
closable and its closure is self-adjoint.

See more: standard textbooks
Convention: real and complex Hilbert spaces are allowed; a self-adjoint operator has dense domain, so an essentially self-adjoint one has dense domain too. -/
def IsEssentiallySelfAdjoint (A : E →ₗ.[𝕜] E) : Prop :=
  A.IsClosable ∧ IsSelfAdjoint A.closure

end LinearPMap
