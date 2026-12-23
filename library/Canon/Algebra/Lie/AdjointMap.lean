/-
The adjoint map of an element of a Lie algebra.
-/
import Mathlib.Algebra.Lie.Basic

/-!
# The adjoint map of an element of a Lie algebra

For an element `x` of a Lie algebra `L`, the adjoint map `ad_x` is the linear map `y ↦ ⁅x, y⁆`
from `L` to itself.

## Main definitions

* `LieAlgebra.adjointMap R x`: the adjoint map of `x`, an `R`-linear map from `L` to `L`.
-/

namespace LieAlgebra

variable (R : Type*) {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The adjoint map `ad_x` of an element `x` of a Lie algebra `L` over a commutative ring `R`:
the `R`-linear map from `L` to itself which sends each `y` to the bracket `⁅x, y⁆`.

The ring `R` is any commutative ring; a field, such as the complex numbers, is one case.
See more: cdm-vassiliev-book p.464 -/
def adjointMap (x : L) : L →ₗ[R] L where
  toFun y := ⁅x, y⁆
  map_add' y z := lie_add x y z
  map_smul' c y := lie_smul c x y

end LieAlgebra
