/-
The scalars inside an algebra of a net.
-/
import Canon.ConformalNet.Trivial
import Canon.Lemmas.VonNeumann.ScalarBimodule

/-!
# The scalars inside an algebra

The algebra of the trivial net maps to every von Neumann algebra, a number to its multiple of the
unit.  As numbers commute, this map preserves and reverses products.

## Main definitions and results

* `ConformalNet.Exchange.unitMap`: the scalars inside an algebra.
* `ConformalNet.Exchange.isNormalMap_unitMap`: this map is normal.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet.Exchange

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- The number of a scalar operator. -/
def value (x : scalarAlgebra.Elements) : ℂ :=
  let k : ℂ →L[ℂ] ℂ := x.1
  k 1

/-- The scalars inside an algebra. -/
def unitMap (M : VonNeumannAlgCat.{0}) : scalarAlgebra.Elements →ₗ[ℂ] M.Elements where
  toFun x := value x • (1 : M.Elements)
  map_add' x y := add_smul (value x) (value y) (1 : M.Elements)
  map_smul' c x := mul_smul c (value x) (1 : M.Elements)

/-- It preserves the unit. -/
theorem unitMap_one (M : VonNeumannAlgCat.{0}) : unitMap M 1 = 1 :=
  one_smul ℂ (1 : M.Elements)

/-- It preserves adjoints. -/
theorem unitMap_star (M : VonNeumannAlgCat.{0}) (x : scalarAlgebra.Elements) :
    unitMap M (star x) = star (unitMap M x) := by
  show value (star x : scalarAlgebra.Elements) • (1 : M.Elements) =
    star (value x • (1 : M.Elements))
  rw [star_smul, star_one]
  congr 1
  exact ScalarBimodule.star_apply_one x

/-- It preserves products. -/
theorem unitMap_mul (M : VonNeumannAlgCat.{0}) (x y : scalarAlgebra.Elements) :
    unitMap M (x * y) = unitMap M x * unitMap M y := by
  show value (x * y : scalarAlgebra.Elements) • (1 : M.Elements) =
    value x • (1 : M.Elements) * (value y • (1 : M.Elements))
  rw [smul_mul_smul_comm, one_mul]
  congr 1
  exact ScalarBimodule.mul_apply_one x y

/-- It reverses products too. -/
theorem unitMap_mul_rev (M : VonNeumannAlgCat.{0}) (x y : scalarAlgebra.Elements) :
    unitMap M (x * y) = unitMap M y * unitMap M x := by
  rw [scalarAlgebra_mul_comm, unitMap_mul]

/-- It is normal. -/
theorem isNormalMap_unitMap (M : VonNeumannAlgCat.{0}) :
    IsNormalMap fun x => ((unitMap M x : M.Elements) : M.space →L[ℂ] M.space) :=
  ScalarBimodule.isNormalMap_act M.space

end ConformalNet.Exchange
