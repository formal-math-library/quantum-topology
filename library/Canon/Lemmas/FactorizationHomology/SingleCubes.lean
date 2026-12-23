import Canon.FactorizationHomology.CubeFamilies
import Canon.InfinityCat.FullSubcomplex

/-!
# The little cubes inside their envelope

The symmetric monoidal envelope of the little cubes consists of the families of unions of cubes.
The little cubes themselves are the families of single cubes.

## Main definitions

* `FactorizationHomology.singleCubes n`: the families of single cubes.
-/

universe w

noncomputable section

namespace FactorizationHomology

/-- The families of single cubes among the families of unions of cubes. -/
def singleCubes (n : ℕ) : (cubeFamilies.{w} n : SSet.{w}).Subcomplex :=
  InfinityCat.fullSubcomplex _ {v | ∀ i, (FrOp.family v.1).piece i = Sum.inl 1}

end FactorizationHomology
