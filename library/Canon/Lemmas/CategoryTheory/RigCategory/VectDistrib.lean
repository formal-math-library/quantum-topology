import Canon.Lemmas.CategoryTheory.RigCategory.Distributive
import Canon.Lemmas.CategoryTheory.RigCategory.FinFreeSemimodule

/-!
# The tensor product of `Vect` over a rig distributes over direct sums

For a commutative rig `R` the tensor product of the category `Vect` of the `R`-modules
isomorphic to some `Rᵏ` preserves binary coproducts and the initial object in each variable.
These are the hypotheses under which the direct sum and the tensor product make `Vect` a
symmetric rig category.
-/

universe u

open CategoryTheory Limits MonoidalCategory

namespace FinFreeSemimoduleCat

variable {R : Type u} [CommSemiring R]

/-- In `Vect` the tensor product distributes over binary coproducts on the left. -/
instance isMonoidalLeftDistrib : IsMonoidalLeftDistrib (FinFreeSemimoduleCat R) :=
  ⟨fun _ => inferInstance⟩

/-- In `Vect` the tensor product distributes over binary coproducts on both sides. -/
instance isMonoidalDistrib : IsMonoidalDistrib (FinFreeSemimoduleCat R) :=
  SymmetricCategory.isMonoidalDistrib_of_isMonoidalLeftDistrib

/-- In `Vect` the tensor product with a fixed object on the right preserves the initial
object. -/
instance preservesColimit_empty_tensorRight (X : FinFreeSemimoduleCat R) :
    PreservesColimit (Functor.empty.{0} (FinFreeSemimoduleCat R)) (tensorRight X) :=
  preservesColimit_of_natIso _ (BraidedCategory.tensorLeftIsoTensorRight X)

end FinFreeSemimoduleCat
