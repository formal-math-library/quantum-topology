/-
Modules graded by the integers: the instances that Mathlib's monoidal structure on graded objects
asks of the category of modules.
-/
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.GradedObject.Braiding
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Graded modules

For a commutative ring `k`, the `k`-modules graded by the integers are Mathlib's
`GradedObject ℤ (ModuleCat k)`, with the tensor product `(X ⊗ Y)ₙ = ⨁_{i + j = n} Xᵢ ⊗ Yⱼ` and
the unit `k` in degree `0`. The two instances of this file, on the tensor product of modules, are
the ones that Mathlib's monoidal structure on graded objects asks for.
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace CategoryTheory.Linear.GradedModule

variable (k : Type w) [CommRing k]

/-- Tensoring on the left with a module preserves countable colimits. -/
instance preservesColimits_curriedTensor_obj (X : ModuleCat.{w} k) :
    PreservesColimitsOfSize.{0, 0} ((curriedTensor (ModuleCat.{w} k)).obj X) :=
  inferInstanceAs (PreservesColimitsOfSize.{0, 0} (tensorLeft X))

/-- Tensoring on the right with a module preserves countable colimits. -/
instance preservesColimits_curriedTensor_flip_obj (X : ModuleCat.{w} k) :
    PreservesColimitsOfSize.{0, 0} ((curriedTensor (ModuleCat.{w} k)).flip.obj X) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

end CategoryTheory.Linear.GradedModule
