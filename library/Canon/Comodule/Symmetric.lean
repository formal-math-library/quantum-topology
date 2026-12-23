/-
The symmetric braiding of the monoidal category of comodules over a commutative bialgebra.
-/
import Canon.Comodule.Category
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The symmetric monoidal category of comodules

For a bialgebra `A` with commutative multiplication over a field `k`, the braiding
`Comod.braiding` of comodules, the flip of the two tensor factors, is natural and satisfies the
two hexagon identities, and it is its own inverse.  So the monoidal category of the comodules
over `A` is braided and symmetric.

## Main definitions

* `Comod.braidedCategory`, `Comod.symmetricCategory`: the instances.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory

universe u v

namespace Comod

variable {k : Type u} {A : Type v} [Field k] [CommSemiring A] [Bialgebra k A]

/-- The flip past a tensor product is the composite of the flips past its two factors. -/
theorem braiding_tensor_left (M N P : Comod.{u, v, u} k A) :
    (α_ M N P).inv ≫ (braiding (M ⊗ N) P).hom ≫ (α_ P M N).inv =
      M ◁ (braiding N P).hom ≫ (α_ M P N).inv ≫ (braiding M P).hom ▷ N := by
  apply hom_ext
  refine TensorProduct.ext' fun x yz => ?_
  induction yz using TensorProduct.induction_on with
  | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
  | tmul y z => rfl
  | add a b ha hb => rw [TensorProduct.tmul_add, map_add, map_add, ha, hb]

/-- The monoidal category of comodules over a bialgebra with commutative multiplication is
braided by `Comod.braiding`, the flip of the tensor factors. -/
instance braidedCategory : BraidedCategory (Comod.{u, v, u} k A) where
  braiding := braiding
  braiding_naturality_right _ _ _ _ := hom_ext (TensorProduct.ext' fun _ _ => rfl)
  braiding_naturality_left _ _ := hom_ext (TensorProduct.ext' fun _ _ => rfl)
  hexagon_forward _ _ _ := hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  hexagon_reverse := braiding_tensor_left

@[simp]
theorem toLinearMap_braiding_hom (M N : Comod.{u, v, u} k A) :
    Hom.toLinearMap (β_ M N).hom = (TensorProduct.comm k M N).toLinearMap := rfl

/-- The braiding of comodules is symmetric: the flip of the tensor factors is its own
inverse. -/
instance symmetricCategory : SymmetricCategory (Comod.{u, v, u} k A) where
  symmetry _ _ := hom_ext (TensorProduct.ext' fun _ _ => rfl)

end Comod
