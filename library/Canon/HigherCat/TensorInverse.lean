/-
Objects with an inverse for the monoidal product of a symmetric monoidal higher category.
-/
import Canon.TensorCat.TC.Presentation

/-!
# Objects with a tensor inverse

In the model of `Canon.HigherCat`, a symmetric monoidal higher category is a functor `A` from
Segal's category `Γ` to n-uple simplicial spaces, and its objects are the objects of `A⟨1⟩`.
The relations `TensorCat.IsTensorObj` and `TensorCat.IsUnitObj` say which objects are monoidal
products of two given objects and which are unit objects.

* `HigherCat.HasTensorInverse A x`: some monoidal product of the object `x` with another
  object is a unit object.

The tests compare it with `HigherCat.IsInvertibleObj`, which reads the same condition off one
object of `A⟨2⟩`.
-/

namespace HigherCat

open CategoryTheory NUpleSimplicialSpace TensorCat

universe u

variable {n : ℕ}

/-- An object `x` of a symmetric monoidal higher category, given as a functor `A` from Segal's
category `Γ` to n-uple simplicial spaces, is invertible for the monoidal product: there are an
object `y` and an object `z` such that `z` is a monoidal product of `x` and `y` and `z` is a
unit object. So `x ⊗ y` is equivalent to the unit, and `y` is an inverse of `x`.

See more: freed-cobordism-hypothesis p.29
See more: lurie-classification-tft-cobordism-hypothesis p.42
Convention: products and units are taken up to equivalence of objects, which is what isomorphism of objects means in a higher category; as only a symmetric monoidal `A` has unit objects, the notion holds of nothing for any other functor from `Γ`. -/
def HasTensorInverse (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (x : (A.obj (1 : ℕ)).Obj) :
    Prop :=
  ∃ y z : (A.obj (1 : ℕ)).Obj, IsTensorObj A x y z ∧ IsUnitObj A z

end HigherCat
