import Canon.Algebra.Module.GradedModule.GradedTensor
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.GradedObject.Monoidal

/-!
# The tensor product of graded modules as a tensor product of graded objects

Mathlib has the tensor product of two graded objects of a monoidal category with coproducts.  For
families of modules over a commutative ring it is the tensor product of graded modules.

## Main results

* `GradedModule.exists_tensorObj_iso_gradedTensor`: in each degree `n` the two are isomorphic, and
  the inclusions of the summands `A i ⊗ B j` with `i + j = n` correspond.
-/

universe u

namespace GradedModule

open CategoryTheory GradedObject MonoidalCategory
open scoped TensorProduct DirectSum

variable {R : Type u} [CommRing R] {ι : Type u} [AddMonoid ι] [DecidableEq ι]

/-- The tensor product of graded modules is Mathlib's tensor product of graded objects, in the
category of modules: in each degree `n` there is an isomorphism that takes the summand
`A i ⊗ B j`, with `i + j = n`, of the one to the summand `A i ⊗ B j` of the other. -/
theorem exists_tensorObj_iso_gradedTensor (A B : GradedObject ι (ModuleCat.{u} R))
    [HasTensor A B] (n : ι) :
    ∃ e : Monoidal.tensorObj A B n ≅
        ModuleCat.of R (GradedTensor R (fun i => A i) (fun i => B i) n),
      ∀ (i j : ι) (h : i + j = n), Monoidal.ιTensorObj A B i j n h ≫ e.hom =
        ModuleCat.ofHom (DirectSum.lof R {p : ι × ι // p.1 + p.2 = n}
          (fun p => A p.1.1 ⊗[R] B p.1.2) ⟨(i, j), h⟩) := by
  let p : ι × ι → ι := fun q => q.1 + q.2
  let X := ((mapBifunctor (curriedTensor (ModuleCat.{u} R)) ι ι).obj A).obj B
  exact ⟨(X.isColimitCofanMapObj p n).coconePointUniqueUpToIso
      (ModuleCat.coproductCoconeIsColimit (X.mapObjFun p n)), fun i j h =>
    (X.isColimitCofanMapObj p n).comp_coconePointUniqueUpToIso_hom
      (ModuleCat.coproductCoconeIsColimit (X.mapObjFun p n)) ⟨⟨(i, j), h⟩⟩⟩

end GradedModule
