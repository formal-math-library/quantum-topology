/-
The functor on unions of disks read from a disk algebra.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Unary
import Canon.FactorizationHomology.SurfaceDisks
import Canon.Lemmas.FactorizationHomology.SingleHom

/-!
# The reading of a disk algebra

* `diskData A`: the data of a map on disks.
* `diskReading hA`, `diskReadingLinear hA`: for a disk algebra, the functor on unions of disks
  through one-member families and its linear structure; `isStrictId_diskReading`.
-/

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor

universe w

variable {k : Type w} [CommRing k]
  {A : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k}

/-- The families of unions of disks. -/
abbrev IsDiskFamily (X : OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false)) : Prop :=
  ∀ i, Surface.IsDiskUnion false (X.2 i)

/-- The data of a map on the families of unions of disks. -/
abbrev diskData (A : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k) :
    CellMap k (familyPart IsDiskFamily.{w} : SSet.{w + 2}) :=
  CellMap.ofHom A

theorem diskData_proj (hA : IsDiskAlgebra false false (PrOp.proj k) A) :
    (diskData A).toHom ≫ PrOp.proj k =
      (familyPart IsDiskFamily.{w}).ι ≫ OperadicNerve.proj _ _ :=
  (congrArg (· ≫ PrOp.proj k) (CellMap.toHom_ofHom A)).trans hA.2.1

theorem isDiskFamily_singleObj (S : Surface.{w + 1} false) (hS : S.IsDiskUnion false) :
    IsDiskFamily (OperadicNerve.Fam.singleObj _ _ S) :=
  fun _ => hS

/-- The functor on unions of disks read from a disk algebra. -/
def diskReading (hA : IsDiskAlgebra false false (PrOp.proj k) A) :
    DiskFunctor.{w, w + 1} (C := Surface.{w + 1} false) (Surface.continuous_comp false)
      (Surface.IsDiskUnion false) :=
  unaryFunctor (diskData_proj hA) (fun j => Surface.Hom.injective j) isDiskFamily_singleObj

/-- The linear structure of the functor read from a disk algebra. -/
def diskReadingLinear (hA : IsDiskAlgebra false false (PrOp.proj k) A) :
    (diskReading hA).LinearStructure k :=
  unaryLinearStructure (diskData_proj hA) (fun j => Surface.Hom.injective j)
    isDiskFamily_singleObj

theorem isStrictId_diskReading (hA : IsDiskAlgebra false false (PrOp.proj k) A) :
    (diskReading hA).IsStrictId :=
  isStrictId_unaryFunctor _ _ _

end FactorizationHomology.Bridge

end
