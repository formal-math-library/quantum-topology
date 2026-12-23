/-
The functor on all families of surfaces read from a map, and what it takes from the disks.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Restriction
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Surfaces

/-!
# Reading a map on surfaces at all families

A map on the families of oriented surfaces is read as a functor on all of them.  At disjoint
unions of disks it is the functor read from its restriction, so coordinates and multiplications
of planes for the restriction are ones for it.

## Main definitions

* `FactorizationHomology.Bridge.familiesReading`: the functor on all families.
* `PlaneCoordinates.ofDisk`, `PlaneMultiplication.ofDisk`: coordinates and multiplications from
  the restriction to disks.

## Main results

* `PlaneMultiplication.IsBalanced.ofDisk`: balance is kept.
-/

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor DiskFunctor

universe w uA vA

variable {k : Type w} [CommRing k] (𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k)

/-- The families of surfaces, all of them. -/
abbrev IsFamily (_ : OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false)) : Prop :=
  True

/-- The data of a map on surfaces at all families. -/
abbrev familiesData : CellMap k (familyPart IsFamily.{w} : SSet.{w + 2}) :=
  CellMap.ofHom ((familyPart IsFamily.{w}).ι ≫ 𝔽)

/-- The functor on all families read from a map on surfaces. -/
abbrev familiesReading :
    DiskFunctor.{w, w + 1} (fullPart IsFamily.{w}).continuous_comp IsFamily.{w} :=
  readFunctor (familiesData 𝔽)

/-- The functor on families of unions of disks read from the restriction. -/
abbrev disksReading :
    DiskFunctor.{w, w + 1} (fullPart IsDiskFamily.{w}).continuous_comp IsDiskFamily.{w} :=
  readFunctor (diskData ((Disk2Op.{w + 1} false false).ι ≫ 𝔽))

variable {A : Type uA} [Category.{vA} A]

/-- Coordinates of planes for the restriction to disks, as coordinates for all families. -/
def PlaneCoordinates.ofDisk (K : PlaneCoordinates (disksReading 𝔽) A) :
    PlaneCoordinates (familiesReading 𝔽) A :=
  ⟨fun _ => trivial, K.one, K.mult, K.projIso, K.fullyFaithful⟩

variable {𝔽} [MonoidalCategory A] {K : PlaneCoordinates (disksReading 𝔽) A}

/-- A multiplication of planes for the restriction to disks, as one for all families. -/
def PlaneMultiplication.ofDisk (O : PlaneMultiplication K) :
    PlaneMultiplication (K.ofDisk 𝔽) :=
  PlaneMultiplication.ofLE (F := familiesReading 𝔽) (fun _ (_ : IsDiskFamily.{w} _) => trivial) O

variable [BraidedCategory A] [Canon.BalancedBraided A]

/-- A balanced multiplication for the restriction to disks is balanced for all families. -/
theorem PlaneMultiplication.IsBalanced.ofDisk {O : PlaneMultiplication K} (h : O.IsBalanced) :
    O.ofDisk.IsBalanced :=
  PlaneMultiplication.IsBalanced.ofLE (F := familiesReading 𝔽)
    (fun _ (_ : IsDiskFamily.{w} _) => trivial) h

end FactorizationHomology.Bridge

end
