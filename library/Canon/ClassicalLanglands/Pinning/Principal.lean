/-
The principal nilpotent element of a pinning.
-/
import Canon.ClassicalLanglands.Pinning
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The principal nilpotent element of a pinning

The sum `e` of the root vectors of the simple roots in the Lie algebra of a pinned group.

## Main definitions

* `HopfAlgebra.Pinning.principalNilpotent`: the element.
-/

noncomputable section

universe u

namespace HopfAlgebra.Pinning

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- The **principal nilpotent element** of a pinning: the sum in `Lie G` of the pinning vectors
of the simple roots. For a connected reductive group these are finitely many.

See more: zhu-intro-affine-grassmannians p.71
Convention: the sum over all characters of the vectors extended by zero; where a pinned affine group has infinitely many simple roots, which no group of finite type has, the value is the default zero. -/
def principalNilpotent (P : Pinning k H X) : PointDerivation k H :=
  ∑ᶠ α, P.rootVector α

end HopfAlgebra.Pinning

end
