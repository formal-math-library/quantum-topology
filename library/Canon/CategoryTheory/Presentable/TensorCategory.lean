import Canon.CategoryTheory.Presentable.LocallyFinitelyPresentable
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Tensor categories in `Pr^c`

`Pr^c` is the 2-category of locally finitely presentable `k`-linear categories, cocontinuous
linear functors preserving compact objects, and natural isomorphisms; its objects are the terms
of `CategoryTheory.LFPCat k`.  A tensor category in `Pr^c` is an `E₁`-algebra there: a monoidal
structure whose tensor product and unit are 1-morphisms of `Pr^c`.

* `CategoryTheory.LFPCat.IsEOneAlgebra A`: the monoidal structure of `A` makes it a tensor
  category in `Pr^c`.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory Limits

variable {k : Type w} [CommRing k]

/-- The monoidal structure of the locally finitely presentable `k`-linear category `A` makes it
a **tensor category in `Pr^c`**, an `E₁`-algebra in `Pr^c`: the tensor product and the unit are
1-morphisms of `Pr^c`.  For the tensor product `A ⊠ A ⟶ A`, given by its functor of two
variables, this says that `X ⊗ Y` is additive, `k`-linear and cocontinuous in each variable
separately, and compact whenever `X` and `Y` are compact; for the unit `Vect_k ⟶ A`, that the
unit object is compact.  The associator and the unit isomorphisms, with the pentagon and the
triangle equations, are those of the monoidal structure.

See more: bzbj-integrating-quantum-groups p.23
See more: bzbj-quantum-character-varieties p.21
See more: bzbj-integrating-quantum-groups p.23
Convention: `k` is any commutative ring, where the source takes a field; this is a property of a given monoidal structure on an object `A` of `Pr^c`: compact objects are the finitely presentable ones, and a 1-morphism out of `A ⊠ A` is given by its functor of two variables. -/
class LFPCat.IsEOneAlgebra (A : LFPCat.{w, v, u} k) [MonoidalCategory A] : Prop where
  /-- The functor `X ⊗ -` is additive. -/
  additive_tensorLeft (X : A) : (tensorLeft X).Additive
  /-- The functor `X ⊗ -` is `k`-linear. -/
  linear_tensorLeft (X : A) : (tensorLeft X).Linear k
  /-- The functor `X ⊗ -` preserves small colimits. -/
  preservesColimits_tensorLeft (X : A) : PreservesColimitsOfSize.{v, v} (tensorLeft X)
  /-- The functor `- ⊗ Y` is additive. -/
  additive_tensorRight (Y : A) : (tensorRight Y).Additive
  /-- The functor `- ⊗ Y` is `k`-linear. -/
  linear_tensorRight (Y : A) : (tensorRight Y).Linear k
  /-- The functor `- ⊗ Y` preserves small colimits. -/
  preservesColimits_tensorRight (Y : A) : PreservesColimitsOfSize.{v, v} (tensorRight Y)
  /-- The tensor product of two compact objects is compact. -/
  isFinitelyPresentable_tensorObj {X Y : A} :
    IsFinitelyPresentable.{v} X → IsFinitelyPresentable.{v} Y → IsFinitelyPresentable.{v} (X ⊗ Y)
  /-- The unit object is compact. -/
  isFinitelyPresentable_tensorUnit :
    IsFinitelyPresentable.{v} (𝟙_ A)

end CategoryTheory
