/-
The module category of left modules over a separable algebra.
-/
import Canon.CategoryTheory.Monoidal.Module.SemisimpleCat
import Canon.Lemmas.Bimod.LeftModSemisimple
import Canon.TensorCat.SeparableAlgebra

/-!
# Left modules over a separable algebra as a module category

For a separable algebra `R` in a multifusion category `A` the left `R`-modules in `A` form a
finite semisimple category on which `A` acts by tensoring on the right
(`CategoryTheory.Mod.rightActionStruct`): an object of the bicategory `Mod(A)`.

## Main definitions

* `CategoryTheory.SemisimpleModuleCat.leftModules k R hR`: this object of `Mod(A)`.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.SemisimpleModuleCat

variable (k : Type w) [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  [TensorCat.IsMultifusion k A]

/-- The finite semisimple right `A`-module category of left modules over a separable algebra `R`
in `A`: an object is an object `N` of `A` with a left action of `R`, a morphism is a map of `A`
commuting with the actions, sums and multiples of morphisms are those of `A`, and `a` sends `N`
to `N ⊗ a`, on which `R` acts on the factor `N`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.25
Convention: separability is the property that some bimodule section of the multiplication exists; it and the multifusion hypothesis on `A` enter only the proofs of finiteness and semisimplicity, not the data. -/
@[reducible]
noncomputable def leftModules (R : Mon A) (hR : TensorCat.IsSeparableAlgebra R.X) :
    SemisimpleModuleCat.{v, max u v} k A where
  carrier := Mod A R.X
  isFiniteAbelian := Bimod.isFiniteAbelian_leftMod k hR
  isSemisimple := Bimod.isSemisimple_leftMod k hR
  isLinearRightAction := Bimod.isLinearRightAction_leftMod k R

end CategoryTheory.SemisimpleModuleCat
