import Canon.CategoryTheory.Monoidal.AlgebraObject.CoendAlgebra
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Quantum moment maps

For a braided category with coend algebra `F = ∫^X X* ⊗ X` and an algebra `A`, a quantum moment
map is a map of algebras `F ⟶ A` along which the multiplication of `A` commutes through the
field goal: the strand `A` crosses the first leg `X*` of a component of `F` by the braiding and
the second leg `X` by the inverse braiding.

## Main definitions

* `CategoryTheory.BraidedCategory.CoendAlgebra.IsQuantumMomentMap F μ`: `μ` is a quantum moment
  map.
-/

open CategoryTheory MonoidalCategory MonObj

namespace CategoryTheory.BraidedCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The field goal on a component of the coend: the strand `Z` moves from the left of `X* ⊗ X` to
its right, over one leg and under the other. -/
def fieldGoal (Z X : C) [HasRightDual X] : Z ⊗ (Xᘁ ⊗ X) ⟶ (Xᘁ ⊗ X) ⊗ Z :=
  (α_ Z Xᘁ X).inv ≫ (β_ Z Xᘁ).hom ▷ X ≫ (α_ Xᘁ Z X).hom ≫ Xᘁ ◁ (β_ X Z).inv ≫ (α_ Xᘁ X Z).inv

/-- A *quantum moment map* of an algebra `A` in a braided category with braided function algebra
`F`: an algebra map `μ : F ⟶ A` whose adjoint `T^R(1) ⟶ T^R(A)` is central. The adjoint is given
by the composites of `μ` with the coend maps `ι_X : X* ⊗ X ⟶ F`, and it is central when, for
every such component, multiplying an element of `A` by it on the right equals multiplying by it
on the left after the field goal. This is the centrality condition of the source's definition:
`QuantumMomentMapSanity.isQuantumMomentMap_iff_rightAdjointT_central`.

See more: gjs-finiteness-skein-modules p.12
See more: gjs-finiteness-skein-modules p.12
Convention: F = T(T^R 1) is read through its coend presentation, and centrality through the equivalent equation of Remark 1.30, component by component; the crossings of the field goal are the ones for which F, with the product of `CoendAlgebra`, is itself commutative. -/
def CoendAlgebra.IsQuantumMomentMap (F : CoendAlgebra C) {A : C} [MonObj A] (μA : F.X ⟶ A) :
    Prop :=
  F.one ≫ μA = η[A] ∧ F.mul ≫ μA = (μA ⊗ₘ μA) ≫ μ[A] ∧
    ∀ (X : C) [HasRightDual X],
      A ◁ (F.ι X ≫ μA) ≫ μ[A] = fieldGoal A X ≫ (F.ι X ≫ μA) ▷ A ≫ μ[A]

end CategoryTheory.BraidedCategory
