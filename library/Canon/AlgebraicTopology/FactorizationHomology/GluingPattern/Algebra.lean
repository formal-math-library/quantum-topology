import Canon.Lemmas.CoendAlgebra.PatternProduct
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# The algebra of a gluing pattern

For a braided category with coend algebra `F_A`, in which tensoring with each object is a left
adjoint, and a gluing pattern `P` of rank `n`, the algebra `a_P` of Ben-Zvi, Brochier and Jordan
is the object `F_A^{⊗n}` with the product of the pattern and the unit of `F_A` in every factor.

## Main definitions

* `GluingPattern.algebra P A`: the algebra `a_P`.
-/

open CategoryTheory MonoidalCategory

namespace GluingPattern

variable {n : ℕ} {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The algebra `a_P` of the gluing pattern `P` of rank `n`, for the coend algebra `F_A` of a
braided category: the monoid object on `F_A^{⊗n}` whose product `P.algebraMul A` multiplies two
elements of one factor by the product `m` of `F_A`, and moves an element of the `j`-th factor past
one of the `i`-th, `i < j`, by the crossing `L^{±1}`, `N^{±1}` or `U^{±1}` of the handles `H_i`,
`H_j`, and whose unit is that of `F_A` in every factor. Associativity and the unit laws are
`GluingPattern.algebraMul_laws`.

See more: bzbj-integrating-quantum-groups p.36; bzbj-integrating-quantum-groups p.37
Convention: the unit, implicit in the source's word algebra, is the unit of `F_A` in every factor; stated where tensoring with each object is a left adjoint, as in the source's setting, so that the crossings are defined. -/
noncomputable def algebra (P : GluingPattern n) (A : BraidedCategory.CoendAlgebra C)
    [∀ X : C, (tensorLeft X).IsLeftAdjoint] : Mon C where
  X := tensorPow A.X n
  mon :=
    { one := P.algebraUnit A
      mul := P.algebraMul A
      one_mul := (algebraMul_laws A P).1
      mul_one := (algebraMul_laws A P).2.1
      mul_assoc := (algebraMul_laws A P).2.2 }

end GluingPattern
