/-
Fully dualizable objects of a monoidal bicategory.
-/
import Canon.CategoryTheory.Bicategory.Adjunctible
import Canon.CategoryTheory.Bicategory.Monoidal.DualPair

/-!
# Fully dualizable objects of a monoidal bicategory

An object of a monoidal bicategory `M` is fully dualizable when it is dualizable in `M^adj`, the
largest subbicategory of `M` in which every 1-cell has a left adjoint and a right adjoint: it has
a dual whose evaluation and coevaluation have all adjoints.

## Main definitions

* `CategoryTheory.Bicategory.MonoidalBicategory.IsFullyDualizableObject M L`: the object `L` is
  the left object of a dual pair of `M` whose evaluation and coevaluation have all adjoints.
-/

universe w v u

namespace CategoryTheory.Bicategory.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] (M : MonoidalBicategory B)

/-- The object `L` of the monoidal bicategory `M` is *fully dualizable*: it is dualizable in
`M^adj`, the largest subbicategory of `M` in which every 1-cell has a left adjoint and a right
adjoint.  That is, there is a dual pair of `M` with left object `L` whose evaluation and whose
coevaluation have all adjoints (`CategoryTheory.Bicategory.HasAllAdjoints`), so that both are
1-cells of `M^adj`.

See more: pstragowski-dualizable-objects-bicategories p.28
See more: bdsv-modular-categories-bordism p.61
See more: pstragowski-dualizable-objects-bicategories p.28
Convention: the monoidal bicategory need not be symmetric; the form with a dual pair of `M` whose evaluation and coevaluation are 1-cells of `M^adj` is taken as the definition. -/
def IsFullyDualizableObject (L : B) : Prop :=
  ∃ P : M.DualPair, P.left = L ∧ HasAllAdjoints P.ev ∧ HasAllAdjoints P.coev

end CategoryTheory.Bicategory.MonoidalBicategory
