/-
The names `⊗`, `I`, `a`, `b` for the structure of a monoidal or symmetric monoidal bicategory.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric

/-!
# The monoidal product, unit, associator and symmetry of a monoidal bicategory

The pieces of structure of a monoidal or symmetric monoidal bicategory `M` that carry fixed names
in the literature: the monoidal product `⊗`, the monoidal unit `I`, the associator `a` and, when
`M` is symmetric, the symmetry `b`.

* `MonoidalBicategory.names B`: these four pieces for a monoidal bicategory `B`, as a quadruple.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

variable {M : Type u} [Bicategory.{w, v} M]

namespace MonoidalBicategory

/-- The names of the structure of a monoidal bicategory `M`, as a quadruple `(⊗, I, a, b)`: its
monoidal product is written `⊗` (so that the product of two objects is `X ⊗ Y`, or `XY` by
juxtaposition), its monoidal unit is written `I`, and its associator, an adjoint equivalence with
components `a_{X,Y,Z} : (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)`, is written `a`; when `M` is moreover
symmetric, its symmetry, the braiding on which the symmetric structure is built, an adjoint
equivalence with components `b_{X,Y} : X ⊗ Y ⟶ Y ⊗ X`, is written `b`.

See more: pstragowski-dualizable-objects-bicategories p.6
See more: pstragowski-dualizable-objects-bicategories p.6 -/
def names (B : MonoidalBicategory M) :
    (M × M ⥤ᵖ M) × M ×
      Bicategory.Equivalence (tensorLeftAssoc B.tensor) (tensorRightAssoc B.tensor) ×
      (SymmetricMonoidalBicategory B.toTensorAssociator B.pentagonator B.associahedron
          B.tensorUnit B.twoUnitors →
        Bicategory.Equivalence B.tensor ((Prod.swap M M).toPseudofunctor.comp B.tensor)) :=
  (B.tensor, B.tensorUnit.unit, B.associator, fun σ => σ.braiding)

end MonoidalBicategory

end CategoryTheory.Bicategory
