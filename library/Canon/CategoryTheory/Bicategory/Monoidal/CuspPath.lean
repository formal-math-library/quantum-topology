import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric

/-!
# The cusp composites of an evaluation and a coevaluation

Let `M` be a monoidal bicategory with unit `I`, and let `e : L ⊗ R ⟶ I` and `c : I ⟶ R ⊗ L` be
1-cells of `M`. Running `c` and then `e` along the object `L`, with the associator and the unitors
in between, gives an endomorphism of `L`; running them along `R` gives an endomorphism of `R`.
These are the two zigzag composites of the theory of duals. In a monoidal category they are equal
to identities for a duality; in a monoidal bicategory a dual pair asks for invertible 2-cells from
them to the identities, the cusp isomorphisms.

## Main definitions

* `CategoryTheory.Bicategory.MonoidalBicategory.leftCuspPath`: the composite `L ⟶ L`.
* `CategoryTheory.Bicategory.MonoidalBicategory.rightCuspPath`: the composite `R ⟶ R`.
-/

universe w v u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

namespace MonoidalBicategory

variable {B : Type u₁} [Bicategory.{w, v} B] (M : MonoidalBicategory B)

/-- The left cusp composite of `e : L ⊗ R ⟶ I` and `c : I ⟶ R ⊗ L`, an endomorphism of `L`:
`L ⟶ L ⊗ I ⟶ L ⊗ (R ⊗ L) ⟶ (L ⊗ R) ⊗ L ⟶ I ⊗ L ⟶ L`, the inverse `r•` of the right unitor, then
`L ⊗ c`, the inverse `a•` of the associator, `e ⊗ L` and the left unitor `l`. The cusp
isomorphism `α` of a dual pair goes from this composite to the identity of `L`.
See more: pstragowski-dualizable-objects-bicategories p.13
See more: pstragowski-dualizable-objects-bicategories p.14
See more: pstragowski-dualizable-objects-bicategories p.14 -/
abbrev leftCuspPath {L R : B} (e : M.tensorObj L R ⟶ M.tensorUnit.unit)
    (c : M.tensorUnit.unit ⟶ M.tensorObj R L) : L ⟶ L :=
  @id (L ⟶ M.tensorObj L M.tensorUnit.unit) (M.tensorUnit.rightUnitor.inv.app L) ≫
    M.tensorHom (𝟙 L) c ≫ M.assocInvApp L R L ≫ M.tensorHom e (𝟙 L) ≫ M.tensorUnit.lApp L

/-- The right cusp composite of `e : L ⊗ R ⟶ I` and `c : I ⟶ R ⊗ L`, an endomorphism of `R`:
`R ⟶ I ⊗ R ⟶ (R ⊗ L) ⊗ R ⟶ R ⊗ (L ⊗ R) ⟶ R ⊗ I ⟶ R`, the inverse `l•` of the left unitor, then
`c ⊗ R`, the associator `a`, `R ⊗ e` and the right unitor `r`. The cusp isomorphism `β` of a dual
pair goes from this composite to the identity of `R`.
See more: pstragowski-dualizable-objects-bicategories p.13
See more: pstragowski-dualizable-objects-bicategories p.14
See more: pstragowski-dualizable-objects-bicategories p.14 -/
abbrev rightCuspPath {L R : B} (e : M.tensorObj L R ⟶ M.tensorUnit.unit)
    (c : M.tensorUnit.unit ⟶ M.tensorObj R L) : R ⟶ R :=
  @id (R ⟶ M.tensorObj M.tensorUnit.unit R) (M.tensorUnit.leftUnitor.inv.app R) ≫
    M.tensorHom c (𝟙 R) ≫ M.assocApp R L R ≫ M.tensorHom (𝟙 R) e ≫ M.tensorUnit.rApp R

end MonoidalBicategory

end CategoryTheory.Bicategory
