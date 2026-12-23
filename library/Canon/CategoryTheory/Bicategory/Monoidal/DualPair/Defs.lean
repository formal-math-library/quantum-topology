import Canon.CategoryTheory.Bicategory.Monoidal.CuspPath

/-!
# Dual pairs in a monoidal bicategory

Duality in a monoidal bicategory is the categorification of an exact pairing in a monoidal
category: the two triangle identities become two invertible 2-cells, the cusp isomorphisms,
which are part of the data and are subject to no equation.

## Main definitions

* `CategoryTheory.Bicategory.MonoidalBicategory.DualPair`: a dual pair `(L, R, e, c, α, β)`.
-/

universe w v u₁

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

namespace MonoidalBicategory

variable {B : Type u₁} [Bicategory.{w, v} B] (M : MonoidalBicategory B)

/-- A *dual pair* in the monoidal bicategory `M`: two objects, an evaluation out of
`left ⊗ right`, a coevaluation into `right ⊗ left`, and two chosen invertible 2-cells (the cusp
isomorphisms) taking the zigzag at each object to its identity 1-cell. The two sides play
different roles, and the two cusp isomorphisms are not related to each other; a pair for which
they are compatible is a *coherent* dual pair (`DualPair.IsCoherent`). An object is the left object
of a dual pair exactly when it is left dualizable in the homotopy category
(`Checks.MonoidalBicategory.exists_dualPair_iff`).
See more: standard textbooks
See more: pstragowski-dualizable-objects-bicategories p.13
See more: pstragowski-dualizable-objects-bicategories p.14 -/
structure DualPair where
  /-- The object `L`. -/
  left : B
  /-- The object `R`. -/
  right : B
  /-- The evaluation `e : L ⊗ R → I`. -/
  ev : M.tensorObj left right ⟶ M.tensorUnit.unit
  /-- The coevaluation `c : I → R ⊗ L`. -/
  coev : M.tensorUnit.unit ⟶ M.tensorObj right left
  /-- The left cusp isomorphism `α`. -/
  cuspLeft : M.leftCuspPath ev coev ≅ 𝟙 left
  /-- The right cusp isomorphism `β`. -/
  cuspRight : M.rightCuspPath ev coev ≅ 𝟙 right

end MonoidalBicategory

end CategoryTheory.Bicategory
