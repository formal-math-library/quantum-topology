import Canon.AlgebraicTopology.Quasicategory.ArrowCategory
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.Fintype.Card

open CategoryTheory

namespace ArrowCategoryFurtherChecks

/-- The category structure on `Fin 2` that instance search finds, and so the one meant by
`⟶` on `Fin 2` in the lemmas below, is Mathlib's `Preorder.smallCategory` of the order `0 ≤ 1`.
See more: Schommer-Pries, *Dualizability in Low-Dimensional Higher Category Theory*, Definition 10.1,
prose.
Catalogue: qt-def-walking-arrow-interval-category. -/
theorem fin_two_smallCategory_eq :
    (inferInstance : SmallCategory (Fin 2)) = Preorder.smallCategory (Fin 2) :=
  rfl

/-- Agreement with Mathlib: `Fin 2`, with Mathlib's category structure `Preorder.smallCategory`
of its order `0 ≤ 1`, is the category `C1` of the source: there is exactly one arrow `0 ⟶ 1`,
there is no arrow `1 ⟶ 0`, and each object has the identity as its only endomorphism; so the
arrow `0 ⟶ 1` is the single non-identity arrow.
The source defines `C1` up to isomorphism; here we use one model, `Fin 2`, whose objects are the
two elements `0` and `1` of `Fin 2` and whose arrows lie in `Type` (`ULift (PLift (x ≤ y))`).
Mathlib's notion is neither wider nor narrower at this object. That `Fin 2` has exactly two
objects is `fin_two_card_walking_arrow_agreement`.
See more: Schommer-Pries, *Dualizability in Low-Dimensional Higher Category Theory*, Definition 10.1,
prose.
Catalogue: qt-def-walking-arrow-interval-category. -/
theorem fin_two_walking_arrow_agreement :
    Nonempty (Unique ((0:Fin 2) ⟶ 1)) ∧ IsEmpty ((1:Fin 2) ⟶ 0) ∧
      ∀ i : Fin 2, Subsingleton (i ⟶ i) :=
  ⟨⟨{ default := homOfLE (by decide), uniq := fun _ => Subsingleton.elim _ _ }⟩,
    ⟨fun f => absurd (leOfHom f) (by decide)⟩, fun _ => inferInstance⟩

/-- Agreement with the base library, the count of objects: the numeral `2` of `Fin 2` fixes
exactly two objects, and between them the single non-identity arrow goes `0 ⟶ 1`: `Fin 2` has
two elements, there is exactly one arrow `0 ⟶ 1` and no arrow `1 ⟶ 0` (category structure
`Preorder.smallCategory`, as in `fin_two_walking_arrow_agreement`).
See more: Schommer-Pries, *Dualizability in Low-Dimensional Higher Category Theory*, Definition 10.1,
prose.
Catalogue: qt-def-walking-arrow-interval-category. -/
theorem fin_two_card_walking_arrow_agreement :
    Fintype.card (Fin 2) = 2 ∧ Nonempty (Unique ((0:Fin 2) ⟶ 1)) ∧ IsEmpty ((1:Fin 2) ⟶ 0) :=
  ⟨Fintype.card_fin 2, fin_two_walking_arrow_agreement.1, fin_two_walking_arrow_agreement.2.1⟩

end ArrowCategoryFurtherChecks
