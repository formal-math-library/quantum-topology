import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism
import Canon.CategoryTheory.Bicategory.Transformation

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']

/-- A *monoidal 2-functor equivalence*: a monoidal 2-functor `H : M → M′` (a monoidal
homomorphism, the data with the axioms (HTA1), (HTA2)) that is an equivalence once its monoidal
structure is forgotten (`Pseudofunctor.IsEquivalence`): some 2-functor `G` has `1 ≃ G ⋙ H` and
`1 ≃ H ⋙ G` in the bicategories of pseudofunctors. No monoidal structure is asked of `G`. Stated
for any monoidal bicategories, where the print speaks of fusion 2-categories. (HTA1),
(HTA2) are the library's substitute for [GPS95].
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Remark 2.1.8, pdf p. 38.
Catalogue: qt-def-monoidal-2-functor-equivalence. -/
def MonoidalHomomorphism.IsEquivalence {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
    (H : MonoidalHomomorphism MB MB') : Prop :=
  H.toPseudofunctor.IsEquivalence

/-- Two monoidal 2-categories are *equivalent by a monoidal 2-functor equivalence*: some monoidal
2-functor `H : M → M′` is one (`MonoidalHomomorphism.IsEquivalence`). Stated for any monoidal
bicategories, where the print speaks of fusion 2-categories. The direction `M → M′` is the one of
`H`; that the relation is symmetric is a statement, not made here.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Remark 2.1.8, pdf p. 38.
Catalogue: qt-def-monoidal-2-functor-equivalence. -/
def MonoidalBicategory.MonoidallyEquivalent (MB : MonoidalBicategory M)
    (MB' : MonoidalBicategory M') : Prop :=
  ∃ H : MonoidalHomomorphism MB MB', H.IsEquivalence

end CategoryTheory.Bicategory
