import Canon.AlgebraicTopology.Quasicategory.Cosmos.InfinityCosmos

universe v u

open CategoryTheory MonoidalCategory Limits SimplicialCategory

namespace CategoryTheory.SimplicialCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

open CartesianMonoidalCategory in
/-- `E` is a weak exponential `B^A`: there is an evaluation `ev : A × E ⟶ B` such that, for every
`X`, the map of functor spaces `Fun(X, E) ⟶ Fun(A × X, B)` that takes `g` to `A × g` followed by
`ev` is an equivalence. So maps into `E` correspond to maps out of the products with `A`, up to
equivalence and naturally in `X`. These products are asked to be simplicially enriched.

A standard treatment takes an ∞-cosmos of (∞, 1)-categories, calls `B^A` any object whose underlying
quasi-category is equivalent to that of the maps from the underlying quasi-category of `A` to that
of `B`, and derives the property above from this. Here the property is the definition, and the
category need not be an ∞-cosmos.

Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.321.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Remark A.3.6.3; Riehl, Homotopical categories,
arXiv:1904.00886, Theorem 8.3.3
Convention: the universal property is the definition, in every simplicial category with chosen finite products; in an ∞-cosmos of (∞, 1)-categories it holds exactly when the underlying quasi-categories are as described above. -/
def IsWeakExponential [CartesianMonoidalCategory C] (A B E : C) : Prop :=
  (∀ X : C, IsEnrichedLimit (BinaryFan.mk (fst A X) (snd A X))) ∧
    ∃ ev : A ⊗ E ⟶ B, ∀ (X : C)
      (h : IsLimit ((eCoyoneda SSet (A ⊗ X)).mapCone (BinaryFan.mk (fst A E) (snd A E)))),
        IsHoEquivalence (C := SSet.{v})
          (InfinityCosmos.tensorLeftSHom A h ≫ eHomWhiskerLeft SSet (A ⊗ X) ev)

end CategoryTheory.SimplicialCategory
