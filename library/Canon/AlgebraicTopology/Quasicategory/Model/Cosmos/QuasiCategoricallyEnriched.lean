import Canon.AlgebraicTopology.Quasicategory.Model.Cosmos

universe v u

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra

namespace HomotopicalAlgebra

variable (C : Type u) [Category.{v} C] [ModelCategory C] [SimplicialCategory C]

/-- A quasi-categorically enriched model category: a model category with a simplicial enrichment
`Map(X, Y)` (with `Map(X, Y)₀ = C(X, Y)`), tensored and cotensored over simplicial sets, enriched
over the Joyal model structure: for a cofibration `i : A ⟶ B` and a fibration `p : X ⟶ Y`,
`Map(B, X) ⟶ Map(A, X) ×_{Map(A, Y)} Map(B, Y)` is a Joyal fibration, and a trivial fibration
(right lifting against `∂Δⁿ ⟶ Δⁿ`) if `i` or `p` is a weak equivalence.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Lemma 2.2.1;
Riehl–Verity, Infinity category theory from scratch; Riehl, Homotopical categories: from model
categories to (∞,1)-categories, arXiv:1904.00886, Theorem 8.3.1.
Catalogue: ht-def-quasi-categorically-enriched-model-category. -/
class QuasiCategoricallyEnrichedModelCategory : Prop
    extends SimplicialCategory.SimpliciallyPowered C where
  /-- enrichment over the Joyal model structure, in pullback-hom form -/
  leibniz ⦃A B X Y : C⦄ (i : A ⟶ B) (p : X ⟶ Y) : Cofibration i → Fibration p →
    SSet.joyalFibrations
        (Functor.PullbackObjObj.ofHasPullback (SimplicialCategory.sHomFunctor C) i p).π ∧
      (WeakEquivalence i ∨ WeakEquivalence p → SSet.modelCategoryQuillen.I.rlp
        (Functor.PullbackObjObj.ofHasPullback (SimplicialCategory.sHomFunctor C) i p).π)

/-- The quasi-categorically enriched category of fibrant objects of a quasi-categorically
enriched model category `C`: the full subcategory of `C` on its fibrant objects, with the
restricted simplicial enrichment, weak equivalences and fibrations. The enrichment hypotheses
`[SimplicialCategory C] [QuasiCategoricallyEnrichedModelCategory C]` are bound on the carrier
itself (and so on each of its instances), though the underlying type does not use them.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Lemma 2.2.1;
Riehl–Verity, Infinity category theory from scratch; Riehl, Homotopical categories: from model
categories to (∞,1)-categories, arXiv:1904.00886, Theorem 8.3.1.
Catalogue: ht-def-quasi-categorically-enriched-category-of-fibrant-objects. -/
@[nolint unusedArguments]
def QuasiCategoricallyEnrichedFibrantObject [QuasiCategoricallyEnrichedModelCategory C] :
    Type u := FibrantObject C

variable [QuasiCategoricallyEnrichedModelCategory C]

namespace QuasiCategoricallyEnrichedFibrantObject

/-- The category structure: that of the full subcategory of fibrant objects.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Lemma 2.2.1;
Riehl–Verity, Infinity category theory from scratch; Riehl, Homotopical categories: from model
categories to (∞,1)-categories, arXiv:1904.00886, Theorem 8.3.1.
Catalogue: ht-def-quasi-categorically-enriched-category-of-fibrant-objects. -/
instance instCategory : Category.{v} (QuasiCategoricallyEnrichedFibrantObject C) := by
  delta QuasiCategoricallyEnrichedFibrantObject; infer_instance

/-- The simplicial enrichment `Map(X, Y)` restricted from `C`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Lemma 2.2.1;
Riehl–Verity, Infinity category theory from scratch; Riehl, Homotopical categories: from model
categories to (∞,1)-categories, arXiv:1904.00886, Theorem 8.3.1.
Catalogue: ht-def-quasi-categorically-enriched-category-of-fibrant-objects. -/
instance instSimplicialCategory :
    SimplicialCategory (QuasiCategoricallyEnrichedFibrantObject C) := by
  delta QuasiCategoricallyEnrichedFibrantObject; infer_instance

/-- The weak equivalences: the maps that are weak equivalences in `C`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Lemma 2.2.1;
Riehl–Verity, Infinity category theory from scratch; Riehl, Homotopical categories: from model
categories to (∞,1)-categories, arXiv:1904.00886, Theorem 8.3.1.
Catalogue: ht-def-quasi-categorically-enriched-category-of-fibrant-objects. -/
instance instCategoryWithWeakEquivalences :
    CategoryWithWeakEquivalences (QuasiCategoricallyEnrichedFibrantObject C) := by
  delta QuasiCategoricallyEnrichedFibrantObject; infer_instance

/-- The fibrations: the maps that are fibrations in `C`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 531.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Lemma 2.2.1;
Riehl–Verity, Infinity category theory from scratch; Riehl, Homotopical categories: from model
categories to (∞,1)-categories, arXiv:1904.00886, Theorem 8.3.1.
Catalogue: ht-def-quasi-categorically-enriched-category-of-fibrant-objects. -/
instance instCategoryWithFibrations :
    CategoryWithFibrations (QuasiCategoricallyEnrichedFibrantObject C) := by
  delta QuasiCategoricallyEnrichedFibrantObject
  exact ⟨(fibrations C).inverseImage (ObjectProperty.ι _)⟩

end QuasiCategoricallyEnrichedFibrantObject

end HomotopicalAlgebra
