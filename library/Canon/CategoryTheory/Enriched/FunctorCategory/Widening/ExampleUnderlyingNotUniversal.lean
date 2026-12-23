import Canon.CategoryTheory.Enriched.FunctorCategory.Widening.CoendCofork
import Canon.CategoryTheory.Enriched.FunctorCategory.Sanity

open CategoryTheory MonoidalCategory Opposite

namespace CategoryTheory.FunctorTensorProductExample

open scoped MonoidalClosed

/-- There are a braided closed monoidal category `V`, `V`-categories `D` (nonempty) and `M`,
a weight `G : Dᵒᵖ ⇒ V`, a `V`-functor `F : D ⇒ M` and a `V`-cowedge from `G` and `F` that is
universal in the underlying category of `M` but is not universal: the enriched functor tensor
product's universal property is strictly weaker than the weighted colimit's.
Original citation: Riehl, Categorical Homotopy Theory, Definition 7.4.1.
See more: Kelly, Schmitt, Notes on enriched categories with colimits of some class,
arXiv:math/0501383, §2, (2.2).
Catalogue: ht-def-functor-tensor-product-coend. -/
theorem exists_isUnderlyingUniversal_not_isUniversal :
    ∃ (V : Type 1) (_ : Category.{0} V) (_ : MonoidalCategory V) (_ : BraidedCategory V)
      (_ : MonoidalClosed V) (D : Type) (_ : EnrichedCategory V D) (M : Type)
      (_ : EnrichedCategory V M) (G : EnrichedFunctor V Dᵒᵖ V) (F : EnrichedFunctor V D M)
      (c : EnrichedCowedge G F),
      Nonempty D ∧ c.IsUnderlyingUniversal ∧ ¬ c.IsUniversal := by
  obtain ⟨D, iD, M, iM, G, F, c, hD, hu, hn⟩ :=
    EnrichedSanity.exists_underlying_not_isUniversal_pairType
  exact ⟨Discrete Bool ⥤ Type, inferInstance, inferInstance, inferInstance, inferInstance,
    D, iD, M, iM, G, F, c, hD, hu, hn⟩

end CategoryTheory.FunctorTensorProductExample
