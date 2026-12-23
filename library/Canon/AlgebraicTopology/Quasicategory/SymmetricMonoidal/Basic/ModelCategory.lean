import Canon.AlgebraicTopology.ModelCategory.Monoidal
import Canon.CategoryTheory.Monoidal.Symmetric.Lax

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

noncomputable section

namespace HomotopicalAlgebra

/-- A *symmetric monoidal model category*: a closed symmetric monoidal model category with `⊗` a
left Quillen bifunctor and, for `q : Q ⟶ 𝟙_` a cofibrant replacement and `X` cofibrant,
`Q ⊗ X ⟶ 𝟙_ ⊗ X ≅ X` a weak equivalence.
See more: Nikolaus–Scholze, On topological cyclic homology, p. 134, prose.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 16.4.7.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 4.4.9; Lenz, G-global homotopy theory and algebraic K-theory, arXiv:2012.12676; Rognes,
Spectral Sequences.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 16.4.7(i).
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 4.4.9; Lenz, G-global homotopy theory and algebraic K-theory, arXiv:2012.12676; Rognes,
Spectral Sequences.
Original citation: Riehl, Categorical Homotopy Theory, Definition 11.4.6.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 4.4.9; Lenz, G-global homotopy theory and algebraic K-theory, arXiv:2012.12676; Rognes,
Spectral Sequences.
Catalogue: ht-def-symmetric-monoidal-model-category. -/
class SymmetricMonoidalModelCategory (C : Type*) [Category C] [MonoidalCategory C]
    [SymmetricCategory C] [MonoidalClosed C] [ModelCategory C] : Prop
    extends MonoidalModelCategory C where
  /-- The unit axiom. -/
  unit_axiom ⦃Q : C⦄ (q : Q ⟶ 𝟙_ C) [IsCofibrant Q] [WeakEquivalence q] (X : C)
    [IsCofibrant X] : WeakEquivalence (q ▷ X)

end HomotopicalAlgebra
