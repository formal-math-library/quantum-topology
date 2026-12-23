import Mathlib.CategoryTheory.Category.Basic

/-!
# Categories with finite products, by finite lists of objects

`CategoryTheory.Limits.HasFiniteListProducts C` says that every finite list `G₁, …, Gₙ` of
objects of the category `C`, the empty list included, has a product: an object with one
projection to each `Gᵢ` through which every family of morphisms `H ⟶ Gᵢ` factors in exactly one
way.

Mathlib states the same property through limit cones over discrete diagrams
(`CategoryTheory.Limits.HasFiniteProducts`); the tests of this file prove that the two agree.
-/

universe v u

namespace CategoryTheory.Limits

/-- A category `C` has finite products when, for every natural number `n` and every list
`G 0, …, G (n - 1)` of `n` objects of `C`, there are an object `P` and morphisms
`p i : P ⟶ G i`, one for each `i`, such that for every object `H` with morphisms
`f i : H ⟶ G i` exactly one morphism `u : H ⟶ P` satisfies `u ≫ p i = f i` for every `i`.
For `n = 0` the list is empty and the condition says that `C` has a terminal object.

Original citation: Poonen (2017), Rational points on varieties, p.130.
See more: Leinster, Basic Category Theory, arXiv:1612.09375, Definition 5.1.7 with I finite; Perrone,
Notes on Category Theory, arXiv:1912.10642, Definition 3.2.4; Sharifi, Abstract Algebra, Definition
9.4.7 -/
def HasFiniteListProducts (C : Type u) [Category.{v} C] : Prop :=
  ∀ (n : ℕ) (G : Fin n → C), ∃ (P : C) (p : ∀ i, P ⟶ G i),
    ∀ (H : C) (f : ∀ i, H ⟶ G i), ∃! u : H ⟶ P, ∀ i, u ≫ p i = f i

end CategoryTheory.Limits
