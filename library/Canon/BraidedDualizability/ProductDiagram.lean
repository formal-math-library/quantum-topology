/-
Diagrams of bimodule functors and bimodule transformations on Deligne–Kelly products of bimodule
categories.
-/
import Canon.PrTensor.ExternalProduct

/-!
# Product diagrams

The monoidal product of the Morita 4-category of braided tensor categories of Brochier,
Jordan and Snyder multiplies 3-morphisms and 4-morphisms as in `Pr`: functors and natural
transformations on Deligne–Kelly products. So the product does not see centered structures,
and is defined here for bimodule categories.

* `BraidedDualizability.IsProductDiagram E E' Φ₁ Φ₂ Φ₃`: the diagram `Φ₃` of bimodule
  functors between two products of bimodule categories, and of bimodule transformations
  between these functors, is the product of the diagrams `Φ₁` and `Φ₂` on the factors.

As for composites (`PrTensor.BimodCatB.IsInducedDiagram`), the relation is stated for
diagrams, because a product of two functors is determined up to isomorphism only. For
centered bimodules the diagrams are those of the underlying bimodule functors and `E`, `E'`
are the underlying presentations of the products of centered bimodules.
-/

namespace BraidedDualizability

open CategoryTheory PrTensor

universe u

variable {k : Type u} [Field k] {A₁ A₂ A B₁ B₂ B : TensCat k} {TA : TensCat.Product A₁ A₂ A}
  {TB : TensCat.Product B₁ B₂ B} {M N : BimodCatB A₁ B₁} {M' N' : BimodCatB A₂ B₂}
  {Q R : BimodCatB A B}

/-- The diagram `Φ₃` of bimodule functors `Q ⟶ R` and bimodule transformations between them
is the Deligne–Kelly product of the diagrams `Φ₁`, of bimodule functors `M ⟶ N`, and `Φ₂`,
of bimodule functors `M' ⟶ N'`; the three are functors from one category `J`, and `E`
presents `Q` as the product `M ⊠ M'`, `E'` presents `R` as `N ⊠ N'`. There is one family of
isomorphisms `e j m m' : Φ₃ j (m ⊠ m') ≅ Φ₁ j m ⊠ Φ₂ j m'`, for the objects `j` of `J`,
such that for every morphism `s : i ⟶ j` of `J` the transformation `Φ₃ s` is the product of
`Φ₁ s` and `Φ₂ s` through `e i` and `e j`. In particular each functor `Φ₃ j` is a product of
`Φ₁ j` and `Φ₂ j`, as the identity of `j` shows.

This is the monoidal product of 3-morphisms and of 4-morphisms of the Morita theory of
braided tensor categories, taken on the underlying bimodule functors, as it is in `Pr`.

Convention: a relation, not a chosen functor, as the product of two functors is unique up to isomorphism only; stated for diagrams of any shape `J`, one family of isomorphisms serving every transformation of the diagram; a constant diagram gives `PrTensor.BimodCatB.IsProductFunctor`.

See more: brochier-jordan-snyder-dualizability p.44 -/
def IsProductDiagram (E : BimodCatB.ExternalProduct M M' TA TB Q)
    (E' : BimodCatB.ExternalProduct N N' TA TB R) {J : Type*} [Category J] (Φ₁ : J ⥤ (M ⟶ N))
    (Φ₂ : J ⥤ (M' ⟶ N')) (Φ₃ : J ⥤ (Q ⟶ R)) : Prop :=
  ∃ e : ∀ j : J, BimodCatB.ProductComparison E E' (Φ₁.obj j) (Φ₂.obj j) (Φ₃.obj j),
    ∀ {i j : J} (s : i ⟶ j),
      BimodCatB.IsProductTransformation E E' (e i) (e j) (Φ₁.map s) (Φ₂.map s) (Φ₃.map s)

end BraidedDualizability
