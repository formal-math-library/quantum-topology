/-
Adjunctions and adjoint equivalences between infinity-categories.
-/
import Canon.InfinityCat.Equivalence
import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory

/-!
# Adjunctions between infinity-categories

An adjunction between quasicategories is given by two functors, a unit and a counit, subject
to the two triangle equalities, which hold up to homotopy; it is an adjoint equivalence when
the unit and the counit are invertible.

## Main definitions

* `InfinityCat.Adjunction F G`: the adjunctions with left adjoint `F` and right adjoint `G`.
* `InfinityCat.Adjunction.IsAdjointEquivalence`: the unit and the counit of the adjunction
  are invertible natural transformations.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {C D : SSet.QCat.{u}}

/-- An *adjunction* between the quasicategories `C` and `D`, with left adjoint the functor
`F : C ⟶ D` and right adjoint the functor `G : D ⟶ C`.  It consists of

* a unit, a natural transformation from the identity of `C` to `F` followed by `G`, given as a
  map `C × Δ[1] ⟶ C` that restricts to the identity over the vertex `0` of `Δ[1]` and to
  `F ≫ G` over the vertex `1`;
* a counit, a natural transformation from `G` followed by `F` to the identity of `D`, given as
  a map `D × Δ[1] ⟶ D` that restricts to `G ≫ F` over `0` and to the identity over `1`;

such that the two triangle equalities hold in the homotopy categories of the quasicategories
of functors: the composite of the unit whiskered with `F` (from `F` to `F ≫ G ≫ F`) and the
counit whiskered with `F` (from `F ≫ G ≫ F` to `F`) is the identity transformation of `F`,
and the composite of the unit whiskered with `G` and the counit whiskered with `G` is the
identity transformation of `G`.  A composite of natural transformations is witnessed by a
`2`-simplex of the simplicial set of functors, that is, by a map from the product with `Δ[2]`
whose faces opposite to the vertices `2`, `0` and `1` are the first transformation, the second
transformation and their composite.

Original citation: Riehl (2014), Categorical homotopy theory, p.273; Riehl, Verity (2022), Elements of ∞-Category Theory, p.54.
See more: Riehl, Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Definition 4.0.1;
Riehl, Verity, Homotopy coherent adjunctions and the formal theory of monads, arXiv:1310.8279, 1.1
Convention: the unit and the counit are maps from the products with Δ[1], representatives of the 2-cells of the homotopy 2-category of quasicategories; the triangle equalities, equalities of 2-cells, are witnessed by maps from the products with Δ[2]. -/
structure Adjunction (F : C ⟶ D) (G : D ⟶ C) where
  /-- The unit of the adjunction, a natural transformation from the identity to `F ≫ G`. -/
  unit : C.obj ⊗ Δ[1] ⟶ C.obj
  /-- The counit of the adjunction, a natural transformation from `G ≫ F` to the identity. -/
  counit : D.obj ⊗ Δ[1] ⟶ D.obj
  /-- The unit starts at the identity of `C`. -/
  ι₀_unit : ι₀ ≫ unit = 𝟙 C.obj
  /-- The unit ends at `F` followed by `G`. -/
  ι₁_unit : ι₁ ≫ unit = F.hom ≫ G.hom
  /-- The counit starts at `G` followed by `F`. -/
  ι₀_counit : ι₀ ≫ counit = G.hom ≫ F.hom
  /-- The counit ends at the identity of `D`. -/
  ι₁_counit : ι₁ ≫ counit = 𝟙 D.obj
  /-- The triangle equality for the left adjoint: the unit whiskered with `F` followed by the
  counit whiskered with `F` is homotopic to the identity transformation of `F`. -/
  left_triangle : ∃ σ : C.obj ⊗ Δ[2] ⟶ D.obj,
    (C.obj ◁ stdSimplex.δ 2) ≫ σ = unit ≫ F.hom ∧
      (C.obj ◁ stdSimplex.δ 0) ≫ σ = (F.hom ▷ Δ[1]) ≫ counit ∧
      (C.obj ◁ stdSimplex.δ 1) ≫ σ = fst C.obj Δ[1] ≫ F.hom
  /-- The triangle equality for the right adjoint: the unit whiskered with `G` followed by the
  counit whiskered with `G` is homotopic to the identity transformation of `G`. -/
  right_triangle : ∃ τ : D.obj ⊗ Δ[2] ⟶ C.obj,
    (D.obj ◁ stdSimplex.δ 2) ≫ τ = (G.hom ▷ Δ[1]) ≫ unit ∧
      (D.obj ◁ stdSimplex.δ 0) ≫ τ = counit ≫ G.hom ∧
      (D.obj ◁ stdSimplex.δ 1) ≫ τ = fst D.obj Δ[1] ≫ G.hom

/-- An adjunction between quasicategories is an *adjoint equivalence* if its unit and its
counit are invertible natural transformations: every component edge of the unit is invertible
in `C`, and every component edge of the counit is invertible in `D`.  The two functors are
then inverse equivalences, and the invertible transformations between their composites and
the identities satisfy the triangle equalities.

Original citation: Riehl (2014), Categorical homotopy theory, p.274; Riehl, Verity (2022), Elements of ∞-Category Theory, p.59.
See more: Johnson, Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 6.2.1
Convention: a natural transformation is invertible when each of its component edges is invertible; between quasicategories this is the same as being an isomorphism in the homotopy category of the quasicategory of functors. -/
def Adjunction.IsAdjointEquivalence {F : C ⟶ D} {G : D ⟶ C} (adj : Adjunction F G) : Prop :=
  IsInvertibleTransformation adj.unit ∧ IsInvertibleTransformation adj.counit

end InfinityCat
