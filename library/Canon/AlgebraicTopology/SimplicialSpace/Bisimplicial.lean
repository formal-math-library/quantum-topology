import Canon.Topology.Category.CompactlyGenerated.Equivariant
import Canon.AlgebraicTopology.SimplicialSpace.GeometricRealization
import Canon.AlgebraicTopology.ModelCategory.Equivariant.Basic
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Functor.Currying

universe v u₁ u w

open CategoryTheory Limits Opposite Simplicial

namespace CategoryTheory

/-- A bisimplicial object in `C`: a functor `Z : Δᵒᵖ × Δᵒᵖ ⥤ C`, `([m], [n]) ↦ Z_{m,n}`,
contravariant in each variable; the first (horizontal) variable is `m`, the second (vertical) `n`.
See more: Schwede, Global homotopy theory, §A, unnumbered (p. 723, prose, preceding (A.36)).
Catalogue: ht-def-bisimplicial-space. -/
abbrev BisimplicialObject (C : Type u₁) [Category.{v} C] : Type _ :=
  SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ C

/-- A bisimplicial k-space: a functor `Z : Δᵒᵖ × Δᵒᵖ ⥤ K` into the category `K` of k-spaces
(Mathlib's `CompactlyGenerated`); every `Z_{m,n}` is a k-space.
See more: Schwede, Global homotopy theory, §A, unnumbered (p. 723, prose, preceding (A.36)).
Catalogue: ht-def-bisimplicial-space. -/
abbrev BisimplicialKSpace : Type _ :=
  BisimplicialObject CompactlyGenerated.{u, w}

namespace BisimplicialObject

/-- The diagonal simplicial object `diag Z = Z ∘ Δ` of a bisimplicial object, the composite of the
diagonal functor `Δᵒᵖ ⥤ Δᵒᵖ × Δᵒᵖ` with `Z`: `(diag Z)_n = Z_{n,n}` and `θ` acts by `Z(θ, θ)`.
See more: Schwede, Global homotopy theory, §A, unnumbered (p. 723, prose, preceding (A.36)).
Catalogue: ht-def-diagonal-of-a-bisimplicial-space. -/
def diagonal (C : Type u₁) [Category.{v} C] : BisimplicialObject C ⥤ SimplicialObject C :=
  (Functor.whiskeringLeft _ _ C).obj (Functor.diag SimplexCategoryᵒᵖ)

/-- The iterated realization `|Z|^it = |[m] ↦ |∂_m Z||` of a bisimplicial space: each horizontal
slice `∂_m Z = Z(m, -)` is realized in the vertical direction, and the simplicial space
`[m] ↦ |∂_m Z|` is realized in the horizontal direction. Functorial in `Z`.
See more: Schwede, Global homotopy theory, (A.36).
Catalogue: ht-con-iterated-geometric-realization-of-a-bisimplicial-space. -/
noncomputable def iteratedRealization : BisimplicialObject TopCat.{u} ⥤ TopCat.{u} :=
  Functor.curry ⋙ (Functor.whiskeringRight _ _ _).obj SimplicialObject.geometricRealization ⋙
    SimplicialObject.geometricRealization

end BisimplicialObject

namespace SimplicialObject

/-- The levelwise singular complex `Sing ∘ X : [n] ↦ Sing(X_n)` of a simplicial space, a simplicial
simplicial set (a bisimplicial set: its `(n, k)`-simplices are the continuous maps `Δ^k → X_n`).
See more: Schwede, Global homotopy theory, §A, p. 730, unnumbered.
Catalogue: ht-con-levelwise-singular-complex-and-realization-of-a-simplicial-t. -/
noncomputable def levelwiseSingular : SimplicialObject TopCat.{u} ⥤ SimplicialObject SSet.{u} :=
  (Functor.whiskeringRight _ _ _).obj TopCat.toSSet

/-- The simplicial space `|-| ∘ Sing ∘ X : [n] ↦ |Sing(X_n)|`, realizing each `Sing(X_n)`.
See more: Schwede, Global homotopy theory, §A, p. 730, unnumbered.
Catalogue: ht-con-levelwise-singular-complex-and-realization-of-a-simplicial-t. -/
noncomputable def levelwiseSingularRealization :
    SimplicialObject TopCat.{u} ⥤ SimplicialObject TopCat.{u} :=
  (Functor.whiskeringRight _ _ _).obj (TopCat.toSSet ⋙ SSet.toTop)

/-- The morphism of simplicial spaces `ε_X : |-| ∘ Sing ∘ X ⟶ X` assembled from the counits
`ε_{X_n} : |Sing(X_n)| → X_n`, `[f, t] ↦ f(t)`, of the adjunction `|-| ⊣ Sing` (Mathlib's
`sSetTopAdj.counit`, natural in the space, hence compatible with the simplicial operators).
See more: Schwede, Global homotopy theory, §A, p. 731, unnumbered.
See more: May, A concise course in algebraic topology, §16.2, unnumbered, prose.
Catalogue: ht-con-counit-of-the-geometric-realization-singular-complex-adjunct. -/
noncomputable def singularRealizationCounit (X : SimplicialObject TopCat.{u}) :
    X ⋙ TopCat.toSSet ⋙ SSet.toTop ⟶ X :=
  Functor.whiskerLeft X sSetTopAdj.counit

variable {G : Type w} [Group G]

/-- The fixed points `X^G` of a simplicial G-space `X : Δᵒᵖ ⥤ GT`: the simplicial space
`Δᵒᵖ ⥤ GT ⥤ T` taking `G`-fixed points levelwise, `(X^G)_n = (X_n)^G`, with `(-)^G` the
fixed-point functor `Action.fixedPointsFunctor TopCat ⊤` (the limit of `X_n : BG ⥤ T`).
See more: Schwede, Global homotopy theory, p. 739, prose.
Catalogue: ht-not-fixed-points-of-a-simplicial-g-space. -/
noncomputable def fixedPoints (X : SimplicialObject (Action TopCat.{u} G)) :
    SimplicialObject TopCat.{u} :=
  X ⋙ Action.fixedPointsFunctor TopCat ⊤

/-- The inclusion `X^G ⟶ X` of simplicial spaces, levelwise the limit projection
`(X_n)^G ⟶ X_n`.
See more: Schwede, Global homotopy theory, p. 739, prose.
Catalogue: ht-not-fixed-points-of-a-simplicial-g-space. -/
noncomputable def fixedPointsι (X : SimplicialObject (Action TopCat.{u} G)) :
    fixedPoints X ⟶ X ⋙ Action.forget TopCat.{u} G where
  app n := limit.π ((Action.fixedPointDiagram TopCat ⊤).obj (X.obj n)) (SingleObj.star _)
  naturality _ _ _ := limMap_π _ _

end SimplicialObject

end CategoryTheory
