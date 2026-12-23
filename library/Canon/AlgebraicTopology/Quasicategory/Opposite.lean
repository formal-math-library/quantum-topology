import Mathlib.AlgebraicTopology.SimplicialObject.Op
import Mathlib.CategoryTheory.Products.Basic

universe u v

open CategoryTheory

namespace CategoryTheory.SimplicialObject

variable (C : Type u) [Category.{v} C]

/-- The `vert-op` involution `E ↦ E^{vert-op}` of bisimplicial objects `Δᵒᵖ × Δᵒᵖ ⥤ C`: precompose
with `rev` on the first (vertical) factor of `Δᵒᵖ`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.1.6, p. 450.
Catalogue: rt-def-vert-op-horiz-op-vert-horiz-op-involutions-bisimplicial-spac. -/
def vertOpFunctor : (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ C) ⥤
    (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ C) :=
  (Functor.whiskeringLeft _ _ C).obj (SimplexCategory.rev.op.prod (𝟭 _))

/-- The `horiz-op` involution `E ↦ E^{horiz-op}` of bisimplicial objects: precompose with `rev` on
the second (horizontal) factor of `Δᵒᵖ`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.1.6, p. 450.
Catalogue: rt-def-vert-op-horiz-op-vert-horiz-op-involutions-bisimplicial-spac. -/
def horizOpFunctor : (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ C) ⥤
    (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ C) :=
  (Functor.whiskeringLeft _ _ C).obj ((𝟭 _).prod SimplexCategory.rev.op)

/-- The `vert&horiz-op` involution of bisimplicial objects: the composite of `vert-op` and
`horiz-op`, reversing both factors of `Δᵒᵖ`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.1.6, p. 450.
Catalogue: rt-def-vert-op-horiz-op-vert-horiz-op-involutions-bisimplicial-spac. -/
def vertHorizOpFunctor : (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ C) ⥤
    (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ C) :=
  vertOpFunctor C ⋙ horizOpFunctor C

/-- The `reflect` involution `E ↦ E^{reflect}` of bisimplicial objects,
`(E^{reflect})_{m,n} = E_{n,m}`: precompose with the functor swapping the two factors of
`Δᵒᵖ × Δᵒᵖ`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §4.1.5, p. 450.
Catalogue: rt-def-reflect-involution-bisimplicial-spaces. -/
def reflectFunctor : (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ C) ⥤
    (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ C) :=
  (Functor.whiskeringLeft _ _ C).obj (Prod.swap _ _)

end CategoryTheory.SimplicialObject
