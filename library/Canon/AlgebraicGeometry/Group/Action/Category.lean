import Canon.AlgebraicGeometry.Prestack.Truncation
import Canon.AlgebraicGeometry.Prestack.Truncation.SymmetricMonoidalLift
import Canon.CategoryTheory.Presentable.DGCategory.ProCompletion

universe v u'

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite Simplicial

namespace AlgebraicGeometry

/-- The nerve `N(Γ)` of a group as a one-object category, `N(Γ)_m = Γ^m`.
See more: gaitsgory-sheaves-of-categories, §2.5.1, prose.
Catalogue: rt-def-classifying-prestack. -/
abbrev groupNerve : GrpCat.{v} ⥤ SSet.{v} :=
  forget₂ GrpCat MonCat ⋙ MonCat.toCat ⋙ nerveFunctor

namespace Prestack

variable {C : Type u'} [Category.{v} C]

/-- The geometric realization `|X| ∈ PreStk` of a simplicial object `X` of `PreStk`: the
objectwise diagonal `|X|(S)_n = X_n(S)_n`, computing `colim_{Δᵒᵖ} X` in spaces.
See more: gaitsgory-sheaves-of-categories, §2.5.1, prose.
Catalogue: rt-def-classifying-prestack. -/
def realization : SimplicialObject (Cᵒᵖ ⥤ SSet.{v}) ⥤ (Cᵒᵖ ⥤ SSet.{v}) :=
  flipFunctor _ _ _ ⋙ (Functor.whiskeringRight _ _ _).obj
    (Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj (Functor.diag SimplexCategoryᵒᵖ) :
      (SimplexCategoryᵒᵖ ⥤ SSet.{v}) ⥤ SSet.{v})

/-- The standard simplicial object `B•G` of `PreStk`, functorial in the group object `G` (a
presheaf of simplicial groups): `(B_m G)(S)_n = N(G(S)_n)_m = G(S)_n^m`, the nerve in each degree
of `G`; a map `G → H` acts by the induced maps of nerves.
See more: gaitsgory-sheaves-of-categories, §2.5.1, prose.
Catalogue: rt-def-classifying-prestack. -/
def classifyingBarFunctor :
    (Cᵒᵖ ⥤ SimplicialObject GrpCat.{v}) ⥤ SimplicialObject (Cᵒᵖ ⥤ SSet.{v}) :=
  (Functor.whiskeringRight _ _ _).obj
    ((Functor.whiskeringRight _ _ _).obj groupNerve ⋙ flipFunctor _ _ _) ⋙ flipFunctor _ _ _

/-- The standard simplicial object `B•G` of `PreStk` of a group object `G` (a presheaf of
simplicial groups): `(B_m G)(S)_n = N(G(S)_n)_m = G(S)_n^m`, the nerve in each degree of `G`.
See more: gaitsgory-sheaves-of-categories, §2.5.1, prose.
Catalogue: rt-def-classifying-prestack. -/
abbrev classifyingBar (G : Cᵒᵖ ⥤ SimplicialObject GrpCat.{v}) :
    SimplicialObject (Cᵒᵖ ⥤ SSet.{v}) :=
  classifyingBarFunctor.obj G

/-- The classifying prestack `G ↦ BG := |B•G|`, functorial in the group object `G` of `PreStk`:
a map `G → H` induces `BG → BH`, compatibly with composition.
See more: gaitsgory-sheaves-of-categories, §2.5.1, prose.
Catalogue: rt-def-classifying-prestack. -/
def classifyingFunctor : (Cᵒᵖ ⥤ SimplicialObject GrpCat.{v}) ⥤ (Cᵒᵖ ⥤ SSet.{v}) :=
  classifyingBarFunctor ⋙ realization

/-- The classifying prestack `BG := |B•G| ∈ PreStk` of a group object `G` of `PreStk`:
`BG(S)_n = N(G(S)_n)_n`.
See more: gaitsgory-sheaves-of-categories, §2.5.1, prose.
Catalogue: rt-def-classifying-prestack. -/
abbrev classifying (G : Cᵒᵖ ⥤ SimplicialObject GrpCat.{v}) : Cᵒᵖ ⥤ SSet.{v} :=
  classifyingFunctor.obj G

end Prestack

end AlgebraicGeometry
