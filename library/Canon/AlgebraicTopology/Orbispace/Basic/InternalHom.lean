import Canon.AlgebraicTopology.Orbispace.Basic

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

noncomputable section

namespace SSet

/-- The *internal mapping orbispace* `Map_OS(Y, X)`: an orbispace `obj`, a product `Y × obj`
(a product cone of `OS` that is a limit in `h(OS)`), and an evaluation `ev : Y × obj → X`, such
that for every product `Y × Z`, `f ↦ ev ∘ (id × f)` is a bijection
`[Z, Map_OS(Y, X)] ≅ [Y × Z, X]` in `h(OS)`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Notation 3.4.1.
Catalogue: ht-not-internal-mapping-orbispace-map-os-y-x. -/
structure Orbispace.InternalHom (Y X : Orbispace.{u}) where
  /-- The orbispace `Map_OS(Y, X)`. -/
  obj : Orbispace.{u}
  /-- The product `Y × Map_OS(Y, X)` in `h(OS)`. -/
  prod : BinaryFan (hoObj Y) (hoObj obj)
  /-- `prod` is a product cone of `OS` in the ∞-categorical sense (`SSet.IsProductCone`): its
  image under every constant-diagram functor `OS ⟶ OS^K` is a limit in `h(OS^K)`. -/
  isProduct : IsProductCone prod
  /-- `prod` is a product in `h(OS)`. -/
  isLimit : IsLimit prod
  /-- The evaluation `ev : Y × Map_OS(Y, X) → X`. -/
  ev : prod.pt ⟶ hoObj X
  /-- The universal property: for every orbispace `Z` and every ∞-categorical product
  `c = Y × Z`, `f ↦ ev ∘ (id × f)` is a bijection `[Z, Map_OS(Y, X)] ≅ [Y × Z, X]` in `h(OS)`. -/
  bijective (Z : Orbispace.{u}) (c : BinaryFan (hoObj Y) (hoObj Z)) : IsProductCone c →
    Function.Bijective fun f : hoObj Z ⟶ hoObj obj =>
      isLimit.lift (BinaryFan.mk c.fst (c.snd ≫ f)) ≫ ev

end SSet
