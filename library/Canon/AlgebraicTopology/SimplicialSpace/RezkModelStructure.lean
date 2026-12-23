/-
The Rezk model structure on Δ-spaces (the complete Segal space model structure).
-/
import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.GeneratingSets

/-!
# The Rezk model structure on Δ-spaces

A Δ-space is a simplicial presheaf on the simplex category `Δ`, that is, a functor from
`SimplexCategoryᵒᵖ` to simplicial sets. The Rezk model structure on Δ-spaces, also called the
complete Segal space model structure, is the left Bousfield localization of the injective model
structure (which is the Reedy model structure) at the Segal maps
`φ_{a,b} : Y_[a] ⊔_{Y_[0]} Y_[b] ⟶ Y_[a+b]` and the completeness map `x : E ⟶ Y_[0]`.

## Main definitions

* `CategoryTheory.SimplicialPresheaf.rezkModelStructure`: the cofibrations, the weak
  equivalences and the fibrations of the Rezk model structure.
-/

namespace CategoryTheory

open Limits Opposite Simplicial

namespace SimplicialPresheaf

/-- The **Rezk model structure** on Δ-spaces (the complete Segal space model structure), as the
triple of its cofibrations, its weak equivalences and its fibrations, in this order. It is the
left Bousfield localization of the injective model structure on simplicial presheaves on `Δ`
(the same as the Reedy model structure) at the set `S` of the Segal maps
`φ_{a,b} : Y_[a] ⊔_{Y_[0]} Y_[b] ⟶ Y_[a+b]`, for all `a` and `b`, together with the completeness
map `x : E ⟶ Y_[0]`. Here `Y_[n]` is the representable presheaf of `[n]`, levelwise discrete, the
pushout is formed along the last vertex of `[a]` and the first vertex of `[b]`, and `E` is the
nerve of the groupoid with two objects and exactly one morphism between any two of them.

* The cofibrations are those of the injective model structure: the objectwise monomorphisms.
* The weak equivalences are the `S`-local equivalences: the maps `f` such that `Map(f, Z)` is a
  weak equivalence of simplicial sets for every injectively fibrant Δ-space `Z` for which
  `Map(s, Z)` is a weak equivalence for all `s` in `S`.
* The fibrations are the maps with the right lifting property against the cofibrations that
  are weak equivalences.

See more: grady-pavlov-extended-field-theories-local p.10
See more: grady-pavlov-extended-field-theories-local p.9
Convention: the model structure is given by its three classes of maps, which determine it; that they satisfy the axioms of a model category (the existence of the localization) is a theorem of the source and is not part of this definition. -/
def rezkModelStructure :
    MorphismProperty (SimplexCategoryᵒᵖ ⥤ SSet.{0}) ×
      MorphismProperty (SimplexCategoryᵒᵖ ⥤ SSet.{0}) ×
      MorphismProperty (SimplexCategoryᵒᵖ ⥤ SSet.{0}) :=
  (injectiveCofibrations SimplexCategoryᵒᵖ, localWeakEquivalences completeSegalMaps,
    localFibrations completeSegalMaps)

end SimplicialPresheaf

end CategoryTheory
