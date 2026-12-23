/-
The enriched category of presheaves on a small enriched category, its free cocompletion.
-/
import Canon.CategoryTheory.Enriched.FreeCocompletion

/-!
# The enriched presheaf category of a small enriched category

Let `V` be a closed symmetric monoidal category, enriched over itself, and `C` a small
`V`-category.  The free cocompletion of `C` is the enriched functor category `[Cᵒᵖ, V]`: its
objects are the `V`-functors from the opposite `V`-category of `C` to `V`, and the hom-object from
`F` to `G` is the enriched end `∫_c V(F c, G c)`.

`CategoryTheory.enrichedPresheafCategory V C` is this `V`-category, as a structure of
`V`-category on the type of `V`-functors `Cᵒᵖ ⥤ V`.  Its identities and its composition are the
morphisms into the ends whose components are the identities and the composition of `V`.
-/

universe w u

open CategoryTheory MonoidalCategory

attribute [local instance] MonoidalClosed.enrichedCategorySelf

namespace CategoryTheory

variable (V : Type u) [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
  [MonoidalClosed V] (C : Type w) [EnrichedCategory V C]

/-- The free cocompletion `Free(C) = [Cᵒᵖ, V]` of a small `V`-category `C`, for a closed symmetric
monoidal category `V` enriched over itself: the `V`-category whose objects are the `V`-functors
from the opposite `V`-category `Cᵒᵖ` to `V`, and whose hom-object from `F` to `G` is the enriched
end `∫_c V(F c, G c)`.  The identity of `F` is the morphism `𝟙 ⟶ ∫_c V(F c, F c)` with components
the identities of the `F c`, and the composition is the morphism
`∫_c V(F c, G c) ⊗ ∫_c V(G c, H c) ⟶ ∫_c V(F c, H c)` whose component at `c` is the composition of
`V` after the two projections to `c`.

Convention: instead of all small limits and colimits in `V`, only the existence of the ends `∫_c V(F c, G c)` is assumed; they exist when `V` has all small limits.

See more: cooke-excision-skein-categories p.35 -/
@[instance_reducible]
noncomputable def enrichedPresheafCategory
    [∀ F G : EnrichedFunctor V Cᵒᵖ V, HasEnrichedEnd F G] :
    EnrichedCategory V (EnrichedFunctor V Cᵒᵖ V) where
  Hom F G := enrichedEnd F G
  id F := FreeCocompletion.endLift (A := 𝟙_ V)
    { app := fun c => eId V (F.obj c)
      naturality := FreeCocompletion.id_naturality F }
  comp F G H := FreeCocompletion.endLift (A := enrichedEnd F G ⊗ enrichedEnd G H)
    { app := fun c => (enrichedEnd.π F G c ⊗ₘ enrichedEnd.π G H c) ≫ eComp V _ _ _
      naturality := FreeCocompletion.comp_naturality (A := enrichedEnd F G)
        (B := enrichedEnd G H) _ _ (enrichedNatTransYoneda F G).reprx.naturality
        (enrichedNatTransYoneda G H).reprx.naturality }
  id_comp F G := FreeCocompletion.enrichedEnd_ext fun c => by
    simp only [Category.assoc, FreeCocompletion.endLift_π, Category.id_comp]
    exact FreeCocompletion.unit_left_aux _ (enrichedEnd.π F F c) (enrichedEnd.π F G c)
      (FreeCocompletion.endLift_π _ c)
  comp_id F G := FreeCocompletion.enrichedEnd_ext fun c => by
    simp only [Category.assoc, FreeCocompletion.endLift_π, Category.id_comp]
    exact FreeCocompletion.unit_right_aux _ (enrichedEnd.π F G c) (enrichedEnd.π G G c)
      (FreeCocompletion.endLift_π _ c)
  assoc F G H K := FreeCocompletion.enrichedEnd_ext fun c => by
    simp only [Category.assoc, FreeCocompletion.endLift_π]
    exact FreeCocompletion.assoc_aux (enrichedEnd.π F G c) (enrichedEnd.π G H c)
      (enrichedEnd.π H K c) _ (enrichedEnd.π F H c) (FreeCocompletion.endLift_π _ c) _
      (enrichedEnd.π G K c) (FreeCocompletion.endLift_π _ c)

end CategoryTheory
