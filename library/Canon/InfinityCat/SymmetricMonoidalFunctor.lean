import Canon.InfinityCat.SymmetricMonoidalCategory

/-!
# Symmetric monoidal functors between symmetric monoidal infinity-categories

A symmetric monoidal infinity-category is given with a map from its total space to the nerve
of the category of pointed finite sets, a coCartesian fibration.  A symmetric monoidal functor
between two of them is a map of the total spaces over that nerve which preserves coCartesian
edges: the coCartesian edges over the maps `ρ^i` express that a family of objects goes to the
family of the images, and those over the other maps that tensor products and the unit go to
tensor products and the unit, up to equivalence.

## Main definitions

* `InfinityCat.SymmetricMonoidalInfinityCategory.IsSymmetricMonoidalFunctor`: a map of total
  spaces is a symmetric monoidal functor.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

namespace SymmetricMonoidalInfinityCategory

/-- A map `F` from the total space of a symmetric monoidal infinity-category `C₁` to the total
space of a symmetric monoidal infinity-category `C₂` is a *symmetric monoidal functor* from
`C₁` to `C₂` if `F` followed by the map of `C₂` to the nerve of the category of pointed finite
sets is the map of `C₁`, and `F` sends every edge that is coCartesian for the map of `C₁` to
an edge that is coCartesian for the map of `C₂`.  These are the two conditions of
`IsSymMonFunctor` on the maps of `C₁` and `C₂`.

See more: gaitsgory-rozenblyum-vol1 p.428
See more: gaitsgory-rozenblyum-vol1 p.427
See more: gaitsgory-rozenblyum-vol1 p.428
Convention: of the descriptions that the source gives, the one by the coCartesian fibrations over pointed finite sets is taken; a functor is a map of simplicial sets between the total spaces, and its compatibility with the projections is an equality of maps. -/
def IsSymmetricMonoidalFunctor (C₁ C₂ : SymmetricMonoidalInfinityCategory.{u})
    (F : C₁.total ⟶ C₂.total) : Prop :=
  IsSymMonFunctor C₁.proj C₂.proj F

end SymmetricMonoidalInfinityCategory

end InfinityCat
