import Canon.InfinityCat.SymmetricMonoidalCategory

/-!
# Non-unital right-lax symmetric monoidal functors

A symmetric monoidal infinity-category is given with a coCartesian fibration from its total
space to the nerve of the category of pointed finite sets.  A map of total spaces over that
nerve need not preserve coCartesian edges.  If it preserves those over the inert pointed maps,
under which every point of the target other than the base point has exactly one preimage, it
sends a family of objects to the family of the images, and it is called a non-unital right-lax
symmetric monoidal functor; the image of a tensor product then receives a map from the tensor
product of the images, which need not be an equivalence.

## Main definitions

* `InfinityCat.FinPtd.IsInert`, `InfinityCat.NFin.IsInertEdge`: inert pointed maps and the
  edges that they give.
* `InfinityCat.SymmetricMonoidalInfinityCategory.IsNonUnitalRightLaxFunctor`: a map of total
  spaces is a non-unital right-lax symmetric monoidal functor.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- A pointed map `f` from `{*, 1, …, m}` to `{*, 1, …, n}` is *inert* if every point of the
target other than the base point is the image of exactly one point of the source. -/
def FinPtd.IsInert {m n : FinPtd.{u}} (f : m ⟶ n) : Prop :=
  ∀ j : Fin n.card, ∃! i, f i = some j

/-- An edge of the nerve of the category of pointed finite sets is *inert* if the pointed map
that it is given by is inert. -/
def NFin.IsInertEdge (e : NFin.{u} _⦋1⦌) : Prop :=
  FinPtd.IsInert (ComposableArrows.hom e)

namespace SymmetricMonoidalInfinityCategory

/-- A map `F` from the total space of a symmetric monoidal infinity-category `C₁` to the total
space of a symmetric monoidal infinity-category `C₂` is a *non-unital right-lax symmetric
monoidal functor* from `C₁` to `C₂` if `F` followed by the map of `C₂` to the nerve of the
category of pointed finite sets is the map of `C₁`, and `F` sends to a coCartesian edge of
`C₂` every coCartesian edge of `C₁` whose image in the nerve of pointed finite sets is inert:
given by a pointed map under which each point of the target other than the base point has
exactly one preimage.  Nothing is asked of the coCartesian edges over the other pointed maps,
so that tensor products and the unit need not be preserved.

See more: gaitsgory-rozenblyum-vol1 p.428
See more: gaitsgory-rozenblyum-vol1 p.428
Convention: a functor is a map of simplicial sets between the total spaces, and its compatibility with the projections is an equality of maps; the inert pointed maps are those that the source defines, with exactly one preimage of every point other than the base point, the bijections among them. -/
def IsNonUnitalRightLaxFunctor (C₁ C₂ : SymmetricMonoidalInfinityCategory.{u})
    (F : C₁.total ⟶ C₂.total) : Prop :=
  F ≫ C₂.proj = C₁.proj ∧
    ∀ e : C₁.total _⦋1⦌, IsCoCartesianEdge C₁.proj e → NFin.IsInertEdge (C₁.proj.app _ e) →
      IsCoCartesianEdge C₂.proj (F.app _ e)

end SymmetricMonoidalInfinityCategory

end InfinityCat
