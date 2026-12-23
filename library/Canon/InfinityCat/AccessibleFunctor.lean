import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations

/-!
# Accessible functors

A functor is accessible when, for some regular cardinal `κ`, it carries colimits of small
`κ`-filtered diagrams to colimits.

## Main definitions

* `InfinityCat.IsAccessibleFunctor F`: the functor `F` is accessible.
-/

universe w u

open CategoryTheory Simplicial

namespace InfinityCat

/-- A map `F : C ⟶ D` is accessible if there is a regular cardinal `κ` of the universe `w` such
that `F` is `κ`-continuous: it sends every colimit cocone under a small `κ`-filtered diagram in
`C` to a colimit cocone.

See more: lurie-htt p.443
Convention: small means w-small; C is not asked to be accessible, the definition being used for accessible C. -/
def IsAccessibleFunctor {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
  ∃ κ : Cardinal.{w}, κ.IsRegular ∧
    ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ C)
      (c : (SSet.coconeSpace p) _⦋0⦌),
      SSet.IsCardinalFiltered.{w} κ K → SSet.IsColimitCocone c → SSet.MapsToColimit F c

end InfinityCat
