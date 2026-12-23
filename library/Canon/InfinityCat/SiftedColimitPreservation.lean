import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.InfinityCat.Cofinal

/-!
# Preservation of sifted colimits

A functor preserves sifted colimits if it carries colimit cocones of small sifted diagrams to
colimit cocones.

## Main definitions

* `InfinityCat.PreservesSiftedColimits F`.
-/

universe w u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- A map `F` of simplicial sets *preserves small sifted colimits* if it carries every colimit
cocone of a diagram indexed by a small sifted simplicial set to a colimit cocone.

See more: lurie-htt p.528 ; lurie-htt p.524
See more: lurie-htt p.66
Convention: small means `w`-small, the simplicial sets being of any size; that the domain has these colimits is not part of the condition. -/
def PreservesSiftedColimits {X Y : SSet.{u}} (F : X ⟶ Y) : Prop :=
  ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), IsSifted K →
    ∀ (p : K ⟶ X) (c : (SSet.coconeSpace p) _⦋0⦌), SSet.IsColimitCocone c →
      SSet.MapsToColimit F c

end InfinityCat
