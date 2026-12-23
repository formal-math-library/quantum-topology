import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.InfinityCat.BiCocontinuousFunctors
import Canon.InfinityCat.CocontinuousFunctors
import Canon.InfinityCat.PresentableCategory

/-!
# The tensor product of presentable stable infinity-categories

The tensor product of two presentable stable infinity-categories `C` and `D` receives a functor
of two variables, the exterior product `(c, d) ↦ c ⊠ d`, that preserves colimits in each variable
and through which every such functor to a presentable stable infinity-category factors uniquely
by a functor that preserves colimits.  It is given here by this property of the exterior product.

## Main definitions

* `InfinityCat.IsStableTensorProduct P`: the functor `P : C × D ⟶ T` exhibits `T` as the
  tensor product of `C` and `D` among presentable stable infinity-categories.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- A functor of two variables `P : C × D ⟶ T` *exhibits `T` as the tensor product of `C` and
`D` in presentable stable infinity-categories* if `T` is presentable and stable, `P` preserves
small colimits in each variable, and for every presentable stable `E` composition with `P` is an
equivalence from the colimit-preserving functors `T ⟶ E` to the functors `C × D ⟶ E` that
preserve small colimits in each variable.

See more: gaitsgory-rozenblyum-vol1 p.94 ; lurie-ha p.714
Convention: small means `w`-small and the test categories lie in the universe of `C` and `D`; exact and continuous is preserving small colimits, which is the same between cocomplete stable categories; C and D may be any simplicial sets, presentable and stable in the source. -/
def IsStableTensorProduct {C D T : SSet.{u}} (P : C ⊗ D ⟶ T) : Prop :=
  (∃ _ : T.Quasicategory, IsPresentable.{w} T) ∧ SSet.IsStableCategory T ∧
    PreservesColimitsInEachVariable.{w} P ∧
    ∀ (E : SSet.{u}) (_ : E.Quasicategory), IsPresentable.{w} E → SSet.IsStableCategory E →
      ∃ R : (cocontinuousFunctors.{w} T E : SSet.{u}) ⟶ biCocontinuousFunctors.{w} C D E,
        R ≫ (biCocontinuousFunctors.{w} C D E).ι =
            (cocontinuousFunctors.{w} T E).ι ≫ (MonoidalClosed.pre P).app E ∧
          IsEquivalence R

end InfinityCat
