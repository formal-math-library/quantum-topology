import Canon.InfinityCat.BiCocontinuousFunctors
import Canon.InfinityCat.CocontinuousFunctors
import Canon.InfinityCat.PresentableCategory

/-!
# Tensor products of presentable infinity-categories

The tensor product of presentable infinity-categories `C` and `D` is the universal recipient of
functors `C × D ⟶ E` that preserve small colimits separately in each variable.

## Main definitions

* `InfinityCat.IsPresentableTensorProduct P`: the functor `P : C × D ⟶ T` exhibits `T` as the
  tensor product of `C` and `D`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {C D T : SSet.{u}}

/-- A functor `P : C × D ⟶ T` *exhibits `T` as the tensor product of the presentable
infinity-categories `C` and `D`* if `T` is presentable, `P` preserves small colimits separately
in each variable, and for every presentable infinity-category `E` composition with `P` restricts
to an equivalence from the infinity-category of colimit-preserving functors `T ⟶ E` to that of
functors `C × D ⟶ E` preserving small colimits separately in each variable.

See more: lurie-ha p.714 ; lurie-ha p.712
Convention: small means w-small; E ranges over presentable quasicategories of the universe u of C, D and T (the source's large is u = w + 1); C and D may be any simplicial sets, presentable ∞-categories in the source. -/
def IsPresentableTensorProduct (P : C ⊗ D ⟶ T) : Prop :=
  (∃ _ : T.Quasicategory, IsPresentable.{w} T) ∧ PreservesColimitsInEachVariable.{w} P ∧
    ∀ (E : SSet.{u}) (_ : E.Quasicategory), IsPresentable.{w} E →
      ∃ R : (cocontinuousFunctors.{w} T E : SSet.{u}) ⟶ biCocontinuousFunctors.{w} C D E,
        R ≫ (biCocontinuousFunctors.{w} C D E).ι =
            (cocontinuousFunctors.{w} T E).ι ≫ (MonoidalClosed.pre P).app E ∧
          IsEquivalence R

end InfinityCat
