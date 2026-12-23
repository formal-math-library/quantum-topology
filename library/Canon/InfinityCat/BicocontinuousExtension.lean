import Canon.InfinityCat.EquivalentFunctors
import Canon.InfinityCat.StableRelativeTensor

/-!
# Extensions of functors of two variables that preserve colimits in each variable

A functor of two variables on small infinity-categories extends to their Ind-categories by a
functor that preserves colimits in each variable.

## Main definitions

* `InfinityCat.IsBicocontinuousExtension j k m e`: `e` is such an extension of `m` along `j`, `k`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- A functor `e : A × B ⟶ E` *extends* `m : X × Y ⟶ E` along `j : X ⟶ A` and `k : Y ⟶ B`
continuously in each variable when it preserves small colimits in each variable and its
restriction along `j × k` is naturally equivalent to `m`.

See more: gaitsgory-rozenblyum-vol1 p.104
Convention: an extension is given by these properties; along Ind-completions of small stable categories it is, for biexact `m`, the left Kan extension of the source, which is unique up to equivalence; small means `w`-small. -/
def IsBicocontinuousExtension {X Y A B E : SSet.{u}} (j : X ⟶ A) (k : Y ⟶ B) (m : X ⊗ Y ⟶ E)
    (e : A ⊗ B ⟶ E) : Prop :=
  PreservesColimitsInEachVariable.{w} e ∧ AreEquivalentFunctors ((j ⊗ₘ k) ≫ e) m

end InfinityCat
