import Canon.InfinityCat.StableRelativeTensor

/-!
# Functors of two variables that preserve colimits in each of them

## Main definitions

* `InfinityCat.biCocontinuousFunctors C D E`: the functors `C × D ⟶ E` that preserve small
  colimits separately in each variable, as a full subcategory of all functors.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- The infinity-category of functors of two variables from `C` and `D` to `E` that preserve
small colimits separately in each variable: the full subcategory of `Fun(C × D, E)` on those
functors.

See more: lurie-ha p.714
Convention: small means `w`-small; C, D and E are any simplicial sets of one universe. -/
noncomputable def biCocontinuousFunctors (C D E : SSet.{u}) :
    ((ihom (C ⊗ D)).obj E).Subcomplex :=
  fullSubcomplex _
    {x | PreservesColimitsInEachVariable.{w} ((homVertexEquiv (C ⊗ D) E).symm x)}

end InfinityCat
