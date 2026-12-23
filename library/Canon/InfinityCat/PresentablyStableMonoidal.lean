import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.InfinityCat.PresentablyMonoidal

/-!
# Presentable stable symmetric monoidal infinity-categories

These are the symmetric monoidal infinity-categories that are commutative algebras among
presentable stable infinity-categories and colimit-preserving functors.

## Main definitions

* `InfinityCat.SymmetricMonoidalInfinityCategory.IsPresentablyStableSymmetricMonoidal`.
-/

universe w u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- A symmetric monoidal infinity-category is *presentably stable symmetric monoidal* if its
underlying infinity-category is presentable and stable and its tensor product preserves small
colimits separately in each variable.

See more: gaitsgory-rozenblyum-vol1 p.108
Convention: cocomplete is read as presentable, small means `w`-small, and the colimit-preservation is that of presentably symmetric monoidal infinity-categories. -/
def SymmetricMonoidalInfinityCategory.IsPresentablyStableSymmetricMonoidal
    (C : SymmetricMonoidalInfinityCategory.{u}) : Prop :=
  C.IsPresentablySymmetricMonoidal.{w} ∧
    SSet.IsStableCategory (underlying C.proj : SSet.{u})

end InfinityCat
