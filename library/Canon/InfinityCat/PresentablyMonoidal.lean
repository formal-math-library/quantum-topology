import Canon.InfinityCat.StableRelativeTensor
import Canon.InfinityCat.UnitAndTensor

/-!
# Presentably symmetric monoidal infinity-categories

A symmetric monoidal infinity-category is presentably symmetric monoidal if its underlying
infinity-category is presentable and its tensor product preserves small colimits separately in
each variable.

## Main definitions

* `InfinityCat.SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory

namespace InfinityCat

/-- A symmetric monoidal infinity-category is *presentably symmetric monoidal* if its
underlying infinity-category is presentable and its tensor product preserves small colimits
separately in each variable.

See more: gepner-haugseng-enriched p.22
Convention: small means `w`-small, the simplicial sets being of any size; every tensor product functor is asked to preserve the colimits, these being naturally equivalent to one another. -/
def SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal
    (C : SymmetricMonoidalInfinityCategory.{u}) : Prop :=
  (∃ _ : Quasicategory (underlying C.proj : SSet.{u}),
      IsPresentable.{w} (underlying C.proj : SSet.{u})) ∧
    ∀ T, C.IsTensorProduct T → PreservesColimitsInEachVariable.{w} T

end InfinityCat
