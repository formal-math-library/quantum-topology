import Canon.InfinityCat.PresentablyMonoidal
import Canon.Lemmas.InfinityCat.Proofs.TensorColimitsOfCompatible

/-!
# Presentably symmetric monoidal infinity-categories and compatibility with colimits

A symmetric monoidal infinity-category with presentable underlying infinity-category which is
compatible with all small colimits is presentably symmetric monoidal.

See more: Lurie, *Higher algebra*, Definition 3.1.1.18.

## Main results

* `InfinityCat.SymmetricMonoidalInfinityCategory.isPresentablySymmetricMonoidal_of_compatible`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.SymmetricMonoidalInfinityCategory

variable (C : SymmetricMonoidalInfinityCategory.{u})

/-- A presentable underlying infinity-category with compatible colimits gives a presentably
symmetric monoidal one. -/
theorem isPresentablySymmetricMonoidal_of_compatible
    [Quasicategory (underlying C.proj : SSet.{u})]
    (hU : IsPresentable.{w} (underlying C.proj : SSet.{u}))
    (hK : ∀ K : SSet.{u}, (∀ m, Small.{w} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u}) C.proj) :
    C.IsPresentablySymmetricMonoidal.{w} :=
  ⟨⟨inferInstance, hU⟩, fun _ hT => C.preservesColimitsInEachVariable_of_compatible
    hU.1 hK hT⟩

end InfinityCat.SymmetricMonoidalInfinityCategory
