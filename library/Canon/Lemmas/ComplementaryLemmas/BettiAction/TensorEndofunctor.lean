import Canon.CategoryTheory.Presentable.Basic
import Canon.Lemmas.CategoryTheory.LinearEndofunctors
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

/-!
# Modules as endofunctors

A module `M` over a commutative ring acts on modules by the linear colimit-preserving functor
`− ⊗ M`. This is a monoidal functor from modules to such endofunctors, and it is itself linear and
preserves colimits.
-/

universe u v u' v'

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace ComplementaryLemmas

section Lift

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] (P : ObjectProperty D) [P.IsMonoidal] (F : C ⥤ D) [F.Monoidal]
  (hF : ∀ X, P (F.obj X))

/-- A monoidal functor with values in a monoidal full subcategory is monoidal as a functor to that
subcategory. -/
@[instance_reducible]
def liftMonoidal : (P.lift F hF).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := P.isoMk (Functor.Monoidal.εIso F)
      μIso X Y := P.isoMk (Functor.Monoidal.μIso F X Y)
      μIso_hom_natural_left f X := by
        ext : 1
        exact Functor.LaxMonoidal.μ_natural_left F f X
      μIso_hom_natural_right X f := by
        ext : 1
        exact Functor.LaxMonoidal.μ_natural_right F X f
      associativity X Y Z := by
        ext : 1
        exact Functor.LaxMonoidal.associativity F X Y Z
      left_unitality X := by
        ext : 1
        exact Functor.LaxMonoidal.left_unitality F X
      right_unitality X := by
        ext : 1
        exact Functor.LaxMonoidal.right_unitality F X }

end Lift

variable {k : Type u} [CommRing k]

/-- The functor `− ⊗ M` on modules is additive and linear. -/
theorem linearEndofunctor_tensorRight (M : ModuleCat.{u} k) :
    linearEndofunctor k (ModuleCat.{u} k) ((tensoringRight _).obj M) :=
  ⟨inferInstanceAs (tensorRight M).Additive, inferInstanceAs ((tensorRight M).Linear k)⟩

/-- The functor `− ⊗ M` on modules preserves colimits. -/
theorem cocontinuousEndofunctors_tensorRight (M : ModuleCat.{u} k) :
    cocontinuousEndofunctors (ModuleCat.{u} k) ((tensoringRight _).obj M) :=
  show PreservesColimits (tensorRight M) from
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight M)

instance tensoringRight_additive : (tensoringRight (ModuleCat.{u} k)).Additive where
  map_add {M N f g} := by
    ext L : 2
    exact MonoidalPreadditive.whiskerLeft_add f g

instance tensoringRight_linear : (tensoringRight (ModuleCat.{u} k)).Linear k where
  map_smul {M N} f r := by
    ext L : 2
    exact MonoidalLinear.whiskerLeft_smul L r f

/-- The functor `M ↦ − ⊗ M` to endofunctors preserves colimits. -/
instance tensoringRight_preservesColimits :
    PreservesColimitsOfSize.{u, u} (tensoringRight (ModuleCat.{u} k)) where
  preservesColimitsOfShape {J} _ := by
    have (N : ModuleCat.{u} k) : PreservesColimitsOfShape J
        (tensoringRight (ModuleCat.{u} k) ⋙ (evaluation _ _).obj N) :=
      inferInstanceAs (PreservesColimitsOfShape J (tensorLeft N))
    exact preservesColimitsOfShape_of_evaluation _ _ this

variable (P : ObjectProperty (ModuleCat.{u} k ⥤ ModuleCat.{u} k))
  (hP : ∀ M, P ((tensoringRight _).obj M))

/-- The functor `M ↦ − ⊗ M` from modules to a full subcategory `P` of endofunctors that contains
the functors `− ⊗ M`. -/
def tensorEndofunctor : ModuleCat.{u} k ⥤ P.FullSubcategory :=
  P.lift (tensoringRight _) hP

instance tensorEndofunctor_additive : (tensorEndofunctor P hP).Additive where
  map_add {M N f g} := by
    ext : 1
    exact (tensoringRight (ModuleCat.{u} k)).map_add

instance tensorEndofunctor_linear : (tensorEndofunctor P hP).Linear k where
  map_smul {M N} f r := by
    ext : 1
    exact (tensoringRight (ModuleCat.{u} k)).map_smul r f

instance tensorEndofunctor_preservesColimits :
    PreservesColimitsOfSize.{u, u} (tensorEndofunctor P hP) where
  preservesColimitsOfShape {J} _ :=
    have : PreservesColimitsOfShape J (tensorEndofunctor P hP ⋙ P.ι) :=
      inferInstanceAs (PreservesColimitsOfShape J (tensoringRight (ModuleCat.{u} k)))
    preservesColimitsOfShape_of_reflects_of_preserves _ P.ι

attribute [local instance] endofunctorMonoidalCategory in
instance tensorEndofunctorMonoidal [P.IsMonoidal] : (tensorEndofunctor P hP).Monoidal :=
  liftMonoidal P (tensoringRight _) hP

end ComplementaryLemmas
