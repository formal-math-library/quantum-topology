/-
A monoidal functor read between the monoidal opposites.
-/
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# Monoidal functors between monoidal opposites

For a functor `F : C ⥤ D` between monoidal categories, `CategoryTheory.Functor.mopLift F` is the
same functor between `Cᴹᵒᵖ` and `Dᴹᵒᵖ`. It is monoidal when `F` is, its structure maps being
those of `F` with the two factors exchanged, and an equivalence when `F` is one.
-/

universe v v' u u'

namespace CategoryTheory.Functor

open MonoidalCategory MonoidalOpposite LaxMonoidal OplaxMonoidal Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] (F : C ⥤ D)

/-- The functor `F` between the monoidal opposites. -/
def mopLift : Cᴹᵒᵖ ⥤ Dᴹᵒᵖ where
  obj X := mop (F.obj X.unmop)
  map f := (F.map f.unmop).mop

instance [F.IsEquivalence] : F.mopLift.IsEquivalence :=
  haveI : (unmopFunctor C).IsEquivalence := (unmopEquiv C).isEquivalence_functor
  haveI : (mopFunctor D).IsEquivalence := (mopEquiv D).isEquivalence_functor
  inferInstanceAs (unmopFunctor C ⋙ F ⋙ mopFunctor D).IsEquivalence

noncomputable instance [F.Monoidal] : F.mopLift.Monoidal :=
  CoreMonoidal.toMonoidal
    { εIso := (εIso F).mop
      μIso := fun X Y => (μIso F Y.unmop X.unmop).mop
      μIso_hom_natural_left := fun f X =>
        Quiver.Hom.unmop_inj (μ_natural_right F X.unmop f.unmop)
      μIso_hom_natural_right := fun X f =>
        Quiver.Hom.unmop_inj (μ_natural_left F f.unmop X.unmop)
      associativity := fun X Y Z => Quiver.Hom.unmop_inj (by
        simp [mopLift])
      left_unitality := fun X => Quiver.Hom.unmop_inj (LaxMonoidal.right_unitality F X.unmop)
      right_unitality := fun X => Quiver.Hom.unmop_inj (LaxMonoidal.left_unitality F X.unmop) }

end CategoryTheory.Functor
