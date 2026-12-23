import Mathlib.CategoryTheory.Abelian.LeftDerived

/-!
# Left derived functors are additive
-/

open CategoryTheory Limits

namespace CategoryTheory

variable (C : Type*) [Category* C] [Abelian C] [HasProjectiveResolutions C]

/-- Projective resolutions are additive up to homotopy. -/
instance additive_projectiveResolutions : (projectiveResolutions C).Additive where
  map_add {_ _ f g} :=
    (HomotopyCategory.eq_of_homotopy _ _ (ProjectiveResolution.liftHomotopy (f + g) _ _
      (ProjectiveResolution.lift_commutes _ _ _) (by
        rw [Preadditive.add_comp, ProjectiveResolution.lift_commutes,
          ProjectiveResolution.lift_commutes, Functor.map_add, Preadditive.comp_add]))).trans
      (Functor.map_add _)

variable {C} {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive]

/-- **The left derived functors of an additive functor are additive.** -/
instance additive_leftDerived (n : ℕ) : (F.leftDerived n).Additive :=
  inferInstanceAs ((projectiveResolutions C ⋙ F.mapHomotopyCategory _) ⋙
    HomotopyCategory.homologyFunctor D _ n).Additive

end CategoryTheory
