/-
Constant functors at a zero object, and bimodules on a zero object.
-/
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Constant functors at a zero object

The constant functor at a zero object `Z` preserves all limits and colimits
(`CategoryTheory.Limits.IsZero.preservesLimitsOfSize_const`,
`CategoryTheory.Limits.IsZero.preservesColimitsOfSize_const`) and carries a lax monoidal structure
whose structure maps are the maps into `Z` (`CategoryTheory.Limits.IsZero.laxMonoidalConst`).

A bimodule over two monoid objects whose underlying object is zero is a zero object of the
category of bimodules (`Bimod.isZero_of_isZero_obj`), and every zero object carries such a
bimodule structure (`Bimod.ofIsZero`).
-/

universe w w' v₁ v₂ u₁ u₂

namespace CategoryTheory

open MonoidalCategory

namespace Limits.IsZero

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {Z : D}

/-- The constant functor at a zero object preserves all limits. -/
theorem preservesLimitsOfSize_const (hZ : IsZero Z) :
    PreservesLimitsOfSize.{w', w} ((Functor.const C).obj Z) where
  preservesLimitsOfShape :=
    { preservesLimit :=
        { preserves := fun _ =>
            ⟨{  lift := fun s => hZ.from_ s.pt
                fac := fun _ _ => hZ.eq_of_tgt _ _
                uniq := fun _ _ _ => hZ.eq_of_tgt _ _ }⟩ } }

/-- The constant functor at a zero object preserves all colimits. -/
theorem preservesColimitsOfSize_const (hZ : IsZero Z) :
    PreservesColimitsOfSize.{w', w} ((Functor.const C).obj Z) where
  preservesColimitsOfShape :=
    { preservesColimit :=
        { preserves := fun _ =>
            ⟨{  desc := fun s => hZ.to_ s.pt
                fac := fun _ _ => hZ.eq_of_src _ _
                uniq := fun _ _ _ => hZ.eq_of_src _ _ }⟩ } }

variable [MonoidalCategory C] [MonoidalCategory D]

/-- The constant functor at a zero object is lax monoidal: its unit map and its tensor maps are
the maps into the zero object. -/
@[instance_reducible]
noncomputable def laxMonoidalConst (hZ : IsZero Z) : ((Functor.const C).obj Z).LaxMonoidal where
  ε := hZ.from_ _
  μ _ _ := hZ.from_ _
  μ_natural_left _ _ := hZ.eq_of_tgt _ _
  μ_natural_right _ _ := hZ.eq_of_tgt _ _
  associativity _ _ _ := hZ.eq_of_tgt _ _
  left_unitality _ := hZ.eq_of_tgt _ _
  right_unitality _ := hZ.eq_of_tgt _ _

end Limits.IsZero

end CategoryTheory

namespace Bimod

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {A B : Mon C}

/-- The bimodule structure on a zero object: both actions are the maps into it. -/
noncomputable def ofIsZero {Z : C} (hZ : IsZero Z) : Bimod A B where
  X := Z
  actLeft := hZ.from_ _
  actRight := hZ.from_ _
  one_actLeft := hZ.eq_of_tgt _ _
  left_assoc := hZ.eq_of_tgt _ _
  actRight_one := hZ.eq_of_tgt _ _
  right_assoc := hZ.eq_of_tgt _ _
  middle_assoc := hZ.eq_of_tgt _ _

variable [Preadditive C] [MonoidalPreadditive C]

/-- A bimodule whose underlying object is zero is a zero object of the category of
bimodules. -/
theorem isZero_of_isZero_obj (M : Bimod A B) (h : IsZero M.X) : IsZero M where
  unique_to N :=
    ⟨⟨⟨⟨0, by rw [comp_zero, MonoidalPreadditive.whiskerLeft_zero, zero_comp],
      by rw [comp_zero, MonoidalPreadditive.zero_whiskerRight, zero_comp]⟩⟩,
      fun _ => Bimod.hom_ext _ _ (h.eq_of_src _ _)⟩⟩
  unique_from N :=
    ⟨⟨⟨⟨0, by rw [comp_zero, MonoidalPreadditive.whiskerLeft_zero, zero_comp],
      by rw [comp_zero, MonoidalPreadditive.zero_whiskerRight, zero_comp]⟩⟩,
      fun _ => Bimod.hom_ext _ _ (h.eq_of_tgt _ _)⟩⟩

end Bimod
