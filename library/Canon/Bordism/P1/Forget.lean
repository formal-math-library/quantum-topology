/-
The functor that forgets p₁-structures.
-/
import Canon.Bordism.P1.Category

/-!
# The functor that forgets `p₁`-structures

The `p₁`-structure bordism category has a symmetric monoidal functor to the oriented bordism
category, which forgets the `p₁`-structures.

## Main definitions

* `BordismB.P1Surface.forgetFunctor`: the functor.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

variable {M N M' N' : P1Surface}

/-- Forgetting the `p₁`-structures takes disjoint unions to disjoint unions. -/
theorem P1CobordismClass.forget_tensor (f : P1CobordismClass M N) (g : P1CobordismClass M' N') :
    (f.tensor g).forget = f.forget.tensor g.forget := by
  obtain ⟨W, rfl⟩ := exists_rep f
  obtain ⟨W', rfl⟩ := exists_rep g
  rfl

/-- Forgetting the `p₁`-structures takes composites to composites. -/
theorem P1CobordismClass.forget_comp {P : P1Surface} (f : P1CobordismClass M N)
    (g : P1CobordismClass N P) : (f.comp g).forget = f.forget.comp g.forget := by
  obtain ⟨W₁, rfl⟩ := exists_rep f
  obtain ⟨W₂, rfl⟩ := exists_rep g
  obtain ⟨X, j₁, j₂, h⟩ := exists_isGluing W₁ W₂
  exact (congrArg forget (mk_comp_mk h)).trans
    (Hom.comp_eq_of_isComp ⟨_, _, _, _, _, rfl, rfl, rfl, h.1⟩).symm

namespace P1Surface

/-- The **forgetful functor** from the `p₁`-structure bordism category to the oriented bordism
category, which discards the `p₁`-structures of surfaces and bordisms.  It is symmetric monoidal.

See more: schommer-pries-invertible-tft p.61
See more: schommer-pries-invertible-tft p.61 -/
def forgetFunctor : P1Surface ⥤ ClosedOrientedManifold 2 where
  obj M := M.manifold
  map f := P1CobordismClass.forget f
  map_id _ := rfl
  map_comp := P1CobordismClass.forget_comp

/-- The forgetful functor takes the structure of disjoint unions to that of disjoint unions. -/
instance braidedForgetFunctor : forgetFunctor.Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso _ _ := Iso.refl _
      μIso_hom_natural_left {X Y} f Z := by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        exact (P1CobordismClass.forget_tensor (M := X) (N := Y) f (𝟙 Z)).symm
      μIso_hom_natural_right {X Y} Z f := by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        exact (P1CobordismClass.forget_tensor (M' := X) (N' := Y) (𝟙 Z) f).symm
      associativity _ _ _ :=
        ((congrArg₂ (· ≫ ·) (id_whiskerRight _ _) (Category.id_comp _)).trans
          (Category.id_comp _)).trans ((congrArg (_ ≫ ·) ((congrArg (· ≫ _)
            (whiskerLeft_id _ _)).trans (Category.id_comp _))).trans (Category.comp_id _)).symm
      left_unitality _ :=
        ((congrArg₂ (· ≫ ·) (id_whiskerRight _ _) (Category.id_comp _)).trans
          (Category.id_comp _)).symm
      right_unitality _ :=
        ((congrArg₂ (· ≫ ·) (whiskerLeft_id _ _) (Category.id_comp _)).trans
          (Category.id_comp _)).symm }
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

end P1Surface

end BordismB
