import Mathlib.CategoryTheory.Monoidal.Bimod

/-!
# The image of a bimodule under a lax monoidal functor

A lax monoidal functor `F` carries an algebra `A` to the algebra `F A` (Mathlib's
`CategoryTheory.Functor.mapMon`), and an `A₁`-`A₂`-bimodule `M` to the `F A₁`-`F A₂`-bimodule
`F M`, on which the algebras act through `μ` followed by the images of the actions.

* `CategoryTheory.Functor.mapBimodObj`: the bimodule `F M`.
* `CategoryTheory.Functor.mapBimod`: the functor `M ↦ F M` from `A₁`-`A₂`-bimodules to
  `F A₁`-`F A₂`-bimodules.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory CategoryTheory.MonoidalCategory MonObj

namespace CategoryTheory.Functor

variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
  {E : Type u₂} [Category.{v₂} E] [MonoidalCategory E] (F : P ⥤ E) [F.LaxMonoidal]
  {A₁ A₂ : Mon P}

/-- The image of a bimodule under a lax monoidal functor, a bimodule over the images of the
two algebras. -/
def mapBimodObj (M : Bimod A₁ A₂) : Bimod (F.mapMon.obj A₁) (F.mapMon.obj A₂) where
  X := F.obj M.X
  actLeft := LaxMonoidal.μ F A₁.X M.X ≫ F.map M.actLeft
  actRight := LaxMonoidal.μ F M.X A₂.X ≫ F.map M.actRight
  one_actLeft := by
    change (LaxMonoidal.ε F ≫ F.map η[A₁.X]) ▷ F.obj M.X ≫
      LaxMonoidal.μ F A₁.X M.X ≫ F.map M.actLeft = _
    rw [comp_whiskerRight, Category.assoc, LaxMonoidal.μ_natural_left_assoc, ← F.map_comp,
      M.one_actLeft]
    simp
  left_assoc := by
    change (LaxMonoidal.μ F A₁.X A₁.X ≫ F.map μ[A₁.X]) ▷ F.obj M.X ≫
        LaxMonoidal.μ F A₁.X M.X ≫ F.map M.actLeft =
      (α_ (F.obj A₁.X) (F.obj A₁.X) (F.obj M.X)).hom ≫
        F.obj A₁.X ◁ (LaxMonoidal.μ F A₁.X M.X ≫ F.map M.actLeft) ≫
          LaxMonoidal.μ F A₁.X M.X ≫ F.map M.actLeft
    rw [comp_whiskerRight, Category.assoc, LaxMonoidal.μ_natural_left_assoc, ← F.map_comp,
      M.left_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      LaxMonoidal.μ_natural_right_assoc]
    simp
  actRight_one := by
    change F.obj M.X ◁ (LaxMonoidal.ε F ≫ F.map η[A₂.X]) ≫
      LaxMonoidal.μ F M.X A₂.X ≫ F.map M.actRight = _
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, LaxMonoidal.μ_natural_right_assoc,
      ← F.map_comp, M.actRight_one]
    simp
  right_assoc := by
    change F.obj M.X ◁ (LaxMonoidal.μ F A₂.X A₂.X ≫ F.map μ[A₂.X]) ≫
        LaxMonoidal.μ F M.X A₂.X ≫ F.map M.actRight =
      (α_ (F.obj M.X) (F.obj A₂.X) (F.obj A₂.X)).inv ≫
        (LaxMonoidal.μ F M.X A₂.X ≫ F.map M.actRight) ▷ F.obj A₂.X ≫
          LaxMonoidal.μ F M.X A₂.X ≫ F.map M.actRight
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, LaxMonoidal.μ_natural_right_assoc,
      ← F.map_comp, M.right_assoc, comp_whiskerRight, Category.assoc,
      LaxMonoidal.μ_natural_left_assoc]
    simp
  middle_assoc := by
    change (LaxMonoidal.μ F A₁.X M.X ≫ F.map M.actLeft) ▷ F.obj A₂.X ≫
        LaxMonoidal.μ F M.X A₂.X ≫ F.map M.actRight =
      (α_ (F.obj A₁.X) (F.obj M.X) (F.obj A₂.X)).hom ≫
        F.obj A₁.X ◁ (LaxMonoidal.μ F M.X A₂.X ≫ F.map M.actRight) ≫
          LaxMonoidal.μ F A₁.X M.X ≫ F.map M.actLeft
    rw [comp_whiskerRight, Category.assoc, LaxMonoidal.μ_natural_left_assoc, ← F.map_comp,
      M.middle_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      LaxMonoidal.μ_natural_right_assoc]
    simp

/-- A lax monoidal functor carries bimodules to bimodules over the images of the algebras. -/
def mapBimod : Bimod A₁ A₂ ⥤ Bimod (F.mapMon.obj A₁) (F.mapMon.obj A₂) where
  obj := F.mapBimodObj
  map {M N} f :=
    { hom := F.map f.hom
      left_act_hom := by
        change (LaxMonoidal.μ F A₁.X M.X ≫ F.map M.actLeft) ≫ F.map f.hom =
          F.obj A₁.X ◁ F.map f.hom ≫ LaxMonoidal.μ F A₁.X N.X ≫ F.map N.actLeft
        rw [Category.assoc, ← F.map_comp, f.left_act_hom, LaxMonoidal.μ_natural_right_assoc,
          F.map_comp]
      right_act_hom := by
        change (LaxMonoidal.μ F M.X A₂.X ≫ F.map M.actRight) ≫ F.map f.hom =
          F.map f.hom ▷ F.obj A₂.X ≫ LaxMonoidal.μ F N.X A₂.X ≫ F.map N.actRight
        rw [Category.assoc, ← F.map_comp, f.right_act_hom, LaxMonoidal.μ_natural_left_assoc,
          F.map_comp] }
  map_id M := Bimod.hom_ext _ _ (F.map_id M.X)
  map_comp f g := Bimod.hom_ext _ _ (F.map_comp f.hom g.hom)

end CategoryTheory.Functor
