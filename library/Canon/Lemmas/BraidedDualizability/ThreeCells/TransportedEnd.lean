/-
Endomorphism categories of transported bicategories.
-/
import Canon.Lemmas.BraidedDualizability.TransportedBicategory
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Endomorphisms in transported bicategories

The comparison functor of a transported bicategory is monoidal on endomorphisms, and fully
faithful, so a braiding of the endomorphisms of an image pulls back.
-/

namespace BraidedDualizability.ThreeCells

open CategoryTheory Bicategory

universe w v u w₁ v₁ u₁

variable {B : Type u} [Bicategory.{w, v} B] {I : Type u₁}
  (D : TransportData.{w, v, u, w₁, v₁, u₁} B I) (a : D.Index)

/-- The comparison functor is monoidal on endomorphisms. -/
@[reducible]
noncomputable def transportMapMonoidal : (D.map a a).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (D.mapId a).symm
      μIso f g := (D.mapComp f g).symm
      μIso_hom_natural_left η g := by
        change (D.map a a).map η ▷ (D.map a a).obj g ≫ _ = _ ≫ (D.map a a).map (η ▷ g)
        rw [TransportData.map_whiskerRight]
        simp
      μIso_hom_natural_right f η := by
        change (D.map a a).obj f ◁ (D.map a a).map η ≫ _ = _ ≫ (D.map a a).map (f ◁ η)
        rw [TransportData.map_whiskerLeft]
        simp
      associativity f g h := by
        change (D.mapComp f g).inv ▷ (D.map a a).obj h ≫ (D.mapComp (f ≫ g) h).inv ≫
          (D.map a a).map (α_ f g h).hom =
            (α_ _ _ _).hom ≫ (D.map a a).obj f ◁ (D.mapComp g h).inv ≫ (D.mapComp f (g ≫ h)).inv
        rw [TransportData.map_associator_hom]
        simp
      left_unitality f := by
        change (λ_ ((D.map a a).obj f)).hom = (D.mapId a).inv ▷ (D.map a a).obj f ≫
          (D.mapComp (𝟙 a) f).inv ≫ (D.map a a).map (λ_ f).hom
        rw [TransportData.map_leftUnitor_hom]
        simp
      right_unitality f := by
        change (ρ_ ((D.map a a).obj f)).hom = (D.map a a).obj f ◁ (D.mapId a).inv ≫
          (D.mapComp f (𝟙 a)).inv ≫ (D.map a a).map (ρ_ f).hom
        rw [TransportData.map_rightUnitor_hom]
        simp }

/-- A braiding of the endomorphisms of the image pulls back. -/
theorem nonempty_braidedCategory_index
    (h : Nonempty (BraidedCategory (D.obj a.val ⟶ D.obj a.val))) :
    Nonempty (BraidedCategory (a ⟶ a)) := by
  obtain ⟨_⟩ := h
  let := transportMapMonoidal D a
  exact ⟨BraidedCategory.ofFullyFaithful (D.map a a)⟩

end BraidedDualizability.ThreeCells
