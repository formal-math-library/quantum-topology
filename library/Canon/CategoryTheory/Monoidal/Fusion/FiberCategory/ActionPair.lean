import Canon.CategoryTheory.Monoidal.Fusion.FiberCategory
import Mathlib.CategoryTheory.Limits.Shapes.SplitCoequalizer

noncomputable section

universe v₁ u₁

open CategoryTheory MonoidalCategory CategoryTheory.MonObj CategoryTheory.Limits

namespace CategoryTheory

/-- A pair `f = g` with `g` split by `t` is split-coequalized by the identity. -/
def isSplitCoequalizerOfEq {C : Type*} [Category C] {X Y : C} {f g : X ⟶ Y} (h : f = g)
    (t : Y ⟶ X) (ht : t ≫ g = 𝟙 Y) : IsSplitCoequalizer f g (𝟙 Y) where
  rightSection := 𝟙 Y
  leftSection := t
  condition := by rw [h]
  rightSection_π := Category.id_comp _
  leftSection_bottom := ht
  leftSection_top := by rw [h, ht, Category.id_comp]

end CategoryTheory

namespace CategoryTheory.CentralCommAlgebra

section Generic

variable {C : Type*} [Category C]

/-- Any coequalizer of a pair that has a split coequalizer is a split epimorphism. -/
theorem isSplitEpi_of_isColimit_cofork {X Y W : C} {f g : X ⟶ Y} {p : Y ⟶ W}
    {w : f ≫ p = g ≫ p} (hc : IsColimit (Cofork.ofπ p w)) (h : HasSplitCoequalizer f g) :
    IsSplitEpi p := by
  obtain ⟨Z, π, ⟨s⟩⟩ := h.splittable
  let i : Z ≅ W := IsColimit.coconePointUniqueUpToIso s.isCoequalizer hc
  have hi : π ≫ i.hom = p :=
    IsColimit.comp_coconePointUniqueUpToIso_hom s.isCoequalizer hc WalkingParallelPair.one
  have key : (i.inv ≫ s.rightSection) ≫ π ≫ i.hom = 𝟙 W := by
    rw [Category.assoc, reassoc_of% s.rightSection_π, Iso.inv_hom_id]
  rw [hi] at key
  exact ⟨⟨i.inv ≫ s.rightSection, key⟩⟩

end Generic

end CategoryTheory.CentralCommAlgebra
