import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.Basic

/-!
# Laws of collages and of their points

The laws of a collage and of its points, written with the product of two morphisms of cells.
-/

universe w

open CategoryTheory Canon

namespace ComparisonTheorems.TCPresentation.Points

/-! ### Products of morphisms in a collage -/

section Products

variable {k : Type w} [Field k] {P : Type} [Preorder P] (B : Collage k P) {i j l p : P}
  (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)

/-- A product with a composite on the left, the other factor in the first step. -/
@[reassoc]
theorem mulHom_comp_left {X X' X'' : B.Cell i j h} {Y Y' : B.Cell j l h'} (f : X ⟶ X')
    (f' : X' ⟶ X'') (g : Y ⟶ Y') :
    B.mulHom h h' (f ≫ f') g = B.mulHom h h' f g ≫ B.mulHom h h' f' (𝟙 Y') := by
  rw [B.mulHom_comp, Category.comp_id]

/-- A product with a composite on the right, the other factor in the first step. -/
@[reassoc]
theorem mulHom_comp_right {X X' : B.Cell i j h} {Y Y' Y'' : B.Cell j l h'} (f : X ⟶ X')
    (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    B.mulHom h h' f (g ≫ g') = B.mulHom h h' f g ≫ B.mulHom h h' (𝟙 X') g' := by
  rw [B.mulHom_comp, Category.comp_id]

end Products

/-! ### Points -/

section Points

variable {k : Type w} [Field k] {P : Type} [Preorder P] {B : Collage k P} {i j l p : P}
  (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)

attribute [reassoc] PointHom.comp_comm PointHom.unit_comm

/-- The objects of a point are multiplied associatively. -/
@[reassoc]
theorem point_assoc (x : CollagePoint B) :
    B.mulHom (h.trans h') h'' (x.compIso h h').hom (𝟙 (x.cell _ _ h'')) ≫
        (x.compIso (h.trans h') h'').hom =
      (B.assoc h h' h'' (x.cell _ _ h) (x.cell _ _ h') (x.cell _ _ h'')).hom ≫
        B.mulHom h (h'.trans h'') (𝟙 (x.cell _ _ h)) (x.compIso h' h'').hom ≫
          (x.compIso h (h'.trans h'')).hom := by
  rw [B.mulHom_id_right, B.mulHom_id_left]
  exact x.compIso_assoc h h' h''

/-- The unit is a left unit for the objects of a point. -/
@[reassoc]
theorem point_lu (x : CollagePoint B) :
    B.mulHom le_rfl h (x.unitIso i).hom (𝟙 (x.cell _ _ h)) ≫ (x.compIso le_rfl h).hom =
      (B.lu h (x.cell _ _ h)).hom := by
  rw [B.mulHom_id_right]
  exact x.compIso_lu h

/-- The unit is a right unit for the objects of a point. -/
@[reassoc]
theorem point_ru (x : CollagePoint B) :
    B.mulHom h le_rfl (𝟙 (x.cell _ _ h)) (x.unitIso j).hom ≫ (x.compIso h le_rfl).hom =
      (B.ru h (x.cell _ _ h)).hom := by
  rw [B.mulHom_id_left]
  exact x.compIso_ru h

end Points

end ComparisonTheorems.TCPresentation.Points
