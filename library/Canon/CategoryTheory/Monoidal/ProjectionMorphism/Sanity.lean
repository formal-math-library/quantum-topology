import Canon.CategoryTheory.Monoidal.ProjectionMorphism

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- For the identity adjunction the projection morphism is the identity. -/
theorem projectionMorphism_id (A B : C) :
    (Adjunction.id (C := C)).projectionMorphism A B = 𝟙 (A ⊗ B) := by
  simp only [Functor.id_obj, projectionMorphism, Functor.comp_obj, Adjunction.id, NatTrans.id_app,
    Functor.OplaxMonoidal.id_δ, id_whiskerRight, Category.comp_id, Functor.id_map]

variable {F : D ⥤ C} {G : C ⥤ D} [F.OplaxMonoidal] (adj : F ⊣ G)

/-- The projection morphism is natural in the second variable. -/
theorem projectionMorphism_naturality_right (A : C) {B B' : D} (g : B ⟶ B') :
    G.obj A ◁ g ≫ adj.projectionMorphism A B' =
      adj.projectionMorphism A B ≫ G.map (A ◁ F.map g) := by
  have h := adj.unit.naturality (G.obj A ◁ g)
  dsimp at h
  simp only [projectionMorphism, reassoc_of% h, ← G.map_comp, Category.assoc,
    ← Functor.OplaxMonoidal.δ_natural_right_assoc, whisker_exchange, Functor.id_obj]

end CategoryTheory.Adjunction
