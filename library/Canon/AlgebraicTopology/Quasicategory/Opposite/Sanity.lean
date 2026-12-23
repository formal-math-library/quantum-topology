import Canon.AlgebraicTopology.Quasicategory.Opposite

universe u v

open CategoryTheory

namespace SimplicialObject

/-- In `C^op` the face `d₁` (source) of an edge is the face `d₀` (target) in `C`. -/
theorem opFunctor_δ_one_eq {C : Type u} [Category.{v} C] (X : SimplicialObject C) :
    (opFunctor.obj X).δ (1 : Fin 2) = opObjIso.hom ≫ X.δ 0 ≫ opObjIso.inv := by
  rw [opFunctor_obj_δ]
  rfl

/-- `(C^op)^op ≅ C`, naturally. -/
theorem nonempty_opFunctor_opFunctor_iso {C : Type u} [Category.{v} C] :
    Nonempty (opFunctor (C := C) ⋙ opFunctor ≅ 𝟭 _) :=
  ⟨opFunctorCompOpFunctorIso⟩

end SimplicialObject

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C] (E : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ C)

/-- `vert-op` swaps the vertical faces `d₀`, `d₁ : E_{1,m} → E_{0,m}`. -/
theorem vertOpFunctor_map_δ (m : SimplexCategoryᵒᵖ) :
    ((vertOpFunctor C).obj E).map
        (Prod.mkHom (SimplexCategory.δ (0 : Fin 2)).op (𝟙 m)) =
      E.map (Prod.mkHom (SimplexCategory.δ (1 : Fin 2)).op (𝟙 m)) := by
  change E.map (Prod.mkHom (SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2))).op (𝟙 m)) = _
  rw [SimplexCategory.rev_map_δ]
  rfl

/-- `horiz-op` swaps the horizontal faces `d₀`, `d₁ : E_{m,1} → E_{m,0}`. -/
theorem horizOpFunctor_map_δ (m : SimplexCategoryᵒᵖ) :
    ((horizOpFunctor C).obj E).map
        (Prod.mkHom (𝟙 m) (SimplexCategory.δ (0 : Fin 2)).op) =
      E.map (Prod.mkHom (𝟙 m) (SimplexCategory.δ (1 : Fin 2)).op) := by
  change E.map (Prod.mkHom (𝟙 m) (SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2))).op) = _
  rw [SimplexCategory.rev_map_δ]
  rfl

/-- `vert&horiz-op` swaps the faces in both directions at once. -/
theorem vertHorizOpFunctor_map_δ :
    ((vertHorizOpFunctor C).obj E).map
        (Prod.mkHom (SimplexCategory.δ (0 : Fin 2)).op (SimplexCategory.δ (0 : Fin 2)).op) =
      E.map (Prod.mkHom (SimplexCategory.δ (1 : Fin 2)).op (SimplexCategory.δ (1 : Fin 2)).op) := by
  change E.map (Prod.mkHom (SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2))).op
    (SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2))).op) = _
  rw [SimplexCategory.rev_map_δ]
  rfl

/-- `vert-op` and `horiz-op` commute, so `vert&horiz-op` is also `horiz-op` followed by
`vert-op`. -/
theorem vertHorizOpFunctor_eq :
    vertHorizOpFunctor C = horizOpFunctor C ⋙ vertOpFunctor C :=
  rfl

variable (C) in
/-- `reflect` intertwines `vert-op` with `horiz-op`. -/
theorem vertOpFunctor_comp_reflectFunctor :
    vertOpFunctor C ⋙ reflectFunctor C = reflectFunctor C ⋙ horizOpFunctor C :=
  rfl

variable (C) in
/-- `reflect` is an involution. -/
theorem reflectFunctor_comp_reflectFunctor :
    reflectFunctor C ⋙ reflectFunctor C = 𝟭 _ :=
  rfl

end CategoryTheory.SimplicialObject
