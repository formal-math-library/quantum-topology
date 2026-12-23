/-
Lowering the triangles of the total simplicial space.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Diagonal
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.EdgeSplit
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.Undercategory

/-!
# Lowering triangles

The maps of total simplicial spaces of two maps of simplices compose and are natural, and on a
simplex of rows, read in the total space, they are the operator of their first map. Lowering the
last vertex of a triangle in the second direction keeps its first short edge, makes the second
short edge horizontal, and the split of the second edge completes this horizontal part to it;
neither changes the projection to the first rows when that is a simplex of rows.

## Main definitions and results

* `FusionFieldTheory.Codiagonal.skewMap_self`, `skewMap_comp`: the laws.
* `FusionFieldTheory.Codiagonal.baseUnit_skewMap`: the value on simplices of rows.
* `FusionFieldTheory.Codiagonal.lowerTriangle`, `splitEdge`: **lowering and splitting.**
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow.Local (Index part corep corepMap model vertexIndex levelMap)

noncomputable section

namespace FusionFieldTheory.Codiagonal

variable {n n' n'' : SimplexCategory} {φ₀ φ₁ : n ⟶ n'}
  (hφ : ∀ x, (φ₁.toOrderHom x).val ≤ (φ₀.toOrderHom x).val) {r : ℕ}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The map of triangles in the squares. -/
theorem skewShape_ι : skewShape φ₀ φ₁ hφ r ≫ (part (triangle r n')).ι =
    (part (triangle r n)).ι ≫ corepMap (vertexIndex r (skewHom φ₀ φ₁)) :=
  rfl

/-- The map of two equal maps is the operator. -/
theorem skewMap_self (φ : n ⟶ n') :
    skewMap φ φ (fun _ ↦ le_refl _) r C = (total C r).map φ.op := by
  rw [total_map, skewMap]
  refine congrArg (fun u ↦ Canon.mapSpace.precomp u (model C))
    ((cancel_mono (part (triangle r n')).ι).1 ?_)
  rw [skewShape_ι, triangleMap_ι φ]
  congr 3
  funext i; fin_cases i <;> rfl

/-- Maps of two maps compose. -/
theorem skewMap_comp {ψ₀ ψ₁ : n'' ⟶ n}
    (hψ : ∀ x, (ψ₁.toOrderHom x).val ≤ (ψ₀.toOrderHom x).val) {χ₀ χ₁ : n'' ⟶ n'}
    (hχ : ∀ x, (χ₁.toOrderHom x).val ≤ (χ₀.toOrderHom x).val) (e₀ : ψ₀ ≫ φ₀ = χ₀)
    (e₁ : ψ₁ ≫ φ₁ = χ₁) :
    skewMap φ₀ φ₁ hφ r C ≫ skewMap ψ₀ ψ₁ hψ r C = skewMap χ₀ χ₁ hχ r C := by
  refine (Canon.mapSpace.precomp_comp _ _ _).symm.trans (congrArg
    (fun u ↦ Canon.mapSpace.precomp u (model C)) ((cancel_mono (part (triangle r n')).ι).1 ?_))
  rw [Category.assoc, skewShape_ι, ← Category.assoc, skewShape_ι, Category.assoc,
    CobordismLow.Local.corepMap_comp, CobordismLow.Local.vertexIndex_comp, skewShape_ι]
  congr 3
  funext i; fin_cases i
  · exact e₀
  · exact e₁

/-- An operator after a map of two maps. -/
theorem skewMap_map (ψ : n'' ⟶ n) {χ₀ χ₁ : n'' ⟶ n'}
    (hχ : ∀ x, (χ₁.toOrderHom x).val ≤ (χ₀.toOrderHom x).val) (e₀ : ψ ≫ φ₀ = χ₀)
    (e₁ : ψ ≫ φ₁ = χ₁) :
    skewMap φ₀ φ₁ hφ r C ≫ (total C r).map ψ.op = skewMap χ₀ χ₁ hχ r C := by
  rw [← skewMap_self (C := C) (r := r) ψ]
  exact skewMap_comp hφ _ hχ e₀ e₁

/-- The maps of two maps are natural in the functor. -/
theorem skewMap_diagramMap {C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (α : C ⟶ C') :
    skewMap φ₀ φ₁ hφ r C ≫ (diagramMap α).app (lineIndex r n) =
      (diagramMap α).app (lineIndex r n') ≫ skewMap φ₀ φ₁ hφ r C' := by
  ext l f
  rfl

/-- On simplices of squares the map of two maps is the map of squares. -/
theorem ofSquares_skewMap :
    (ofSquaresDiagram C).app (lineIndex r n') ≫ skewMap φ₀ φ₁ hφ r C =
      (Functor.uncurry.obj C).map (vertexIndex r (skewHom φ₀ φ₁)) ≫
        (ofSquaresDiagram C).app (lineIndex r n) := by
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) ((CobordismLow.Local.levelMap_naturality (C := C) _)))
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (levelMap C _ ≫ ·) ((Canon.mapSpace.precomp_comp _ _ _).symm.trans
    ((congrArg (Canon.mapSpace.precomp · (model C)) (skewShape_ι hφ)).trans
      (Canon.mapSpace.precomp_comp _ _ _)))

/-- **On simplices of rows the map of two maps is the operator of the first.** -/
theorem baseUnit_skewMap (Y : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) :
    ((baseUnit Y).app (r : SegalGamma)).app (op (lineFunctor.obj n')) ≫
        skewMap φ₀ φ₁ hφ r (constantColumns Y) =
      ((baseUnit Y).app (r : SegalGamma)).app (op (lineFunctor.obj n')) ≫
        (total (constantColumns Y) r).map φ₀.op := by
  rw [← skewMap_self (C := constantColumns Y) (r := r) φ₀]
  change ((_ : _ ⟶ _) ≫ (ofSquaresDiagram _).app (lineIndex r n')) ≫ _ =
    (_ ≫ (ofSquaresDiagram _).app (lineIndex r n')) ≫ _
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
  rw [ofSquares_skewMap, ofSquares_skewMap]
  refine congrArg (· ≫ _) (congrArg (fun v ↦ _ ≫ (Y.obj (r : SegalGamma)).map (Quiver.Hom.op v)) ?_)
  funext i
  fin_cases i
  rfl

/-- Over a simplex of rows the map of two maps has the image of the operator of the first. -/
theorem comp_skewMap_proj {K : SSet.{0}}
    (u : K ⟶ (total (decalage C) r).obj (op n'))
    (x : K ⟶ ((rowCells C).obj (r : SegalGamma)).obj (op (lineFunctor.obj n')))
    (hu : u ≫ ((proj C).app (r : SegalGamma)).app (op (lineFunctor.obj n')) =
      x ≫ ((baseUnit (rowCells C)).app (r : SegalGamma)).app (op (lineFunctor.obj n'))) :
    (u ≫ skewMap φ₀ φ₁ hφ r (decalage C)) ≫
        ((proj C).app (r : SegalGamma)).app (op (lineFunctor.obj n)) =
      (u ≫ (total (decalage C) r).map φ₀.op) ≫
        ((proj C).app (r : SegalGamma)).app (op (lineFunctor.obj n)) := by
  have key : ∀ {ψ : n ⟶ n'} (hψ : ∀ z, (ψ.toOrderHom z).val ≤ (φ₀.toOrderHom z).val),
      (u ≫ skewMap φ₀ ψ hψ r (decalage C)) ≫
          ((proj C).app (r : SegalGamma)).app (op (lineFunctor.obj n)) =
        x ≫ ((baseUnit (rowCells C)).app (r : SegalGamma)).app (op (lineFunctor.obj n')) ≫
          (total (constantColumns (rowCells C)) r).map φ₀.op := fun hψ ↦ by
    rw [← baseUnit_skewMap hψ]
    refine (Category.assoc _ _ _).trans ((congrArg (u ≫ ·) ?_).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hu).trans (Category.assoc _ _ _))))
    exact skewMap_diagramMap hψ (decalageProj C)
  rw [← skewMap_self (C := decalage C) (r := r) φ₀]
  exact (key hφ).trans (key _).symm

/-- The lowering of the last vertex of a triangle. -/
abbrev lowHom : (⦋2⦌ : SimplexCategory) ⟶ ⦋2⦌ :=
  SimplexCategory.σ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3)

/-- Lowering stays below. -/
theorem lowHom_le : ∀ x : Fin 3, (lowHom.toOrderHom x).val ≤
    ((𝟙 ⦋2⦌ : (⦋2⦌ : SimplexCategory) ⟶ ⦋2⦌).toOrderHom x).val := by
  decide

/-- The two degeneracies are in order. -/
theorem σ_zero_le_σ_one : ∀ x : Fin 3, ((SimplexCategory.σ (0 : Fin 2)).toOrderHom x).val ≤
    ((SimplexCategory.σ (1 : Fin 2)).toOrderHom x).val := by
  decide

variable (C r)

/-- **Triangles with the last vertex lowered in the second direction.** -/
abbrev lowerTriangle : (total C r).obj (op ⦋2⦌) ⟶ (total C r).obj (op ⦋2⦌) :=
  skewMap (𝟙 ⦋2⦌) lowHom lowHom_le r C

/-- **An edge as its horizontal part followed by its vertical one.** -/
abbrev splitEdge : (total C r).obj (op ⦋1⦌) ⟶ (total C r).obj (op ⦋2⦌) :=
  skewMap (SimplexCategory.σ (1 : Fin 2)) (SimplexCategory.σ (0 : Fin 2)) σ_zero_le_σ_one r C

/-- Lowering keeps the first short edge. -/
theorem lowerTriangle_first :
    lowerTriangle r C ≫ (total C r).map (SimplexCategory.δ (2 : Fin 3)).op =
      (total C r).map (SimplexCategory.δ (2 : Fin 3)).op := by
  rw [skewMap_map lowHom_le _ (fun _ ↦ le_refl _) (χ₀ := SimplexCategory.δ (2 : Fin 3))
    (χ₁ := SimplexCategory.δ (2 : Fin 3)) (by decide) (by decide), skewMap_self]

/-- The second short edge of a lowered triangle is the first of the split second edge. -/
theorem lowerTriangle_second :
    lowerTriangle r C ≫ (total C r).map (SimplexCategory.δ (0 : Fin 3)).op =
      (total C r).map (SimplexCategory.δ (0 : Fin 3)).op ≫
        splitEdge r C ≫ (total C r).map (SimplexCategory.δ (2 : Fin 3)).op := by
  have hle : ∀ x : Fin 2, ((SimplexCategory.const ⦋1⦌ ⦋2⦌ 1).toOrderHom x).val ≤
      ((SimplexCategory.δ (0 : Fin 3)).toOrderHom x).val := by decide
  have hh : ∀ x : Fin 2, ((SimplexCategory.const ⦋1⦌ ⦋1⦌ 0).toOrderHom x).val ≤
      ((𝟙 ⦋1⦌ : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌).toOrderHom x).val := by decide
  rw [skewMap_map lowHom_le _ hle (by decide) (by decide),
    skewMap_map σ_zero_le_σ_one _ hh (by decide) (by decide),
    ← skewMap_self (C := C) (r := r) (SimplexCategory.δ (0 : Fin 3)),
    skewMap_comp (fun _ ↦ le_refl _) hh hle (by decide) (by decide)]

/-- The long edge of a split edge is the edge. -/
theorem splitEdge_long :
    splitEdge r C ≫ (total C r).map (SimplexCategory.δ (1 : Fin 3)).op = 𝟙 _ := by
  rw [skewMap_map σ_zero_le_σ_one _ (fun _ ↦ le_refl _) (χ₀ := 𝟙 ⦋1⦌) (χ₁ := 𝟙 ⦋1⦌)
    (by decide) (by decide), skewMap_self, op_id, CategoryTheory.Functor.map_id]

/-- The vertical part of a split edge. -/
theorem splitEdge_second :
    splitEdge r C ≫ (total C r).map (SimplexCategory.δ (0 : Fin 3)).op =
      skewMap (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌) (by decide) r C :=
  skewMap_map σ_zero_le_σ_one _ _ (by decide) (by decide)

/-- The long edge of a lowered triangle. -/
theorem lowerTriangle_long :
    lowerTriangle r C ≫ (total C r).map (SimplexCategory.δ (1 : Fin 3)).op =
      skewMap (SimplexCategory.δ (1 : Fin 3)) (SimplexCategory.δ (2 : Fin 3)) (by decide) r C :=
  skewMap_map lowHom_le _ _ (by decide) (by decide)

end FusionFieldTheory.Codiagonal
