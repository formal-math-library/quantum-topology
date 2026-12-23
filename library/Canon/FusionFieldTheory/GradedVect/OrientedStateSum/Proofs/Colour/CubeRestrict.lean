/-
Slabs along maps of parameters.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.CubeSquare

/-!
# Slabs along maps of parameters

A slab with parameters restricts along a map of parameters, and its edges at the two ends and its
square in the two-level lax coslice restrict with it.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_cubeCells_comp`: **the restricted slab.**
-/

open CategoryTheory Simplicial Opposite HigherCat
open FusionFieldTheory.Codiagonal (CubeCells edgeOfSides total decalageCell pairIndex pairHom)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- Edges of two sides restrict with the sides. -/
theorem comp_edgeOfSides {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {m : ℕ} {K K' : SSet.{0}}
    (j : K' ⟶ K) {h : K ⟶ (C.obj (m : SegalGamma)).obj (op (pairIndex ⦋1⦌ ⦋0⦌))}
    {v : K ⟶ (C.obj (m : SegalGamma)).obj (op (pairIndex ⦋0⦌ ⦋1⦌))}
    {w : h ≫ (C.obj (m : SegalGamma)).map
        (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)).op =
      v ≫ (C.obj (m : SegalGamma)).map
        (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op}
    {h' : K' ⟶ (C.obj (m : SegalGamma)).obj (op (pairIndex ⦋1⦌ ⦋0⦌))}
    {v' : K' ⟶ (C.obj (m : SegalGamma)).obj (op (pairIndex ⦋0⦌ ⦋1⦌))}
    {w' : h' ≫ (C.obj (m : SegalGamma)).map
        (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)).op =
      v' ≫ (C.obj (m : SegalGamma)).map
        (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op}
    (hh : j ≫ h = h') (hv : j ≫ v = v') :
    j ≫ edgeOfSides m h v w = edgeOfSides m h' v' w' :=
  Codiagonal.eq_edgeOfSides m h' v' w'
    ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·) (Codiagonal.edgeOfSides_horEdge m h v w)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hh))))
    ((Category.assoc _ _ _).trans ((congrArg (j ≫ ·) (Codiagonal.edgeOfSides_verEdge m h v w)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hv))))

/-- The edge of a cell over the vertical grid restricts with the cell. -/
theorem comp_verticalEdge {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {m : ℕ} {K K' : SSet.{0}}
    (j : K' ⟶ K) {y : K ⟶ (C.obj (m : SegalGamma)).obj (op vertGrid)}
    {y' : K' ⟶ (C.obj (m : SegalGamma)).obj (op vertGrid)} (hy : j ≫ y = y') :
    j ≫ verticalEdge y = verticalEdge y' := by
  delta verticalEdge
  exact comp_edgeOfSides j (w := verticalEdge_meet y) (w' := verticalEdge_meet y')
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hy)) hy

/-- The square of a cell over the vertical grid restricts with the cell. -/
theorem comp_familySquare {T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)}
    {m : ℕ} {K K' : SSet.{0}} (j : K' ⟶ K)
    {y : K ⟶ ((T.obj (op ⦋1⦌)).obj (m : SegalGamma)).obj (op vertGrid)}
    {y' : K' ⟶ ((T.obj (op ⦋1⦌)).obj (m : SegalGamma)).obj (op vertGrid)} (hy : j ≫ y = y') :
    j ≫ familySquare (T := T) y = familySquare (T := T) y' :=
  comp_verticalEdge (C := T.obj (op ⦋1⦌)) j hy

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ} {K K' : SSet.{0}}

/-- Cells with given vertices restrict with the cell and the vertices. -/
theorem comp_objectLift {S : SimplicialObject (NUpleSimplicialSpace.{0} 2)} {a : SimplexCategoryᵒᵖ}
    {q : (Fin 2 → SimplexCategory)ᵒᵖ} (j : K' ⟶ K) {x : K ⟶ (S.obj a).obj q}
    {o : Fin (a.unop.len + 1) → (K ⟶ (S.obj (op ⦋0⦌)).obj (op (zeroIndex 2)))}
    (h : ∀ v, x ≫ (S.map (SimplexCategory.const ⦋0⦌ a.unop v).op).app q =
      o v ≫ (S.obj (op ⦋0⦌)).map (toZero q.unop).op)
    {x' : K' ⟶ (S.obj a).obj q}
    {o' : Fin (a.unop.len + 1) → (K' ⟶ (S.obj (op ⦋0⦌)).obj (op (zeroIndex 2)))}
    (h' : ∀ v, x' ≫ (S.map (SimplexCategory.const ⦋0⦌ a.unop v).op).app q =
      o' v ≫ (S.obj (op ⦋0⦌)).map (toZero q.unop).op)
    (hx : j ≫ x = x') (ho : ∀ v, j ≫ o v = o' v) :
    j ≫ objectLift S x o h = objectLift S x' o' h' :=
  (hoPullback.comp_lift (objectLift_spec S x o h) j).trans (hoPullback.lift_congr _ hx
    (vertexPower.hom_ext fun v ↦ by
      rw [Category.assoc, vertexPower.lift_π, vertexPower.lift_π, ho]))

set_option maxHeartbeats 1000000 in
-- The terms of the levels are large.
/-- **The restricted slab.** A slab restricts along a map of parameters, with its face, its
column, its point, its edges and its square. -/
theorem exists_cubeCells_comp (c : CubeCells (firstTwo.obj Z) m K) (j : K' ⟶ K) :
    ∃ c' : CubeCells (firstTwo.obj Z) m K', c'.cube = j ≫ c.cube ∧ c'.column = j ≫ c.column ∧
      c'.point = j ≫ c.point ∧ (∀ i, c'.endEdge i = j ≫ c.endEdge i) ∧
      cubeSquare c' = j ≫ cubeSquare c := by
  let c' : CubeCells (firstTwo.obj Z) m K' :=
    { cube := j ≫ c.cube
      triangle := j ≫ c.triangle
      start := j ≫ c.start
      column := j ≫ c.column
      point := j ≫ c.point
      start_head := by rw [Category.assoc, c.start_head, Category.assoc]
      cube_start := by rw [Category.assoc, c.cube_start, Category.assoc]
      triangle_face := by rw [Category.assoc, c.triangle_face, Category.assoc]
      triangle_head := by rw [Category.assoc, c.triangle_head, Category.assoc]
      triangle_tail := by rw [Category.assoc, c.triangle_tail, Category.assoc] }
  have hend : ∀ i, c'.endEdge i = j ≫ c.endEdge i := fun i ↦
    (comp_edgeOfSides j
      ((Codiagonal.comp_decalageCell _ _ _ _ _ j).trans (Codiagonal.decalageCell_congr _ _ _ _ _
        (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm rfl))
      ((Codiagonal.comp_decalageCell _ _ _ _ _ j).trans (Codiagonal.decalageCell_congr _ _ _ _ _
        (Category.assoc _ _ _).symm rfl rfl))).symm
  have hgrid : gridEdge c' = j ≫ gridEdge c :=
    (comp_edgeOfSides j
      ((Codiagonal.comp_decalageCell _ _ _ _ _ j).trans (Codiagonal.decalageCell_congr _ _ _ _ _
        (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm))
      ((Codiagonal.comp_decalageCell _ _ _ _ _ j).trans (Codiagonal.decalageCell_congr _ _ _ _ _
        (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm))).symm
  have hpoint : ∀ i, endPoint c' i = j ≫ endPoint c i := by
    intro i
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ _) ?_
    fin_cases i
    · change c'.startCell = j ≫ c.startCell
      delta CubeCells.startCell
      refine Eq.symm ?_
      refine (Codiagonal.comp_decalageCell _ _ _ _ _ j).trans ?_
      exact Codiagonal.decalageCell_congr _ _ _ _ _ rfl (Category.assoc _ _ _).symm rfl
    · change c'.endCell = j ≫ c.endCell
      delta CubeCells.endCell
      refine Eq.symm ?_
      refine (Codiagonal.comp_decalageCell _ _ _ _ _ j).trans ?_
      exact Codiagonal.decalageCell_congr _ _ _ _ _ (Category.assoc _ _ _).symm rfl rfl
  refine ⟨c', rfl, rfl, rfl, hend, ?_⟩
  have := isIso_colCollapse_vertical ⦋1⦌
  have := isIso_colCollapse_zeroIndex
  have hlev : cubeLevel c' = j ≫ cubeLevel c := by
    delta cubeLevel
    refine (comp_objectLift j (cubeLevel_spec c) (cubeLevel_spec c') ?_ fun v ↦ ?_).symm
    · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hgrid.symm)
    · delta cubeVertices
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hpoint v).symm)
  delta cubeSquare
  exact (comp_familySquare (T := levels Z) j hlev.symm).symm

end FusionFieldTheory.CosliceTwo

end
