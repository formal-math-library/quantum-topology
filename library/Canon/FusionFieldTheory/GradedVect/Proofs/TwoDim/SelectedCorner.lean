import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SliceEmpty
import Canon.FusionFieldTheory.Proofs.Caps.CirclePaths
import Canon.FusionFieldTheory.Proofs.Caps.IdleCorner

/-!
# The selected corner

Over a theory of bordisms without critical points which is a point on the bordisms without
points, the boundary of the cap has idle bottom and columns at that point, as its faces off the top
have no point. So the unit of an adjunction between the short edges of its top, pinned constantly
at both outer ends, is the square of a universal cap with exactly this boundary.

## Main results

* `FusionFieldTheory.TwoDim.exists_selectedTop`: the pins of the top.
* `FusionFieldTheory.TwoDim.exists_selectedCorner`: **the selected corner.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge Canon.Bordism CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (part part_mono model)
open CobordismLow.Slices (directionSimplices OnTop)
open CobordismGeneral.Values (planeCapBoundary forgetPlane)
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.TwoDim

/-- The faces of the boundary of the cap off the top have no point. -/
theorem mem_emptyPlane_planeCapBoundary (s : directionSimplices _⦋0⦌) {d : Local.Index 2}
    {L : SimplexCategoryᵒᵖ} (z : ((part Local.cornerBoundary).toDiagram.obj d).obj L)
    (hz : ¬ OnTop (z.1 : Local.Index.mk 1 Local.pairIndex ⟶ d)) :
    emptyPlane.Mem (((planeCapBoundary s).app d).app L z) := by
  refine Set.eq_empty_of_forall_notMem fun p hp ↦ ?_
  rw [planeCapBoundary, CobordismLow.Slices.cornerCapBoundary_eq_sidesAt s
    (γ := ContinuousMap.const _ (CobordismLow.Sites.directionPoint s)) rfl] at hp
  rw [NatTrans.comp_app, NatTrans.comp_app_apply, CobordismLow.Slices.sidesAt_app] at hp
  unfold CobordismLow.Slices.sidesValue at hp
  rw [if_neg hz] at hp
  exact CobordismLow.Slices.notMem_map_of_forall_none _
    (CobordismLow.Slices.toFun_dropLabel_comp _) _ p hp

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The value of a point on bordisms without points at an index of cells. -/
def pointCell (π : pointDiagram ⟶ model C) (a b : ℕ) :
    (((diagramCells (model C) _⦋a⦌) _⦋b⦌)) _⦋0⦌ :=
  (π.app (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex a b))).app (op ⦋0⦌) pointVertex

variable {g : planeRegular.toDiagram ⟶ model C} {π : pointDiagram ⟶ model C}
  (hg : emptyPlane.ι ≫ g = toPoint emptyPlane.toDiagram ≫ π) (s : directionSimplices _⦋0⦌)

include hg in
/-- Off the top the value of the boundary of the cap is the point. -/
theorem cellValue_planeCapBoundary {a b : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌}
    (h : Local.face (d := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex a b)) (pairFace α β) ∈
      Local.cornerBoundary)
    (hβ : ¬ OnTop (pairFace α β : Local.Index.mk 1 Local.pairIndex ⟶
      Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex a b))) :
    cellValue ((mapSpace.precomp (planeCapBoundary s) (model C)).app (op ⦋0⦌) (mapSpace.ofHom g))
        α β h = pointCell π a b := by
  rw [mapSpace.precomp_ofHom, DimensionTwo.DualPart.cellValue_ofHom]
  let z : ((part Local.cornerBoundary).toDiagram.obj
      (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex a b))) _⦋0⦌ :=
    ⟨pairFace α β, h⟩
  exact (congrArg (fun t ↦ (t.app _).app (op ⦋0⦌)
    (⟨_, mem_emptyPlane_planeCapBoundary s z hβ⟩ :
      (emptyPlane.toDiagram.obj (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex a b))) _⦋0⦌))
        hg).trans
    (congrArg ((π.app _).app (op ⦋0⦌))
      (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)))

/-- The values of a point on bordisms without points are natural in the index. -/
theorem map_app_point (π : pointDiagram ⟶ model C) {d d' : Local.Index 2} (f : d ⟶ d') :
    ((model C).map f).app (op ⦋0⦌) ((π.app d).app (op ⦋0⦌) pointVertex) =
      (π.app d').app (op ⦋0⦌) pointVertex :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (π.naturality f) (op ⦋0⦌)) _).symm

/-- The point on cells is idle at its value on objects, in the first direction. -/
theorem levelMap_pointCell (π : pointDiagram ⟶ model C) :
    Bridge.levelMap (W := diagramCells (model C)) (SimplexCategory.σ (0 : Fin 1))
      (pointCell π 0 0) = pointCell π 1 0 :=
  map_app_point π _

/-- The point on cells is idle at its value on objects, in the second direction. -/
theorem rowAt_pointCell (π : pointDiagram ⟶ model C) :
    rowAt (W := diagramCells (model C)) (a := 0) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
      (pointCell π 0 0) = pointCell π 0 1 :=
  map_app_point π _

variable (hC : IsSymmetricMonoidalComplete C)

include hg in
/-- **The pins of the top of the selected corner**: at both outer ends the constant pin of the
point. -/
theorem exists_selectedTop {y : levelPoint (pinned (diagramCells (model C))) 0}
    (hy : mapPoint (pinnedι _) y = Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
      (boundaryTop ((mapSpace.precomp (planeCapBoundary s) (model C)).app (op ⦋0⦌)
        (mapSpace.ofHom g)))) :
    ∃ L : levelPoint (pinned (diagramCells (model C))) 2,
      mapPoint (pinnedι _) L = boundaryTop ((mapSpace.precomp (planeCapBoundary s)
        (model C)).app (op ⦋0⦌) (mapSpace.ofHom g)) ∧
      ∀ v, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ v) L =
        ![pinPoint (pointCell π 0 0), y, pinPoint (pointCell π 0 0)] v := by
  refine exists_pinned_point _ _ fun v ↦ ?_
  have hcorner : ∀ i : Fin 2, mapPoint (pinnedι (diagramCells (model C)))
      (pinPoint (pointCell π 0 0)) = Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i))
        (boundaryTop ((mapSpace.precomp (planeCapBoundary s) (model C)).app (op ⦋0⦌)
          (mapSpace.ofHom g))) := fun i ↦ by
    refine (mapPoint_pinnedι_pinPoint _).trans ?_
    have hm : Local.face (d := Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 0 0)) (pairFace
        (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 3] i)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)) ∈
          Local.cornerBoundary :=
      pairFace_mem_cornerBoundary (by fin_cases i <;> decide) (by decide)
        (Or.inl (by fin_cases i <;> decide))
        (Or.inl (by fin_cases i; exacts [Or.inr (by decide), Or.inl (by decide)]))
    have e : SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i) ≫
        SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide) =
          SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 3] i) := by
      fin_cases i <;> decide
    have hcol := cellValue_planeCapBoundary hg s
      (α := SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 3] i)) (β := SimplexCategory.δ (2 : Fin 3))
      (Local.cornerSides_le (Local.cornerLeft_le (columnFace_mem_cornerLeft i (by decide))))
      (fun h ↦ absurd (h 0) (by fin_cases i <;> decide))
    refine Eq.trans ?_ ((cellValue_congr _ e.symm rfl (h := hm) (h' := e.symm ▸ hm)).trans
      (map_fst_cellValue _ _ (h' := e.symm ▸ hm)).symm)
    refine Eq.trans ?_ (map_leftColumn ((boundaryLeftMap (model C)).app (op ⦋0⦌)
      ((mapSpace.precomp (planeCapBoundary s) (model C)).app (op ⦋0⦌) (mapSpace.ofHom g))) i)
    exact (map_app_point π _).symm.trans (congrArg _ hcol.symm)
  fin_cases v
  exacts [hcorner 0, hy, hcorner 1]

include hg in
/-- **The selected corner.** An adjunction between the short edges of the top, pinned constantly
at both outer ends, gives a universal cap with the boundary prescribed by the theory, whose square
is the unit: followed by the bracket of the short edges it is the unit after an invertible
cell. -/
theorem exists_selectedCorner {L : levelPoint (pinned (diagramCells (model C))) 2}
    (hL : mapPoint (pinnedι _) L = boundaryTop ((mapSpace.precomp (planeCapBoundary s)
        (model C)).app (op ⦋0⦌) (mapSpace.ofHom g)))
    (hLp : ∀ i : Fin 2, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L =
      pinPoint (pointCell π 0 0))
    {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    (ha : a.mark = pointCell π 0 0) {f₁ : a ⟶ b} {f₂ : b ⟶ a}
    (i₀₁ : (isMarked_pinned (isSegalSpace_cells_row
      (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ)) (isSegalSpace_cells_column
        (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))).isPinned.Cell
          (edgeOf (pinned (diagramCells (model C))) L 0 1) f₁.edge) [IsIso i₀₁]
    (i₁₂ : (isMarked_pinned (isSegalSpace_cells_row
      (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ)) (isSegalSpace_cells_column
        (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))).isPinned.Cell
          (edgeOf (pinned (diagramCells (model C))) L 1 2) f₂.edge) [IsIso i₁₂]
    (adj : f₁ ⊣ f₂) :
    ∃ (y : (mapSpace (part Local.pairCorner).toDiagram (model C)) _⦋0⦌)
      (k : ((pinned (diagramCells (model C)) _⦋1⦌) _⦋1⦌) _⦋0⦌)
      (w : (isMarked_pinned (isSegalSpace_cells_row
        (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ)) (isSegalSpace_cells_column
          (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))).isPinned.Cell
            (edgeOf (pinned (diagramCells (model C))) (Bridge.levelMap
              (SimplexCategory.σ (0 : Fin 1)) (pinPoint (pointCell π 0 0))) 0 1)
            (edgeOf (pinned (diagramCells (model C))) L 0 2)),
      SSet.π₀.mk y ∈ Local.capClasses hC ∧
        (cornerBoundaryMap (model C)).app (op ⦋0⦌) y =
          (mapSpace.precomp (planeCapBoundary s) (model C)).app (op ⦋0⦌) (mapSpace.ofHom g) ∧
        imageAt (pinnedι (diagramCells (model C))) k = cornerBox y ∧
        (squareColumns (pinned (diagramCells (model C))) (op ⦋1⦌)).app (op ⦋0⦌) k =
          (idleColumn (pinPoint (pointCell π 0 0)), idleColumn (pinPoint (pointCell π 0 0))) ∧
        HoPoint.arrow w = HoArrow.ofEdge k ∧
        ∃ φ : (isMarked_pinned (isSegalSpace_cells_row
            (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ)) (isSegalSpace_cells_column
              (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))).isPinned.Cell
                (edgeOf (pinned (diagramCells (model C))) (Bridge.levelMap
                  (SimplexCategory.σ (0 : Fin 1)) (pinPoint (pointCell π 0 0))) 0 1)
                (idArr a).edge,
          IsIso φ ∧ w ≫ bracket (i := 0) (j := 1) (k := 2) (f := f₁) (g := f₂) (by decide)
              (by decide) i₀₁ i₁₂ = φ ≫ adj.unit := by
  have hF := Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)
  obtain ⟨y, k, w, hy, hk, hkc, hwk, hU, hγ⟩ := exists_isUnitCorner_of_idle hF
    (Local.isSymmetricMonoidalComplete_curry_model hC)
    ((mapSpace.precomp (planeCapBoundary s) (model C)).app (op ⦋0⦌) (mapSpace.ofHom g))
    (pinPoint (pointCell π 0 0))
    ((cellValue_planeCapBoundary hg s _ fun h ↦ absurd (h 0) (by decide)).trans
      ((levelMap_pointCell π).symm.trans
        (congrArg (Bridge.levelMap _) (mapPoint_pinnedι_pinPoint _).symm)))
    (fun i ↦ (cellValue_planeCapBoundary hg s _
      fun h ↦ absurd (h 0) (by fin_cases i <;> decide)).trans
      ((rowAt_pointCell π).symm.trans
        (congrArg (rowAt _) (mapPoint_pinnedι_pinPoint _).symm)))
    hL hLp ((markOf_pinPoint _).trans ha.symm) i₀₁ i₁₂ adj
  exact ⟨y, k, w, ⟨y, rfl, hU⟩, hy, hk, hkc, hwk, hγ⟩

end FusionFieldTheory.TwoDim
