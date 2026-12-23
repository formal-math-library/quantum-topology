import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapUnitEnd
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerAdjoint
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.UnitPaths
import Canon.FusionFieldTheory.Proofs.Caps.AdjointElbows
import Canon.FusionFieldTheory.Proofs.Caps.CirclePaths
import Canon.FusionFieldTheory.Proofs.Caps.CornerOfAdjunction

/-!
# Caps over a circle of one colour

A boundary of the corner whose sides are, up to a path, the circle of a theory of one colour
bounds a universal cap when the elbows of lists of its value are adjoint: along the circle the
bottom, the columns and the outer ends of the elbows are read from no label.

## Main results

* `CobordismLow.Slices.exists_isUnitCorner_of_plainCircle`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (part part_mono cornerSides cornerLeft cornerLeft_le cornerSides_le)
open Canon (mapSpace)
open scoped Bicategory SSet.modelCategoryQuillen

noncomputable section

namespace CobordismLow.Slices

variable {Z : Local.Diagram 2} (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))

/-- An end of a cell of curves that has no point is read from no label. -/
theorem exists_unit_levelMap_curveCell {Y : Type} [TopologicalSpace Y]
    (u : forgetLast ⋙ Opens.fieldBord (colouredFrameType Y) ⟶ Z) (f : C(ℝ, Y)) (i : Fin 2)
    (c : ((Opens.fieldBord (colouredFrameType ℝ)).obj (DimensionOne.Index.mk 1 1)) _⦋0⦌)
    {q : ((Opens.fieldBord (colouredFrameType ℝ)).obj (DimensionOne.Index.mk 0 0)) _⦋0⦌}
    (h : ((Opens.fieldBord (colouredFrameType ℝ)).map (DimensionOne.endArrow i)).app (op ⦋0⦌) c =
      ((Opens.fieldBord (colouredFrameType ℝ)).map DimensionOne.unitArrow).app (op ⦋0⦌) q) :
    ∃ p, Bridge.levelMap (SimplexCategory.δ i) (curveCell u (((recolour f).app _).app (op ⦋0⦌) c)) =
      Bridge.mapPoint (Bridge.cellsMap 1
        ((Functor.curry.obj Z).map (SegalGamma.unitHom oneLabel))) p := by
  refine ⟨curveCell u (((recolour f).app _).app (op ⦋0⦌) q),
    (levelMap_curveCell u _ _).trans (Eq.trans ?_ (mapPoint_curveCell u _ _).symm)⟩
  rw [show curveArrow (SegalGamma.unitHom oneLabel) (𝟙 ⦋0⦌) = DimensionOne.unitArrow from
    Prod.ext (SegalGamma.hom_ext (by decide)) rfl]
  exact congrArg (curveCell u)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app ((recolour f).naturality
      (DimensionOne.endArrow i)) (op ⦋0⦌)) c).symm.trans
    ((congrArg (((recolour f).app _).app (op ⦋0⦌)) h).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app ((recolour f).naturality
        DimensionOne.unitArrow) (op ⦋0⦌)) q)))

include hZ in
/-- **Caps over a circle of one colour.** -/
theorem exists_isUnitCorner_of_plainCircle (hF : Canon.IsInjectivelyFibrant Z)
    {x : Bridge.levelPoint (labelCells Z 1) 0} (hx : HasAdjointElbows hZ x)
    (u : forgetLast ⋙ Opens.fieldBord (colouredFrameType Directions) ⟶ Z) (y : Directions)
    (hu : SSet.π₀.mk (curveCell u (((plainColour y).app _).app (op ⦋0⦌)
      DimensionOne.openPoint)) = SSet.π₀.mk x)
    (β : (mapSpace (part Local.cornerBoundary).toDiagram Z) _⦋0⦌)
    (hβ : SSet.π₀.mk ((mapSpace.precomp (Local.Sub.homOfLE (part_mono cornerSides_le)) Z).app
      (op ⦋0⦌) β) = SSet.π₀.mk (plainCircle u y)) :
    ∃ b, (cornerBoundaryMap Z).app (op ⦋0⦌) b = β ∧ IsUnitCorner b hZ := by
  -- move the boundary to one with the circle itself on its sides
  have := mapSpace.kanComplex hF (X := (part cornerSides).toDiagram)
  let res := mapSpace.precomp (Local.Sub.homOfLE (part_mono cornerSides_le)) Z
  have : HomotopicalAlgebra.Fibration res :=
    Canon.mapSpace.fibration_precomp (Local.Sub.homOfLE (part_mono cornerSides_le)) hF
  have : HomotopicalAlgebra.Fibration (cornerBoundaryMap Z) :=
    Canon.mapSpace.fibration_precomp
      (Local.Sub.homOfLE (Local.part_mono Local.cornerBoundary_le)) hF
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ hβ
  obtain ⟨B, hB₁, hB⟩ := Canon.exists_lift_edge res β 1 γ.edge γ.src_eq
  let β' := (mapSpace (part Local.cornerBoundary).toDiagram Z).δ 0 B
  have hβ' : res.app (op ⦋0⦌) β' = plainCircle u y :=
    (SSet.δ_naturality_apply res 0 B).trans ((congrArg _ hB).trans γ.tgt_eq)
  suffices ∃ b', (cornerBoundaryMap Z).app (op ⦋0⦌) b' = β' ∧ IsUnitCorner b' hZ by
    obtain ⟨b', hb', hb⟩ := this
    obtain ⟨P, hP₀, hP⟩ := Canon.exists_lift_edge (cornerBoundaryMap Z) b' 0 B hb'.symm
    exact ⟨(mapSpace (part Local.pairCorner).toDiagram Z).δ 1 P,
      (SSet.δ_naturality_apply _ 1 P).trans ((congrArg _ hP).trans hB₁),
      IsUnitCorner.of_π₀_eq hb hF (SSet.π₀.sound (SSet.Edge.mk P rfl hP₀)).symm⟩
  -- bottom and columns
  have hσ : ∀ {a c : ℕ} (α : ⦋a⦌ ⟶ ⦋3⦌) (δ : ⦋c⦌ ⟶ ⦋2⦌) h, ¬ OnTop (pairFace α δ) →
      ∃ w, (Z.map ((SegalGamma.unitHom oneLabel, 𝟙 _) :
          Local.Index.mk 0 (DimensionTwo.DualPart.cellIndex a c) ⟶
            Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex a c))).app (op ⦋0⦌) w =
        cellValue ((boundaryLeftMap Z).app (op ⦋0⦌) β') α δ h := fun α δ h hn ↦ by
    obtain ⟨w, hw⟩ := exists_unit_cellValue_circleSides u y α δ (cornerLeft_le h) hn
    exact ⟨w, hw.trans ((congrArg (fun t ↦ cellValue t α δ (cornerLeft_le h)) hβ').symm.trans rfl)⟩
  obtain ⟨b₀, hb⟩ : ∃ b₀, Bridge.mapPoint (Bridge.cellsMap 1
      ((Functor.curry.obj Z).map (SegalGamma.unitHom oneLabel))) b₀ =
        leftBottom ((boundaryLeftMap Z).app (op ⦋0⦌) β') :=
    hσ _ _ _ fun h ↦ absurd (h 0) (by decide)
  choose w hw using fun i : Fin 2 ↦ hσ (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 3] i))
    (SimplexCategory.δ (2 : Fin 3)) (columnFace_mem_cornerLeft i (by decide))
    fun h ↦ absurd (h 0) (by decide +revert)
  -- the short edges
  have hL : edgeOf (diagramCells Z) (boundaryTop β') 0 1 = lowerCell u (ContinuousMap.const ℝ y) :=
    ((map_fst_cellValue β' _
        (h' := pairFace_mem_cornerBoundary (by decide) (by decide) (Or.inr (by decide))
          (Or.inr (Or.inl (by decide))))).trans ((cellValue_congr β'
        (α' := SimplexCategory.mkOfLe (n := 3) 1 2 (by decide)) (by decide) rfl
        (h' := pairFace_mem_cornerBoundary (by decide) (by decide) (Or.inr (by decide))
          (Or.inr (Or.inl (by decide))))).trans
      ((congrArg (fun t ↦ cellValue t (SimplexCategory.mkOfLe (n := 3) 1 2 (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (cornerLeft_le pairFace_mem_cornerLeft)) hβ').trans
          (cellValue_circleSides_left u y))))
  have hR : edgeOf (diagramCells Z) (boundaryTop β') 1 2 = upperCell u (ContinuousMap.const ℝ y) :=
    ((map_fst_cellValue β' _
        (h' := pairFace_mem_cornerBoundary (by decide) (by decide) (Or.inr (by decide))
          (Or.inr (Or.inl (by decide))))).trans ((cellValue_congr β'
        (α' := SimplexCategory.mkOfLe (n := 3) 2 3 (by decide)) (by decide) rfl
        (h' := pairFace_mem_cornerBoundary (by decide) (by decide) (Or.inr (by decide))
          (Or.inr (Or.inl (by decide))))).trans
      ((congrArg (fun t ↦ cellValue t (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) pairFace_mem_cornerSides_right) hβ').trans
          (cellValue_circleSides_right u y))))
  obtain ⟨qs, hs⟩ := exists_unit_levelMap_curveCell u (ContinuousMap.const ℝ y) 1 openLowerVertex.1
    map_lowerElbow_start
  obtain ⟨qt, ht⟩ := exists_unit_levelMap_curveCell u (ContinuousMap.const ℝ y) 0 openArrowVertex.1
    map_lineElbow_target
  have hm : startOf (edgeOf (diagramCells Z) (boundaryTop β') 1 2) =
      endOf (edgeOf (diagramCells Z) (boundaryTop β') 0 1) :=
    (IsPinned.levelMap_edge_vertex _ (by decide : (1 : Fin 3) ≤ 2)).1.trans
      (IsPinned.levelMap_edge_vertex _ (by decide : (0 : Fin 3) ≤ 1)).2.symm
  have key : ∀ (f g : Bridge.levelPoint (diagramCells Z) 1)
      (_ : f = lowerCell u (ContinuousMap.const ℝ y))
      (_ : g = upperCell u (ContinuousMap.const ℝ y))
      (hf : startOf f = Bridge.mapPoint (Bridge.cellsMap 1
        ((Functor.curry.obj Z).map (SegalGamma.unitHom oneLabel))) qs) (hfg : startOf g = endOf f)
      (hg : endOf g = Bridge.mapPoint (Bridge.cellsMap 1
        ((Functor.curry.obj Z).map (SegalGamma.unitHom oneLabel))) qt)
      (ε : (⟨qt⟩ : LabelBicat hZ noLabel) ⟶ ⟨qs⟩),
      Nonempty (valueArr (isSegalSpace_cells_row hZ (1 : ℕ)) (isSegalSpace_cells_column hZ (1 : ℕ))
          f hf rfl ⊣
        valueArr (isSegalSpace_cells_row hZ (1 : ℕ)) (isSegalSpace_cells_column hZ (1 : ℕ))
          g hfg hg ≫ (labelMap hZ (SegalGamma.unitHom oneLabel)).map ε) := by
    rintro _ _ rfl rfl hf hfg hg ε
    exact nonempty_adjunction_lower_upper hZ hF u y hx hu hf rfl hfg hg ε
  exact exists_isUnitCorner_over hF hZ β' hb hw ((congrArg startOf hL).trans hs) rfl hm
    ((congrArg endOf hR).trans ht)
    (key _ _ hL hR _ hm _)

end CobordismLow.Slices
