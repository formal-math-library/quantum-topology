import Canon.CobordismGeneral.Values.Proofs.Forced.CounitSquares
import Canon.CobordismGeneral.Values.Proofs.Forced.FirstBirths

/-!
# The handle of the higher index in a configuration carries a counit

Two configurations with one corner, a cancelling pair and a mirrored one, force units on their
corners.  Their other critical boxes, the upper left one of the pair and the upper right one of
the mirrored configuration, then carry counits in every theory.  For a handle in shifted placement
this is the counit of the exchange.

## Main results

* `CobordismGeneral.Values.isCounitUpperLeft_of_surjectiveCap`
* `CobordismGeneral.Values.isCounitUpperRight_of_unitCorner`
* `CobordismGeneral.Values.isCounit_of_members`: **the counits forced by two members.**
* `CobordismGeneral.Values.isCounit_of_members_lastTwo`: in a target with adjoints.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

/-- The square of the upper left box of a map out of the configuration carries a counit. -/
def IsCounitUpperLeft {Z : Local.Diagram 2} (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (y : (mapSpace (Local.part Local.pairRegion).toDiagram Z) _⦋0⦌) : Prop :=
  IsCounitSquare (isSegalSpace_cells_row hZ (1 : ℕ)) (isSegalSpace_cells_column hZ (1 : ℕ))
    (cellValue y (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)) (SimplexCategory.δ (0 : Fin 3))
      (pairFace_mem (by decide) (by decide)))
    (cellValue y (SimplexCategory.mkOfLeComp (n := 3) 0 1 2 (by decide) (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (pairFace_mem (by decide) (by decide)))

/-- The square of the upper right box of a map out of the mirrored configuration carries a
counit. -/
def IsCounitUpperRight {Z : Local.Diagram 2}
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (y : (mapSpace (Local.part mirrorRegion).toDiagram Z) _⦋0⦌) : Prop :=
  IsCounitSquare (isSegalSpace_cells_row hZ (1 : ℕ)) (isSegalSpace_cells_column hZ (1 : ℕ))
    (cellValue y (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (SimplexCategory.δ (0 : Fin 3))
      (pairFace_mem_mirror (by decide) (by decide)))
    (cellValue y (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (pairFace_mem_mirror (by decide) (by decide)))

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}

/-- **The upper left box of a configuration carries a counit**, under the hypotheses of forcing
without scalars. -/
theorem isCounitUpperLeft_of_surjectiveCap (hF : Canon.IsInjectivelyFibrant Z)
    (y : (mapSpace (Local.part Local.pairRegion).toDiagram Z) _⦋0⦌)
    (hleft : (boxArrow y 0 1 (by decide) (SimplexCategory.δ (2 : Fin 3))
      (pairFace_mem (by decide) (by decide))).IsIso)
    (hright : (boxArrow y 2 3 (by decide) (SimplexCategory.δ (0 : Fin 3))
      (pairFace_mem (by decide) (by decide))).IsIso)
    (hlong : (boxArrow y 0 3 (by decide) (SimplexCategory.δ (1 : Fin 3))
      (pairFace_mem (by decide) (by decide))).IsIso)
    {x₁ x₂ : levelPoint (diagramCells Z) 0}
    (hbottom : SSet.π₀.mk (cellValue y (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (pairFace_mem (by decide) (by decide))) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₁))
    (htop : SSet.π₀.mk (cellValue y (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (pairFace_mem (by decide) (by decide))) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₂))
    (hadj : ∀ q : levelPoint (diagramCells Z) 1, IsAdjointable (diagramCells Z) q)
    (hcap : IsSurjectiveCorner hZ (regionCorner y)) : IsCounitUpperLeft hZ y := by
  obtain ⟨hU, hV, hb, ht, hA, hB, r, hr, hri⟩ :=
    regionSlabs_spec y hleft hright hlong hbottom htop
  have hcap' := hcap
  rw [IsSurjectiveCorner, ← δ_oldLowerSlab_eq_cornerBox,
    ← triangleOf_oldMiddle_eq_cornerTop] at hcap'
  have key := isCounitSquare_of_twoSlabs (isSegalSpace_cells_row hZ (1 : ℕ))
    (isSegalSpace_cells_column hZ (1 : ℕ))
    (fun j => rlp_map_column hF hZ _ (fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _))
    (isCompleteSegalSpace_cells_row hZ (1 : ℕ) (op ⦋1⦌))
    (isCompleteSegalSpace_cells_row hZ (1 : ℕ) (op ⦋2⦌)) hU hV hb ht hA hB hr hri (hadj _) hcap'
  have eb : (((diagramCells Z).δ (2 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) (upperSlab y) =
      cellValue y (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
        (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem (by decide) (by decide)) :=
    (map_fst_cellValue y (SimplexCategory.δ (2 : Fin 3))
      (h' := pairFace_mem (by decide) (by decide))).trans (cellValue_congr y (by decide) rfl)
  have et : triangleOf (diagramCells Z) (oldMiddle (oldPart y)) 0 1 2 =
      cellValue y (SimplexCategory.mkOfLeComp (n := 3) 0 1 2 (by decide) (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (pairFace_mem (by decide) (by decide)) :=
    triangleOf_cellValue y (i₀ := 0) (i₁ := 1) (i₂ := 2) (by decide) (by decide)
      (hm' := pairFace_mem (by decide) (by decide))
  rw [eb, et] at key
  exact key

/-- **The upper right box of a mirrored configuration carries a counit** when its shifted corner
carries a unit. -/
theorem isCounitUpperRight_of_unitCorner (hF : Canon.IsInjectivelyFibrant Z)
    (y : (mapSpace (Local.part mirrorRegion).toDiagram Z) _⦋0⦌)
    (hright : (HoArrow.ofEdge (cellValue y (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide))
      (SimplexCategory.δ (2 : Fin 3)) (pairFace_mem_mirror (by decide) (by decide)))).IsIso)
    (hleft : (HoArrow.ofEdge (cellValue y (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
      (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem_mirror (by decide) (by decide)))).IsIso)
    (hlong : (HoArrow.ofEdge (cellValue y (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide))
      (SimplexCategory.δ (1 : Fin 3)) (pairFace_mem_mirror (by decide) (by decide)))).IsIso)
    {x₁ x₂ : levelPoint (diagramCells Z) 0}
    (hbottom : SSet.π₀.mk (cellValue y (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (pairFace_mem_mirror (by decide) (by decide))) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₁))
    (htop : SSet.π₀.mk (cellValue y (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (pairFace_mem_mirror (by decide) (by decide))) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₂))
    (hadj : ∀ q : levelPoint (diagramCells Z) 1, IsAdjointable (diagramCells Z) q)
    (hunit : IsUnitCorner ((mapSpace.precomp cornerShift Z).app (op ⦋0⦌) y) hZ) :
    IsCounitUpperRight hZ y := by
  obtain ⟨hU, hV, hb, ht, hA, hB, r, hr, hri⟩ :=
    mirroredSlabs_spec y hright hleft hlong hbottom htop
  have hunit' := hunit
  rw [IsUnitCorner, ← δ_mirroredLowerSlab_eq_cornerBox,
    ← triangleOf_mirroredMiddle_eq_cornerTop] at hunit'
  have key := isCounitSquare_of_mirroredSlabs (isSegalSpace_cells_row hZ (1 : ℕ))
    (isSegalSpace_cells_column hZ (1 : ℕ))
    (fun j => rlp_map_column hF hZ _ (fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _))
    (isCompleteSegalSpace_cells_row hZ (1 : ℕ) (op ⦋1⦌))
    (isCompleteSegalSpace_cells_row hZ (1 : ℕ) (op ⦋2⦌)) hU hV hb ht hA hB hr hri (hadj _) hunit'
  have eb : (((diagramCells Z).δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) (mirroredUpperSlab y) =
      cellValue y (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
        (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem_mirror (by decide) (by decide)) :=
    (map_fst_cellValue y (SimplexCategory.δ (0 : Fin 3))
      (h' := pairFace_mem_mirror (by decide) (by decide))).trans (cellValue_congr y (by decide) rfl)
  rw [eb, triangleOf_mirroredMiddle y (by decide) (by decide)
    (hm' := pairFace_mem_mirror (by decide) (by decide))] at key
  exact key

variable {R Y : Local.Diagram 2}

/-- **The counits forced by two members with one corner**, in every theory with all morphisms
adjointable. -/
theorem isCounit_of_members (hF : Canon.IsInjectivelyFibrant Z)
    (hadj : ∀ q : levelPoint (diagramCells Z) 1, IsAdjointable (diagramCells Z) q)
    (hR : IsConstantLast R) {g : R ⟶ Y} {v : (Local.part Local.pairRegion).toDiagram ⟶ Y}
    (hv : IsBirthMember v g) {v' : (Local.part mirrorRegion).toDiagram ⟶ Y}
    (hv' : IsMirroredMember v' g)
    (e : SSet.π₀.mk (mapSpace.ofHom (cornerShift ≫ v')) = SSet.π₀.mk (mapSpace.ofHom
      (Local.Sub.homOfLE (Local.part_mono (Local.pairCorner_le_old.trans
        (Local.pairOld_le.trans Local.pairCell_le))) ≫ v)))
    (f : Y ⟶ Z) :
    IsCounitUpperLeft hZ ((mapSpace.precomp v Z).app (op ⦋0⦌) (mapSpace.ofHom f)) ∧
      IsCounitUpperRight hZ ((mapSpace.precomp v' Z).app (op ⦋0⦌) (mapSpace.ofHom f)) := by
  have hiso : ∀ {s : LowerSet (Local.Face 1 Local.pairIndex)}
      (u : (Local.part s).toDiagram ⟶ Y) {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌} {h}
      {z : (R.obj (Local.Index.mk 1 (cellIndex 1 1))) _⦋0⦌},
      SSet.π₀.mk ((u.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) ⟨pairFace α β, h⟩) =
          SSet.π₀.mk ((g.app (Local.Index.mk 1 (cellIndex 1 1))).app (op ⦋0⦌) z) →
        (HoArrow.ofEdge
          (cellValue ((mapSpace.precomp u Z).app (op ⦋0⦌) (mapSpace.ofHom f)) α β h)).IsIso :=
    fun {_} u {_ _ h _} hz ↦ isIso_ofEdge_cellValue_precomp hZ u _ h hR g hz
  have hcorner : SSet.π₀.mk ((mapSpace.precomp cornerShift Z).app (op ⦋0⦌)
      ((mapSpace.precomp v' Z).app (op ⦋0⦌) (mapSpace.ofHom f))) =
      SSet.π₀.mk (regionCorner ((mapSpace.precomp v Z).app (op ⦋0⦌) (mapSpace.ofHom f))) := by
    simp only [regionCorner, mapSpace.precomp_ofHom, ← Category.assoc]
    exact mapSpace.π₀_mk_ofHom_comp_right e f
  have hcap := isSurjectiveCorner_cornerShift hF hZ
    ((mapSpace.precomp v' Z).app (op ⦋0⦌) (mapSpace.ofHom f)) (hiso v' hv'.right.choose_spec)
    (hiso v' hv'.left.choose_spec) (hiso v' hv'.long.choose_spec)
    (hv'.bottom.exists_π₀_mk_cellValue f).choose_spec
    (hv'.top.exists_π₀_mk_cellValue f).choose_spec
  refine ⟨isCounitUpperLeft_of_surjectiveCap hF _ (hiso v hv.left.choose_spec)
      (hiso v hv.right.choose_spec) (hiso v hv.long.choose_spec)
      (hv.bottom.exists_π₀_mk_cellValue f).choose_spec
      (hv.top.exists_π₀_mk_cellValue f).choose_spec hadj
      (HasSurjectiveCap.of_π₀_eq hcap hF hcorner),
    isCounitUpperRight_of_unitCorner hF _ (hiso v' hv'.right.choose_spec)
      (hiso v' hv'.left.choose_spec) (hiso v' hv'.long.choose_spec)
      (hv'.bottom.exists_π₀_mk_cellValue f).choose_spec
      (hv'.top.exists_π₀_mk_cellValue f).choose_spec hadj ?_⟩
  have hu := (isUnitConfiguration_of_mirrored hF hZ hadj hR hv hv' e f).corner
  have eC : oldCorner (oldPart ((mapSpace.precomp v Z).app (op ⦋0⦌) (mapSpace.ofHom f))) =
      regionCorner ((mapSpace.precomp v Z).app (op ⦋0⦌) (mapSpace.ofHom f)) := by
    simp only [oldCorner, oldPart, regionCorner, mapSpace.precomp_ofHom, ← Category.assoc,
      Local.Sub.homOfLE_comp]
  rw [eC] at hu
  exact hu.of_π₀_eq hF hcorner.symm

variable {j : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2)}
  {R₁ Y₁ : Local.Diagram (j + 2)}

/-- **In the last two directions of a target with adjoints** two members with one corner force
counits, in every theory. -/
theorem isCounit_of_members_lastTwo (hC : IsSymmetricMonoidalComplete C)
    (hA : HasAdjoints (C.obj (1 : ℕ))) (hR : IsConstantLast R₁) {g : R₁ ⟶ Y₁}
    {v : (Local.part Local.pairRegion).toDiagram ⟶ lastTwo j ⋙ Y₁}
    (hv : IsBirthMember v (Functor.whiskerLeft (lastTwo j) g))
    {v' : (Local.part mirrorRegion).toDiagram ⟶ lastTwo j ⋙ Y₁}
    (hv' : IsMirroredMember v' (Functor.whiskerLeft (lastTwo j) g))
    (e : SSet.π₀.mk (mapSpace.ofHom (cornerShift ≫ v')) = SSet.π₀.mk (mapSpace.ofHom
      (Local.Sub.homOfLE (Local.part_mono (Local.pairCorner_le_old.trans
        (Local.pairOld_le.trans Local.pairCell_le))) ≫ v)))
    (f : Y₁ ⟶ Local.model C) :
    IsCounitUpperLeft (isSymmetricMonoidalComplete_lastTwo_model hC)
        ((mapSpace.precomp v (lastTwo j ⋙ Local.model C)).app (op ⦋0⦌)
          (mapSpace.ofHom (Functor.whiskerLeft (lastTwo j) f))) ∧
      IsCounitUpperRight (isSymmetricMonoidalComplete_lastTwo_model hC)
        ((mapSpace.precomp v' (lastTwo j ⋙ Local.model C)).app (op ⦋0⦌)
          (mapSpace.ofHom (Functor.whiskerLeft (lastTwo j) f))) :=
  isCounit_of_members (isInjectivelyFibrant_lastTwo_model hC) (isAdjointable_lastTwo hC hA)
    hR.lastTwo hv hv' e _

end CobordismGeneral.Values

end
