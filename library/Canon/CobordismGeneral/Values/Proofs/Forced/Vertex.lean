import Canon.CobordismGeneral.Values.Proofs.Forced.TwoSlabs

/-!
# Forcing on maps out of the configuration of a pair

A map out of the configuration with invertible regular and long boxes, idle bottom and top and
adjointable left short edge has a unit configuration as old data as soon as its corner is a
surjective cap.  Surjective caps depend only on the component of the corner, so the mirrored
member may be any one whose corner lies in the component of that of the pair.

## Main results

* `CobordismGeneral.Values.HasSurjectiveCap.of_π₀_eq`
* `CobordismGeneral.Values.regionSlabs_spec`: the slabs of a configuration.
* `CobordismGeneral.Values.isUnitConfiguration_of_surjectiveCap`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Values

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}

/-- The square and the triangle of a corner carry a surjective cap. -/
def IsSurjectiveCorner (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (y : (mapSpace (Local.part Local.pairCorner).toDiagram Z) _⦋0⦌) : Prop :=
  HasSurjectiveCap (isSegalSpace_cells_row hZ (1 : ℕ)) (isSegalSpace_cells_column hZ (1 : ℕ))
    (cornerBox y) (cornerTop y)

/-- **Surjective corners depend only on the component.** -/
theorem HasSurjectiveCap.of_π₀_eq
    {y y' : (mapSpace (Local.part Local.pairCorner).toDiagram Z) _⦋0⦌}
    (hy : IsSurjectiveCorner hZ y) (hF : Canon.IsInjectivelyFibrant Z)
    (e : SSet.π₀.mk y = SSet.π₀.mk y') : IsSurjectiveCorner hZ y' := by
  have := Canon.mapSpace.kanComplex hF (X := (Local.part Local.pairCorner).toDiagram)
  obtain ⟨γ⟩ := Canon.nonempty_edge_of_π₀_mk_eq e
  refine HasSurjectiveCap.of_path hy (SSet.yonedaEquiv.symm γ.edge ≫ valueMap _ _ _)
    (SSet.yonedaEquiv.symm γ.edge ≫ valueMap _ _ _)
    (by rw [Category.assoc, Category.assoc, valueMap_box_target]) ?_ ?_ ?_ ?_
  all_goals rw [← Category.assoc]
  all_goals first
    | rw [intervalVertex_zero_comp_edge γ, SSet.const_comp]
    | rw [intervalVertex_one_comp_edge γ, SSet.const_comp]
  all_goals exact congrArg SSet.const (valueMap_app _ _ _ _)

variable (y : (mapSpace (Local.part Local.pairRegion).toDiagram Z) _⦋0⦌)

/-- The corner of a map out of the configuration. -/
abbrev regionCorner : (mapSpace (Local.part Local.pairCorner).toDiagram Z) _⦋0⦌ :=
  (mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono (Local.pairCorner_le_old.trans
    (Local.pairOld_le.trans Local.pairCell_le)))) Z).app (op ⦋0⦌) y

/-- The corner of a map out of the configuration is the last box of its lower slab. -/
theorem δ_oldLowerSlab_eq_cornerBox :
    (((diagramCells Z).δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) (oldLowerSlab (oldPart y)) =
      cornerBox (regionCorner y) :=
  (map_fst_cellValue (oldPart y) (SimplexCategory.δ (0 : Fin 3))
    (h' := pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide)
      (by decide))).trans
    (cellValue_congr y (h' := pairFace_mem (by decide) (by decide)) (by decide) rfl)

/-- The triangle of the corner is the last triangle of the middle level. -/
theorem triangleOf_oldMiddle_eq_cornerTop :
    triangleOf (diagramCells Z) (oldMiddle (oldPart y)) 1 2 3 = cornerTop (regionCorner y) :=
  triangleOf_cellValue y (i₀ := 1) (i₁ := 2) (i₂ := 3) (by decide) (by decide)
    (hm' := pairFace_mem (by decide) (by decide))

/-- **The slabs of a configuration.**  When the regular boxes and the long box are invertible and
the bottom of the lower right box and the top of the upper left box idle, the two slabs over the
middle level have invertible outer boxes and composite and idle edges. -/
theorem regionSlabs_spec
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
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₂)) :
    (((diagramCells Z) _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌)
      (oldLowerSlab (oldPart y)) = triangleOf (diagramCells Z) (oldMiddle (oldPart y)) 0 1 3 ∧
    (((diagramCells Z) _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌)
      (upperSlab y) = triangleOf (diagramCells Z) (oldMiddle (oldPart y)) 0 2 3 ∧
    SSet.π₀.mk (edgeOf (diagramCells Z) ((((diagramCells Z) _⦋2⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) (oldLowerSlab (oldPart y))) 1 2) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₁) ∧
    SSet.π₀.mk (edgeOf (diagramCells Z) ((((diagramCells Z) _⦋2⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) (upperSlab y)) 0 1) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₂) ∧
    ((HoArrow.ofEdge (oldLowerSlab (oldPart y))).map ((diagramCells Z).δ 2)).IsIso ∧
    ((HoArrow.ofEdge (upperSlab y)).map ((diagramCells Z).δ 0)).IsIso ∧
    ∃ r : HoArrow ((diagramCells Z) _⦋1⦌),
      HoArrow.IsComposite ((HoArrow.ofEdge (oldLowerSlab (oldPart y))).map ((diagramCells Z).δ 1))
        ((HoArrow.ofEdge (upperSlab y)).map ((diagramCells Z).δ 1)) r ∧ r.IsIso := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, boxArrow y 0 3 (by decide)
    (SimplexCategory.δ (1 : Fin 3)) (pairFace_mem (by decide) (by decide)), ?_, hlong⟩
  · exact ((map_snd_cellValue y (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2))
    (α := SimplexCategory.mkOfLeComp (n := 3) 0 1 3 (by decide) (by decide))
    (β := SimplexCategory.δ (2 : Fin 3)) (h := pairFace_mem (by decide) (by decide))
    (h' := pairFace_mem (by decide) (by decide))).trans
      (cellValue_congr y (h' := pairFace_mem (by decide) (by decide)) rfl (by decide))).trans
        (triangleOf_cellValue y (i₀ := 0) (i₁ := 1) (i₂ := 3) (by decide) (by decide)
          (hm' := pairFace_mem (by decide) (by decide))).symm
  · exact ((map_snd_cellValue y (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2))
    (α := SimplexCategory.mkOfLeComp (n := 3) 0 2 3 (by decide) (by decide))
    (β := SimplexCategory.δ (0 : Fin 3)) (h := pairFace_mem (by decide) (by decide))
    (h' := pairFace_mem (by decide) (by decide))).trans
      (cellValue_congr y (h' := pairFace_mem (by decide) (by decide)) rfl (by decide))).trans
        (triangleOf_cellValue y (i₀ := 0) (i₁ := 2) (i₂ := 3) (by decide) (by decide)
          (hm' := pairFace_mem (by decide) (by decide))).symm
  · refine Eq.trans (congrArg SSet.π₀.mk ?_) hbottom
    exact (congrArg (levelMap _) (map_snd_cellValue y _
      (h' := pairFace_mem (by decide) (by decide)))).trans
      ((map_fst_cellValue y _ (h' := pairFace_mem (by decide) (by decide))).trans
        (cellValue_congr y (by decide) (by decide)))
  · refine Eq.trans (congrArg SSet.π₀.mk ?_) htop
    exact (congrArg (levelMap _) (map_snd_cellValue y _
      (h' := pairFace_mem (by decide) (by decide)))).trans
      ((map_fst_cellValue y _ (h' := pairFace_mem (by decide) (by decide))).trans
        (cellValue_congr y (by decide) (by decide)))
  · exact Eq.mpr (congrArg HoArrow.IsIso (map_ofEdge_cellValue y (SimplexCategory.δ (2 : Fin 3))
      (i := 0) (j := 1) (hij := by decide) (hm' := pairFace_mem (by decide) (by decide))
      (by decide))) hleft
  · exact Eq.mpr (congrArg HoArrow.IsIso (map_ofEdge_cellValue y (SimplexCategory.δ (0 : Fin 3))
      (i := 2) (j := 3) (hij := by decide) (hm' := pairFace_mem (by decide) (by decide))
      (by decide))) hright
  · have h := HoArrow.isComposite_of_triangle (X := (diagramCells Z) _⦋1⦌)
      (cellValue y (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide)) (𝟙 ⦋2⦌)
        (pairFace_mem (by decide) (by decide)))
    have part : ∀ (θ : ⦋1⦌ ⟶ ⦋2⦌) {hm}, HoArrow.ofEdge ((((diagramCells Z) _⦋1⦌).map θ.op).app
        (op ⦋0⦌) (cellValue y (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide)) (𝟙 ⦋2⦌)
          (pairFace_mem (by decide) (by decide)))) = boxArrow y 0 3 (by decide) θ hm :=
      fun θ {hm} => congrArg HoArrow.ofEdge ((map_snd_cellValue y θ
        (h' := (Category.comp_id θ).symm ▸ hm)).trans (cellValue_congr y rfl (Category.comp_id θ)))
    have side : ∀ {α : ⦋2⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌} {hm} {hm'},
        SimplexCategory.δ (1 : Fin 3) ≫ α = SimplexCategory.mkOfLe (n := 3) 0 3 (by decide) →
        (HoArrow.ofEdge (cellValue y α β hm)).map ((diagramCells Z).δ 1) =
          boxArrow y 0 3 (by decide) β hm' := fun {α β hm hm'} e =>
      map_ofEdge_cellValue y (SimplexCategory.δ (1 : Fin 3)) e
    rw [upperSlab, side (hm' := pairFace_mem (by decide) (by decide)) (by decide)]
    erw [side (hm' := pairFace_mem (by decide) (by decide)) (by decide)]
    rw [← part (SimplexCategory.δ (2 : Fin 3)), ← part (SimplexCategory.δ (0 : Fin 3)),
      ← part (SimplexCategory.δ (1 : Fin 3))]
    exact h

variable (hZ)

/-- **Forcing without scalars.**  When the regular boxes and the long box are invertible, the
bottom of the lower right box and the top of the upper left box idle, the left arrow of the lower
right box adjointable and the corner a surjective cap, the old data are a unit configuration. -/
theorem isUnitConfiguration_of_surjectiveCap (hF : Canon.IsInjectivelyFibrant Z)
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
    (hadj : IsAdjointable (diagramCells Z) (cellValue y (SimplexCategory.mkOfLe (n := 3) 1 2
      (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (pairFace_mem (by decide) (by decide))))
    (hcap : IsSurjectiveCorner hZ (regionCorner y)) :
    IsUnitConfiguration (oldPart y) hZ := by
  obtain ⟨hU, hV, hb, ht, hA, hB, r, hr, hri⟩ :=
    regionSlabs_spec y hleft hright hlong hbottom htop
  refine ⟨isUnitSlab_of_twoSlabs _ _ (fun j => rlp_map_column hF hZ _
      (fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _))
      (isCompleteSegalSpace_cells_row hZ (1 : ℕ) (op ⦋1⦌))
      (isCompleteSegalSpace_cells_row hZ (1 : ℕ) (op ⦋2⦌))
      hU hV hb ht hA hB hr hri ?_ ?_,
    hright⟩
  · refine hadj.congr (congrArg SSet.π₀.mk ?_)
    exact ((map_fst_cellValue y _ (h' := pairFace_mem (by decide) (by decide))).trans
      (cellValue_congr y (by decide) rfl)).symm
  · rw [δ_oldLowerSlab_eq_cornerBox, triangleOf_oldMiddle_eq_cornerTop]
    exact hcap

end CobordismGeneral.Values

end
