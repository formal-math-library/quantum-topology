import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Extension
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerSlab
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PairClasses

/-!
# The classes of the old data of a pair and of its corner

Among maps out of the old data of a cancelling pair with invertible regular boxes, those with a
unit configuration are those whose restriction to the corner has a universal cap.  The restriction
is a fibration, so this holds of components.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.oldLeftBox`, `IsUnitConfiguration.corner`,
  `IsUnitConfiguration.of_corner`
* `CobordismLow.Local.regularClasses`, `adjunctionClasses_inter_regularClasses`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (mapSpace)

namespace CobordismLow.DimensionTwo.DualPart

variable {Z : Local.Diagram 2} (o : (mapSpace (Local.part Local.pairOld).toDiagram Z) _⦋0⦌)

/-- The lower left box of a map out of the old data. -/
noncomputable def oldLeftBox : HoArrow ((diagramCells Z) _⦋1⦌) :=
  HoArrow.ofEdge (cellValue o (SimplexCategory.mkOfLe (n := 3) 0 1 (by decide))
    (SimplexCategory.δ (2 : Fin 3))
    (pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide) (by decide)))

/-- The restriction of a map out of the old data to the corner. -/
noncomputable abbrev oldCorner : (mapSpace (Local.part Local.pairCorner).toDiagram Z) _⦋0⦌ :=
  (mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono Local.pairCorner_le_old)) Z).app _ o

/-- The first box of the lower slab is the lower left box. -/
theorem oldLowerSlab_left :
    (HoArrow.ofEdge (oldLowerSlab o)).map ((diagramCells Z).δ 2) = oldLeftBox o := by
  rw [HoArrow.map_ofEdge]
  refine congrArg HoArrow.ofEdge ((map_fst_cellValue o (SimplexCategory.δ (2 : Fin 3))
    (h' := pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide)
      (by decide))).trans ?_)
  exact cellValue_congr o (by decide) rfl

/-- The last box of the lower slab is the square of the corner. -/
theorem oldLowerSlab_right :
    (((diagramCells Z).δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) (oldLowerSlab o) =
      cornerBox (oldCorner o) :=
  (map_fst_cellValue o (SimplexCategory.δ (0 : Fin 3))
    (h' := pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide)
      (by decide))).trans (cellValue_congr o (by decide) rfl)

/-- The last triangle of the middle level is the triangle on the top of the corner. -/
theorem triangleOf_oldMiddle :
    triangleOf (diagramCells Z) (oldMiddle o) 1 2 3 = cornerTop (oldCorner o) :=
  (map_fst_cellValue o _
    (h' := pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide)
      (by decide))).trans (cellValue_congr o (by decide) rfl)

/-- The lower slab ends on the triangle of the middle level on its vertices. -/
theorem edgeTarget_oldLowerSlab :
    edgeTarget ((diagramCells Z) _⦋2⦌) (oldLowerSlab o) =
      triangleOf (diagramCells Z) (oldMiddle o) 0 1 3 := by
  refine (map_snd_cellValue o (a := 2) (b := 1) (b' := 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
    (h' := pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide)
      (by decide))).trans (Eq.trans ?_ (map_fst_cellValue o (a := 3) (a' := 2) (b := 0) _
      (h' := pairFace_mem_old (pairFace_mem (by decide) (by decide)) (by decide) (by decide)
        (by decide))).symm)
  exact cellValue_congr o (by decide) (by decide)

variable {o} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}

/-- The corner of a unit configuration has a universal cap. -/
theorem IsUnitConfiguration.corner (h : IsUnitConfiguration o hZ) :
    IsUnitCorner (oldCorner o) hZ := by
  have h' := h.1.corner
  rwa [oldLowerSlab_right, triangleOf_oldMiddle] at h'

/-- Old data with invertible regular boxes and a universal cap in the corner are a unit
configuration. -/
theorem IsUnitConfiguration.of_corner (hF : Canon.IsInjectivelyFibrant Z)
    (hl : (oldLeftBox o).IsIso) (hr : (oldRightBox o).IsIso)
    (h : IsUnitCorner (oldCorner o) hZ) : IsUnitConfiguration o hZ := by
  refine ⟨IsUnitSlab.of_corner (rlp_map_column hF hZ _ (Function.injective_of_subsingleton
    (α := Fin 1) _)) (edgeTarget_oldLowerSlab o) (by rwa [oldLowerSlab_left]) ?_, hr⟩
  rwa [oldLowerSlab_right, triangleOf_oldMiddle]

end CobordismLow.DimensionTwo.DualPart

namespace CobordismLow.Local

open DimensionTwo.DualPart

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The components all of whose maps have both regular boxes invertible. -/
def regularClasses (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    Set (SSet.π₀ (mapSpace (part pairOld).toDiagram (model C))) :=
  {c | ∀ o, SSet.π₀.mk o = c → (oldLeftBox o).IsIso ∧ (oldRightBox o).IsIso}

/-- **Among regular data the chosen ones are those with a universal cap in the corner.** -/
theorem adjunctionClasses_inter_regularClasses (hC : IsSymmetricMonoidalComplete C) :
    adjunctionClasses hC ∩ regularClasses C =
      classesOver (Sub.homOfLE (part_mono pairCorner_le_old)) (capClasses hC) ∩
        regularClasses C := by
  have hT := isTarget_of_isSymmetricMonoidalComplete hC
  refine Set.ext fun c ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨o, rfl, ho⟩, hc⟩
    exact ⟨mk_mem_classesOver.2 ⟨oldCorner o, rfl, ho.corner⟩, hc⟩
  · rintro ⟨hcap, hc⟩
    obtain ⟨o, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨o', ho', hu⟩ := mk_mem_classesOver.1 hcap
    let p := mapSpace.precomp (Sub.homOfLE (part_mono pairCorner_le_old)) (model C)
    have : Fibration p := fibration_precomp_model _ hT
    have := kanComplex_mapSpace_model hT (part pairCorner).toDiagram
    let hK : IsSegalSpace (constSimplicialSpace (mapSpace (part pairCorner).toDiagram (model C))) :=
      isSegalSpace_const _
    obtain ⟨i⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hK) (p := ⟨p.app _ o⟩) (q := ⟨o'⟩) ho'.symm
    obtain ⟨g, -, hg, he⟩ := exists_constSpace_arrow_lift p (HoPoint.arrow i.hom) o rfl
    have hg' : p.app (op ⦋0⦌) g.tgt = o' := congrArg HoArrow.tgt hg
    exact ⟨⟨g.tgt, he, .of_corner (isInjectivelyFibrant_model hT) (hc _ he).1 (hc _ he).2
      (by rw [show oldCorner g.tgt = o' from hg']; exact hu)⟩, hc⟩

end CobordismLow.Local
