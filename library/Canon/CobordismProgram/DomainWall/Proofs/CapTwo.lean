import Canon.CobordismProgram.DomainWall.Proofs.Step

/-!
# The cap of a theory with a wall of dimension two

In dimension two the framings of the first configuration have two components, so the forcing from
its standard member alone does not apply; but the configuration at each framing is forced, and the
theories with units on all of them have a universal cap at the standard framing.  So every theory
with a wall of dimension two puts a universal cap on the corner.

## Main results

* `CobordismProgram.Wall.π₀_mk_wallFrameCorner_mem_two`: the cap of a theory.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat CobordismLow
open Canon (mapSpace)
open CobordismLow.Local (Sub part part_mono pointClasses classesOver insertParam)
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Generation (cubeCorner framingSimplices)
open CobordismGeneral.Values (presentedCaps cubeAll cubeSide boundaryUnitClasses coordinateFraming)
open CobordismProgram.Collar (collarFiltration monotone_collarFiltration toCollar
  toCollar_naturality)
open CobordismProgram.Excision (sideSub)
open CobordismProgram.Walls (wallFrameCorner)

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Wall

attribute [local instance] Collar.collarHost

/-- The corner of a map forgetting labels is the cap followed by it. -/
theorem collarCap_homOfLE (φ : (collarFiltration 1 2).toDiagram ⟶ (sideSub (wallSide 1)).toDiagram)
    (hφ : φ ≫ (sideSub (wallSide 1)).ι =
      (collarFiltration 1 2).ι ≫ CobordismGeneral.forgetLabels 2)
    (c : (part (cubeCorner 0)).toDiagram ⟶ (sideSub (wallSide 1)).toDiagram)
    (hc : c ≫ (sideSub (wallSide 1)).ι = wallFrameCorner 0) :
    (((Sub.homOfLE (part_mono (CobordismGeneral.Generation.cubeCorner_le_old 0)) ≫
      insertParam _ (coordinateFraming (Nat.le_add_left 1 0)) ≫ Host.pairOldMap 0 0) ≫
        Sub.homOfLE (Host.monotone_filtration (n := 1) (Nat.le_succ 1))) ≫ toCollar 1 2) ≫ φ =
      c := by
  have e : (collarCap 0 ≫ Sub.homOfLE (monotone_collarFiltration (Nat.le_succ 1))) ≫ φ = c := by
    refine ((cancel_mono (sideSub (wallSide 1)).ι).1 (hc.trans ?_)).symm
    rw [← Walls.wallCap_forgetLabels, ← wallCap_eq_collarCap, Category.assoc, Category.assoc, hφ]
    rfl
  refine Eq.trans (congrArg (· ≫ φ) ?_) e
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (toCollar_naturality (n := 1) (Nat.le_succ 1))).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ Sub.homOfLE (monotone_collarFiltration (Nat.le_succ 1))) ?_)))
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

/-- **Every theory with a wall of dimension two has a universal cap on the corner.** -/
theorem π₀_mk_wallFrameCorner_mem_two [Host.IsConstantHost]
    {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    (φ : (collarFiltration 1 2).toDiagram ⟶ (sideSub (wallSide 1)).toDiagram)
    (hφ : φ ≫ (sideSub (wallSide 1)).ι =
      (collarFiltration 1 2).ι ≫ CobordismGeneral.forgetLabels 2)
    (c : (part (cubeCorner 0)).toDiagram ⟶ (sideSub (wallSide 1)).toDiagram)
    (hc : c ≫ (sideSub (wallSide 1)).ι = wallFrameCorner 0)
    (G : (mapSpace (sideSub (wallSide 1)).toDiagram (Local.model C)) _⦋0⦌) :
    SSet.π₀.mk ((mapSpace.precomp c (Local.model C)).app (op ⦋0⦌) G) ∈
      presentedCaps (B := (part (cubeCorner 0)).toDiagram) hC (cubeAll Local.pairCorner 0) := by
  let ι₁ := Sub.homOfLE (Host.monotone_filtration (n := 1) (Nat.le_succ 1))
  let Z : (mapSpace (Host.filtration 1 2).toDiagram (Local.model C)) _⦋0⦌ :=
    (mapSpace.precomp (toCollar 1 2) (Local.model C)).app (op ⦋0⦌)
    ((mapSpace.precomp φ (Local.model C)).app (op ⦋0⦌) G)
  -- every member of the first family is forced
  have hall : SSet.π₀.mk Z ∈ classesOver (Host.pairOldMap 0 0 ≫ ι₁)
      (pointClasses (boundaryUnitClasses hC) (framingSimplices 1 1)) := by
    rw [Local.classesOver_pointClasses]
    refine Set.mem_iInter.2 fun t ↦ ?_
    exact (Set.ext_iff.1 ((Local.classesOver_comp _ _ _).symm.trans
      (Host.classesOver_unitClasses_eq_univ_pairOldMap hC hd.2 t)) _).2 trivial
  -- the theories with units on all members have a universal cap at the standard framing
  rw [Local.classesOver_comp] at hall
  let p : (part (cubeCorner 0)).toDiagram ⟶ (Host.filtration 1 1).toDiagram :=
    Sub.homOfLE (part_mono (CobordismGeneral.Generation.cubeCorner_le_old 0)) ≫
      insertParam _ (coordinateFraming (Nat.le_add_left 1 0)) ≫ Host.pairOldMap 0 0
  have hcaps : classesOver (Host.pairOldMap 0 0)
      (pointClasses (boundaryUnitClasses hC) (framingSimplices 1 1)) ⊆
      classesOver p (presentedCaps (B := (part (cubeCorner 0)).toDiagram) hC
        (cubeAll Local.pairCorner 0)) :=
    (CobordismGeneral.Values.classesOver_units_eq_iInter_caps hC
      (CobordismGeneral.Values.cubePartMap_cubeSide_corner 0)
      (Host.isConstantLast_filtration_zero 1) (Host.hasRegularBoxes_pairOldMap 0 0)
      (ι := (framingSimplices 1 1) _⦋0⦌) id fun t ↦ ⟨t, rfl⟩).subset.trans
        (Set.iInter_subset _ (coordinateFraming (Nat.le_add_left 1 0)))
  -- and the cap at the standard framing is the corner
  have hG : SSet.π₀.mk G ∈ classesOver φ (classesOver (toCollar 1 2) (classesOver ι₁
      (classesOver p (presentedCaps (B := (part (cubeCorner 0)).toDiagram) hC
        (cubeAll Local.pairCorner 0))))) :=
    Local.mk_mem_classesOver.2 (Local.mk_mem_classesOver.2 (Local.mk_mem_classesOver.2
      (hcaps (Local.mk_mem_classesOver.1 hall))))
  rw [← collarCap_homOfLE φ hφ c hc] at *
  exact Local.mk_mem_classesOver.1 ((Set.ext_iff.1 ((Local.classesOver_comp _ φ _).trans
    (congrArg (classesOver φ) ((Local.classesOver_comp _ (toCollar 1 2) _).trans
      (congrArg (classesOver (toCollar 1 2)) (Local.classesOver_comp p ι₁ _))))) _).2 hG)

end CobordismProgram.Wall
