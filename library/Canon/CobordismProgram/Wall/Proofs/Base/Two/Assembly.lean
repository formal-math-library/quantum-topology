import Canon.CobordismGeneral.Values.Proofs.Pairs.Truncation
import Canon.CobordismProgram.Wall.Proofs.Base.Cap.SideCaps
import Canon.CobordismProgram.Wall.Proofs.Base.Halves
import Canon.CobordismProgram.Wall.Proofs.Base.Two.LowerCrossing
import Canon.CobordismProgram.Wall.Proofs.Base.Two.Sides

/-!
# Pairs of a regular wall and a universal cap, for a wall of dimension one

The regular walls are covered by their two parts, and the turned sides of the cap lie in them.
Theories on the upper part are pairs of a theory on the overlap and any value on the turned right
edge, as this holds of sliced walls on the line.  So evaluation at the lower crossing is a weak
equivalence on pairs of a theory with regular wall and a universal cap.

## Main results

* `CobordismProgram.Walls.isWeakEquivalence_lineCapPairs`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
  CobordismLow
open SSet.modelCategoryQuillen
open CobordismLow.Local (part part_mono boundary Sub.homOfLE capPairs pairCorner cornerLeft
  cornerLeft_le cornerSides cornerSides_le cornerBoundary_le)
open CobordismLow.Slices (elementMap)
open Canon (mapSpace componentsSubcomplex componentsLift)
open CobordismGeneral.Slices (forgetLast)
open CobordismGeneral.Generation (cubeWith cubeWith_mono cubeCorner cubeCornerBoundary
  cubeCornerBoundary_le cubeIndex)
open CobordismGeneral.Values

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Walls

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **Evaluation at the lower crossing on pairs of a regular wall and a universal cap.** -/
theorem isWeakEquivalence_lineCapPairs (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    {v : (part (boundary 1 (cubeIndex 1))).toDiagram ⟶
      (slicedWallSubOn (InBothHalves (k := 0))).toDiagram}
    {hv : v ≫ Sub.homOfLE (slicedWallSubOn_inBothHalves_le 0) =
      (part (boundary 1 (cubeIndex 1))).ι ≫ elementMap (turnedCapEdge 0)}
    (hS : IsPairsForm (Z := Local.model (C ⋙ NUpleSimplicialSpace.truncation 1 1)) hv Set.univ) :
    Canon.IsWeakEquivalence
      ((capPairs (mapSpace.precomp (capBoundaryBase 0) (Local.model C))
        (mapSpace.precomp (Sub.homOfLE (part_mono (cubeCornerBoundary_le 0))) (Local.model C))
        (presentedCaps (B := (part (cubeCorner 0)).toDiagram) hC
          (cubeAll pairCorner 0))).ι ≫
        pullback.fst _ _ ≫ mapSpace.precomp
          (elementMap (((Sub.homOfLE (lowerBase_le_baseSub (k := 0))).app
            (Wall.crossingIndex 1)).app (op ⦋0⦌) lowerCrossingTwo)) (Local.model C)) := by
  let Z := Local.model C
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hF : Canon.IsInjectivelyFibrant Z := Local.isInjectivelyFibrant_model hT
  have hZ := Local.isSymmetricMonoidalComplete_curry_model hC
  have hK : ∀ W : Local.Diagram 2, SSet.KanComplex (mapSpace W Z) := fun W ↦
    Local.kanComplex_mapSpace_model hT W
  let jL := Sub.homOfLE (overlapBase_le_lowerBase (k := 0))
  let jR := Sub.homOfLE (overlapBase_le_upperBase (k := 0))
  have := Canon.mapSpace.fibration_precomp jL hF
  let iO := Sub.homOfLE (part_mono (cubeCornerBoundary_le 0))
  have := Canon.mapSpace.fibration_precomp iO hF
  let ι := (part (boundary 1 (cubeIndex 1))).ι
  have : Mono (Functor.whiskerLeft (forgetLast 1) ι) :=
    Canon.mono_whiskerLeft (F := forgetLast 1) ι inferInstance
  have := Canon.mapSpace.fibration_precomp (Functor.whiskerLeft (forgetLast 1) ι) hF
  let jS := Sub.homOfLE (part_mono (cubeSides_le_cubeCornerBoundary (n := 0)))
  have : Fibration (mapSpace.precomp iO Z ≫ mapSpace.precomp jS Z) := by
    rw [← Canon.mapSpace.precomp_comp]
    exact Canon.mapSpace.fibration_precomp (jS ≫ iO) hF
  -- the upper part
  let φN := wallProduct (InBothHalves (k := 0))
  let φT := wallProduct (InWallHalf (k := 0) 1)
  let r := Functor.whiskerLeft (forgetLast 1) (elementMap (turnedCapEdge 0)) ≫ φT
  have hφ : Functor.whiskerLeft (forgetLast 1)
      (Sub.homOfLE (slicedWallSubOn_inBothHalves_le 0)) ≫ φT = φN ≫ jR := rfl
  have hr : (Functor.whiskerLeft (forgetLast 1) v ≫ φN) ≫ jR =
      Functor.whiskerLeft (forgetLast 1) ι ≫ r := by
    rw [Category.assoc, ← hφ, ← Category.assoc, ← Functor.whiskerLeft_comp, hv,
      Functor.whiskerLeft_comp, Category.assoc]
  have hends : turnedCapEnds 0 = Functor.whiskerLeft (forgetLast 1) v ≫ φN :=
    (cancel_mono jR).1 ((turnedCapEnds_homOfLE (n := 0)).trans hr.symm)
  have hP : IsPairsForm (Z := Z) hr
      (SSet.mapπ₀ (CobordismGeneral.Slices.truncationReading C _) ⁻¹' Set.univ) :=
    (hS.of_truncation hC).of_comparison hF ((isLocal_wallProduct _).isWeakEquivalence hT)
      ((isLocal_wallProduct _).isWeakEquivalence hT) hφ hr
  obtain ⟨hρ, hρw⟩ := hP
  -- the left sides
  have eL : mapSpace.precomp iO Z ≫ mapSpace.precomp jS Z ≫
      mapSpace.precomp (Sub.homOfLE (part_mono (cubeWith_mono 0 cornerLeft_le))) Z =
        mapSpace.precomp (Sub.homOfLE (part_mono (cubeWith_mono 0 cornerLeft_le)) ≫
          jS ≫ iO) Z := by
    rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, Category.assoc]
  have hσ := isWeakEquivalence_precomp_cubeSide_cornerLeft (j := 0) hF hZ
  refine isWeakEquivalence_capPairs_of_halves (g := mapSpace.precomp (capBoundaryBase 0) Z)
    (p := mapSpace.precomp iO Z) (r₀ := mapSpace.precomp jS Z)
    ((isLocal_cubeSides_le 0).isWeakEquivalence_precomp_of_fibrant hF
      (Local.isTarget_of_isSymmetricMonoidalComplete hZ))
    (a := 𝟙 _) (.of_isIso _) (c := mapSpace.precomp (turnedCapSides 0) Z) ?_
    (u := mapSpace.precomp jL Z) (s := mapSpace.precomp jR Z)
    (isWeakEquivalence_restrictBase (k := 0) hC)
    (Canon.mapSpace.isPullback_precomp isPushout_cubeSides Z)
    (l := mapSpace.precomp (turnedCapLeft 0) Z) (r := mapSpace.precomp r Z)
    (w := mapSpace.precomp (Functor.whiskerLeft (forgetLast 1) v ≫ φN) Z) ?_ ?_ ?_ ?_
    (presentedCaps (B := (part (cubeCorner 0)).toDiagram) hC (cubeAll pairCorner 0))
    (A₀ := SSet.mapπ₀ (mapSpace.precomp
      (cubeSide (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)) 0) Z) ⁻¹'
        leftSideClasses hC) ?_
    (fun z ↦ π₀_mk_mem_preimage_leftSideClasses hC (turnedCapLeft 0) z
      (π₀_mk_cubeSide_turnedCapLeft_mem hC hd.2 z))
    (cE := 𝟙 _) (bR := 𝟙 _) (q := 𝟙 _) (Category.comp_id _ |>.trans (Category.id_comp _).symm)
    (Category.comp_id _ |>.trans (Category.id_comp _).symm)
    (.of_isIso _) (.of_isIso _) (.of_isIso _) _ ⟨hρ, hρw⟩ ?_ (fun _ _ _ _ _ _ _ ↦ trivial)
    (isWeakEquivalence_precomp_lowerCrossingTwo hC hd) ?_
  · rw [Category.id_comp, ← Canon.mapSpace.precomp_comp]
    exact isHomotopic_precomp_turnedCapSides 0 _
  · rw [← Canon.mapSpace.precomp_comp, cubeEdgeEnds_turnedCapLeft, hends,
      Canon.mapSpace.precomp_comp]
  · rw [← Canon.mapSpace.precomp_comp, ← hr, Canon.mapSpace.precomp_comp]
  · rw [pullback.lift_fst_assoc, ← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp,
      homOfLE_turnedCapSides]
  · rw [pullback.lift_snd_assoc, ← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp,
      cubeEdgeFace_turnedCapSides]
  · obtain ⟨h, hUA⟩ := exists_isWeakEquivalence_presentedCaps_of_sides hC hd.2
      (cubeAll pairCorner 0) hσ
      (r := mapSpace.precomp (Sub.homOfLE (part_mono (cubeWith_mono 0 cornerLeft_le)) ≫
        jS ≫ iO) Z) ((Canon.mapSpace.precomp_comp _ _ _).symm.trans
          (Eq.trans (congrArg (mapSpace.precomp · Z)
            ((congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Local.Sub.homOfLE_comp _ _)).trans
              (Local.Sub.homOfLE_comp _ _))).trans (cubeSide_cubeAll _ 0)))
            (Canon.mapSpace.precomp_comp _ _ _)))
    refine ⟨fun z ↦ ?_, CobordismLow.Slices.isWeakEquivalence_componentsLift_of_eq eL hUA _⟩
    rw [eL]
    exact h z
  · refine congrArg (fun f ↦ SSet.π₀.mk (Canon.ihomVertex f)) ?_
    refine pullback.hom_ext ?_ ?_ <;>
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.comp_id]
    · exact (pullback.lift_fst _ _ _).symm
    · exact (pullback.lift_snd _ _ _).symm
  · rw [Category.id_comp, pullback.lift_fst_assoc, ← Canon.mapSpace.precomp_comp,
      CobordismGeneral.Slices.elementMap_comp]
    exact .refl _

end CobordismProgram.Walls
