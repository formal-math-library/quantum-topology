import Canon.CobordismGeneral.Generation.Proofs.Models.PairClasses
import Canon.CobordismGeneral.Generation.Proofs.Pairs.PairStar
import Canon.CobordismProgram.Wall.Proofs.Models.WallArctan
import Canon.CobordismProgram.Wall.Proofs.Models.WallPairs
import Canon.CobordismProgram.Wall.Proofs.Relative.StarPart

/-!
# The classes of the configurations of pairs on the wall

The configuration of a step on the wall and its moving long boxes are those of all framings, at
framings in the hyperplane and pulled back along the arctangent.  So their data are those of these
configurations, all at points of the wall, and off the boundary the moving boxes are stars with
all centres on the wall: these are the hypotheses of the step of pairs along the wall.

## Main definitions

* `CobordismProgram.Collar.framingsOfWall j k`: the parameters among all framings.
* `CobordismProgram.Collar.wallPairMap`, `wallPairOldMap`: the maps into the classes of the step.

## Main results

* `CobordismProgram.Collar.pairFamilies_framingsOfWall`, `bendFamilies_framingsOfWall`: the
  configurations agree.
* `CobordismProgram.Collar.whiskerRight_wallPairMap`, `wallBendFamilies_boundary`,
  `finish_wallBendFamilies_mem`, `wallBendFamilies_middle`,
  `mem_boundary_of_start_wallBendFamilies`, `wallBendFamilies_mem_wallStarPart`,
  `wallBendFamilies_mem_wallBirthStep`: the classes.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (part corep boundary Sub Index)
open CobordismLow.Local.DiagonalCylinder (start finish)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (pairProfile singReading)
open CobordismGeneral (labelType CriticalData HasCriticalPointsIn IsKernelDetermined)
open CobordismGeneral.Generation (Coord FramingSpace cubeIndex cubeOld cubeCell_le cubeOld_le
  cubeRegion cubeBox pairCubeGrid longCubeGrid pairCubeGrid_eq framingSimplices pairFraming
  pairFamilies bendFamilies pairFamilies_app bendFamilies_app pairFamilies_mem_beforeBirths
  pairFamilies_mem_filtration_of_old isOpenCondition_isBeforeBirths isOpenCondition_isInFiltration
  framingLabel cylinderFraming IsProfileModel isBirthModel_pairCubeGrid)
open CobordismProgram.Relative (WallFramingSpace CentresOnWall wallMiddle wallOld wallStarPart
  wallBirthStep wallCriticalSub wallOld_le_wallMiddle)
open CobordismProgram.Models (framingOfWall)
open scoped unitInterval

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Collar

/-- The framings in the hyperplane among all framings. -/
def framingsOfWall (j k : ℕ) : wallSimplices j k ⟶ framingSimplices (k + 1) (j + 2) :=
  TopCat.toSSet.map (TopCat.ofHom (framingOfWall (k + 1) (j + 1)))

variable {j k : ℕ} (hk : k + 1 ≤ j + 1)

section Agree

variable {c : Index (j + 2)} {l : SimplexCategoryᵒᵖ}

/-- A simplex of the configuration at parameters in the hyperplane. -/
abbrev spacePair
    (y : (((part (cubeRegion j)).toDiagram ⋙ tensorRight (wallSimplices j k)).obj c).obj l) :
    (((part (cubeRegion j)).toDiagram ⋙
      tensorRight (framingSimplices (k + 1) (j + 2))).obj c).obj l :=
  (y.1, (framingsOfWall j k).app l y.2)

/-- A simplex of the moving boxes at parameters in the hyperplane. -/
abbrev spaceBend
    (z : (((corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight (wallSimplices j k)) ⋙
      tensorRight (Δ[1] : SSet.{0})).obj c).obj l) :
    (((corep (Index.mk 1 (cubeIndex (j + 2))) ⋙
      tensorRight (framingSimplices (k + 1) (j + 2))) ⋙ tensorRight Δ[1]).obj c).obj l :=
  ((z.1.1, (framingsOfWall j k).app l z.1.2), z.2)

/-- The model of the configuration at a simplex. -/
abbrev isProfileModel_wallPair
    (x : ((part (cubeRegion j)).toDiagram.obj c).obj l) :=
  (isBirthModel_pairCubeGrid (P := WallFramingSpace (k + 1) (j + 1)) (k + 1) x.1 x.2
    ).isProfileModel_standardFrame (wallPairFraming j k) k.succ_pos (hk.trans (Nat.le_succ _))

/-- **The configuration is the one of all framings.** -/
theorem pairFamilies_framingsOfWall
    (y : (((part (cubeRegion j)).toDiagram ⋙ tensorRight (wallSimplices j k)).obj c).obj l) :
    (((pairFamilies j k (hk.trans (Nat.le_succ _))).app c).app l (spacePair y) :
      StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _) =
      (isProfileModel_wallPair hk y.1).family
        (framingLabel (wallPairFraming j k)).continuous.continuousOn
        ((singReading _).read y.2) (a := l.unop) := by
  refine (pairFamilies_app j k _ (spacePair y)).trans (IsProfileModel.family_congr _ _ _ _ _ _
    rfl ?_ (fun _ _ ↦ rfl) fun _ _ _ ↦ ⟨rfl, rfl⟩)
  exact funext fun r ↦ IntervalFamily.ext (funext₂ fun i s ↦ (pairCubeGrid_eq _ _ j r _).1)
    (funext₂ fun i s ↦ (pairCubeGrid_eq _ _ j r _).2)

/-- **The moving boxes are those of all framings.** -/
theorem bendFamilies_framingsOfWall
    (z : (((corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight (wallSimplices j k)) ⋙
      tensorRight (Δ[1] : SSet.{0})).obj c).obj l) :
    (((bendFamilies j k (hk.trans (Nat.le_succ _))).app c).app l (spaceBend z) :
      StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _) =
      (isProfileModel_wallBend j hk z.1.1).family
        (framingLabel (cylinderFraming (wallPairFraming j k))).continuous.continuousOn
        (((singReading _).read z.1.2).prodMk (edgeParam z.2)) (a := l.unop) := by
  refine (bendFamilies_app j k _ (spaceBend z)).trans (IsProfileModel.family_congr _ _ _ _ _ _
    rfl ?_ (fun _ _ ↦ rfl) fun _ _ _ ↦ ⟨rfl, rfl⟩)
  exact funext fun r ↦ IntervalFamily.ext (funext₂ fun i s ↦ (pairCubeGrid_eq _ _ j r _).1)
    (funext₂ fun i s ↦ (pairCubeGrid_eq _ _ j r _).2)

/-- The data of the configuration are data on the wall. -/
theorem wallPairFamilies_data {Q : CriticalData (j + 2) → Prop} (hQ : IsKernelDetermined Q)
    (y : (((part (cubeRegion j)).toDiagram ⋙ tensorRight (wallSimplices j k)).obj c).obj l)
    (h : HasCriticalPointsIn Q (((pairFamilies j k (hk.trans (Nat.le_succ _))).app c).app l
      (spacePair y) : StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _)) :
    HasCriticalPointsIn Q (((wallPairFamilies j hk).app c).app l y :
      StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _) := by
  rw [pairFamilies_framingsOfWall hk] at h
  rw [wallPairFamilies_app]
  exact ((isWallModel_pairCubeGrid j hk).reindex _).hasCriticalPointsIn_family _ _ _ hQ h

/-- All centres of the moving boxes are on the wall. -/
theorem centresOnWall_wallBendFamilies
    (z : (((corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight (wallSimplices j k)) ⋙
      tensorRight (Δ[1] : SSet.{0})).obj c).obj l) :
    CentresOnWall (((wallBendFamilies j hk).app c).app l z :
      StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _) := by
  rw [wallBendFamilies_app]
  exact fun q hq ↦ ((isWallModel_longCubeGrid j hk).reindex _).fst_eq_zero_of_isCentre _ _ _ q hq

/-- The data of the moving boxes are those of the boxes of all framings. -/
theorem wallBendFamilies_data {Q : CriticalData (j + 2) → Prop} (hQ : IsKernelDetermined Q)
    (z : (((corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight (wallSimplices j k)) ⋙
      tensorRight (Δ[1] : SSet.{0})).obj c).obj l) :
    HasCriticalPointsIn Q (((wallBendFamilies j hk).app c).app l z :
      StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _) ↔
    HasCriticalPointsIn Q (((bendFamilies j k (hk.trans (Nat.le_succ _))).app c).app l
      (spaceBend z) : StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _) := by
  rw [bendFamilies_framingsOfWall hk, wallBendFamilies_app]
  exact ⟨((isWallModel_longCubeGrid j hk).reindex _).hasCriticalPointsIn_of_family _ _ _ hQ,
    ((isWallModel_longCubeGrid j hk).reindex _).hasCriticalPointsIn_family _ _ _ hQ⟩

end Agree

variable (j)

/-- **The configuration in the middle of its step along the wall.** -/
def wallPairMap : (part (cubeRegion j)).toDiagram ⋙ tensorRight (wallSimplices j k) ⟶
    (wallMiddle (j + 1) (k + 1) (collarSub (j + 1))).toDiagram :=
  Sub.lift (wallPairFamilies j hk) _ fun y ↦
    ⟨fun q _ ↦ wallPairFamilies_data hk (isOpenCondition_isBeforeBirths _).isKernelDetermined y
      (pairFamilies_mem_beforeBirths j k _ (spacePair y)) q,
      wallPairFamilies_mem_collarSub j hk y⟩

/-- **The old data in the class before it.** -/
def wallPairOldMap : (part (cubeOld j)).toDiagram ⋙ tensorRight (wallSimplices j k) ⟶
    (wallOld (j + 1) (k + 1) (collarSub (j + 1))).toDiagram :=
  Sub.lift (Functor.whiskerRight (Sub.homOfLE (Local.part_mono ((cubeOld_le j).trans
    (cubeCell_le j)))) (tensorRight _) ≫ wallPairFamilies j hk) _ fun {c l} y ↦
    ⟨fun q _ ↦ wallPairFamilies_data hk (isOpenCondition_isInFiltration _).isKernelDetermined
      (((Functor.whiskerRight (Sub.homOfLE (Local.part_mono ((cubeOld_le j).trans
        (cubeCell_le j)))) (tensorRight _)).app c).app l y)
      (pairFamilies_mem_filtration_of_old j k _ _ y.1.2) q,
      wallPairFamilies_mem_collarSub j hk _⟩

/-- The old data of the configuration are the old map. -/
theorem whiskerRight_wallPairMap :
    Functor.whiskerRight (Sub.homOfLE (Local.part_mono ((cubeOld_le j).trans (cubeCell_le j))))
        (tensorRight (wallSimplices j k)) ≫ wallPairMap j hk =
      wallPairOldMap j hk ≫ Sub.homOfLE wallOld_le_wallMiddle :=
  rfl

/-- The configuration is its families. -/
theorem wallPairMap_ι : wallPairMap j hk ≫ (wallMiddle (j + 1) (k + 1) (collarSub (j + 1))).ι =
    wallPairFamilies j hk :=
  rfl

variable {j} {c : Index (j + 2)} {l : SimplexCategoryᵒᵖ}
  (z : (((corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight (wallSimplices j k)) ⋙
    tensorRight (Δ[1] : SSet.{0})).obj c).obj l)

/-- **On the boundary the moving boxes are in the class before.** -/
theorem wallBendFamilies_boundary (hz : (part (boundary 1 (cubeIndex (j + 2)))).Mem z.1.1) :
    (wallOld (j + 1) (k + 1) (collarSub (j + 1))).Mem (((wallBendFamilies j hk).app c).app l z) :=
  ⟨fun q _ ↦ (wallBendFamilies_data hk (isOpenCondition_isInFiltration _).isKernelDetermined z).2
    (CobordismGeneral.Generation.bendFamilies_boundary _ (spaceBend z) hz _) q,
    wallBendFamilies_mem_collarSub j hk z⟩

/-- **At the end they are in the class before.** -/
theorem finish_wallBendFamilies_mem
    (y : ((corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight (wallSimplices j k)).obj c).obj l) :
    (wallOld (j + 1) (k + 1) (collarSub (j + 1))).Mem
      (((finish _ ≫ wallBendFamilies j hk).app c).app l y) := by
  let z := ((finish (corep (Index.mk 1 (cubeIndex (j + 2))) ⋙
    tensorRight (wallSimplices j k))).app c).app l y
  have e : spaceBend z = ((finish (corep (Index.mk 1 (cubeIndex (j + 2))) ⋙
      tensorRight (framingSimplices (k + 1) (j + 2)))).app c).app l
        (y.1, (framingsOfWall j k).app l y.2) := rfl
  change (wallOld (j + 1) (k + 1) (collarSub (j + 1))).Mem
    (((wallBendFamilies j hk).app c).app l z)
  refine ⟨fun q _ ↦ (wallBendFamilies_data hk (isOpenCondition_isInFiltration _).isKernelDetermined
    z).2 ?_ q, wallBendFamilies_mem_collarSub j hk z⟩
  have h : (CobordismGeneral.Generation.filtration (j + 1) (k + 1)).Mem
      (((finish _ ≫ bendFamilies j k (hk.trans (Nat.le_succ _))).app c).app l
        ((y.1, (framingsOfWall j k).app l y.2) : ((corep (Index.mk 1 (cubeIndex (j + 2))) ⋙
          tensorRight (framingSimplices (k + 1) (j + 2))).obj c).obj l)) :=
    CobordismGeneral.Generation.finish_bendFamilies_mem _ _ _
  rw [e]
  exact h

/-- **At the middle time off the boundary they are outside the middle.** -/
theorem wallBendFamilies_middle (s : Canon.TopologicalSimplex l.unop.len)
    (hz : ¬ (part (boundary 1 (cubeIndex (j + 2)))).Mem z.1.1)
    (hs : (edgeParam z.2 s : ℝ) = 1 / 2) :
    ¬ (wallMiddle (j + 1) (k + 1) (collarSub (j + 1))).Mem
      (((wallBendFamilies j hk).app c).app l z) := fun h ↦
  CobordismGeneral.Generation.bendFamilies_middle _ (spaceBend z) s hz hs
    ((wallBendFamilies_data hk (isOpenCondition_isBeforeBirths _).isKernelDetermined z).1
      ((centresOnWall_wallBendFamilies hk z).atWall_isCriticalIn_iff.1 h.1))

/-- **At the start only the boundary is in the class before.** -/
theorem mem_boundary_of_start_wallBendFamilies
    (y : ((corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight (wallSimplices j k)).obj c).obj l)
    (hy : (wallOld (j + 1) (k + 1) (collarSub (j + 1))).Mem
      (((start _ ≫ wallBendFamilies j hk).app c).app l y)) :
    (part (boundary 1 (cubeIndex (j + 2)))).Mem y.1 := by
  let z := ((start (corep (Index.mk 1 (cubeIndex (j + 2))) ⋙
    tensorRight (wallSimplices j k))).app c).app l y
  have e : spaceBend z = ((start (corep (Index.mk 1 (cubeIndex (j + 2))) ⋙
      tensorRight (framingSimplices (k + 1) (j + 2)))).app c).app l
        (y.1, (framingsOfWall j k).app l y.2) := rfl
  change (wallOld (j + 1) (k + 1) (collarSub (j + 1))).Mem
    (((wallBendFamilies j hk).app c).app l z) at hy
  have h := (wallBendFamilies_data hk (isOpenCondition_isInFiltration _).isKernelDetermined z).1
    ((centresOnWall_wallBendFamilies hk z).atWall_isCriticalIn_iff.1 hy.1)
  rw [e] at h
  have h' : (CobordismGeneral.Generation.filtration (j + 1) (k + 1)).Mem
      (((start _ ≫ bendFamilies j k (hk.trans (Nat.le_succ _))).app c).app l
        ((y.1, (framingsOfWall j k).app l y.2) : ((corep (Index.mk 1 (cubeIndex (j + 2))) ⋙
          tensorRight (framingSimplices (k + 1) (j + 2))).obj c).obj l)) := h
  exact (CobordismGeneral.Generation.mem_boundary_of_start_bendFamilies _ _ h' :)

/-- **Off the boundary they are stars with all centres on the wall.** -/
theorem wallBendFamilies_mem_wallStarPart
    (hz : ¬ (part (boundary 1 (cubeIndex (j + 2)))).Mem z.1.1) :
    ((wallBendFamilies j hk).app c).app l z ∈
      (wallStarPart (⟨k, hk.trans (Nat.le_succ _)⟩ : Fin (j + 2)) (collarSub (j + 1)) c).obj l := by
  refine ⟨?_, wallBendFamilies_mem_collarSub j hk z, centresOnWall_wallBendFamilies hk z⟩
  have h : Nonempty (CobordismGeneral.Generation.BirthChart (⟨k, hk.trans (Nat.le_succ _)⟩ :
        Fin (j + 2)) (Relative.AxisData ⟨k, hk.trans (Nat.le_succ _)⟩)
        (((bendFamilies j k (hk.trans (Nat.le_succ _))).app c).app l (spaceBend z) :
          StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _)) ∧
      HasCriticalPointsIn (fun J : CriticalData (j + 1 + 1) ↦
        J.IsAllowed (k + 1) ∧ J.IsBirthSlope k)
        (((bendFamilies j k (hk.trans (Nat.le_succ _))).app c).app l (spaceBend z) :
          StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _) :=
    CobordismGeneral.Generation.bendFamilies_mem_starPart _ c (spaceBend z) hz
  rw [bendFamilies_framingsOfWall hk] at h
  obtain ⟨⟨K⟩, hσ⟩ := h
  exact ((isWallModel_longCubeGrid j hk).reindex _).starData_family _ _ _
    (CobordismGeneral.Generation.ends_of_notMem_boundary z.1.1 hz).1 K hσ

/-- **The moving box is a bordism of the step.** -/
theorem wallBendFamilies_mem_wallBirthStep (u : (wallSimplices j k).obj l)
    (t : (Δ[1] : SSet.{0}).obj l) :
    (wallBirthStep (⟨k, hk.trans (Nat.le_succ _)⟩ : Fin (j + 2)) (collarSub (j + 1))).Mem
      (((wallBendFamilies j hk).app _).app l ((𝟙 (Index.mk 1 (cubeIndex (j + 2))), u), t)) :=
  (Relative.wallStarPart_sup_wallMiddle (⟨k, hk.trans (Nat.le_succ _)⟩ : Fin (j + 2))
    (d := Index.mk 1 (cubeIndex (j + 2)))).le l (Or.inl (wallBendFamilies_mem_wallStarPart hk
      ((𝟙 (Index.mk 1 (cubeIndex (j + 2))), u), t)
      ((CobordismGeneral.Generation.notMem_boundary_iff _).2
        ⟨fun _ ↦ Fin.succ_ne_zero _, fun _ ↦ ⟨rfl, rfl⟩⟩)))

end CobordismProgram.Collar
