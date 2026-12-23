import Canon.CobordismGeneral.Generation.Proofs.Models.PairClasses
import Canon.CobordismGeneral.Generation.Proofs.Pairs.CellForm
import Canon.CobordismProgram.Wall.Proofs.Collar.StepsLocal
import Canon.CobordismProgram.Wall.Proofs.Models.WallPairs

/-!
# The upper left boxes attach the middles of the steps along the wall

Over the upper left box of a configuration of pairs on the wall the standard cubic is concave, so
its members have the Morse form of the upper index and their Morse points are on the wall with the
framings of the models as rows.  These framings are homotopic to the parameters.  So among collared
bordisms these boxes attach the middle of the step along the wall.

## Main definitions

* `CobordismProgram.Collar.wallPairReading`: the framings of the models read at the parameters.

## Main results

* `CobordismProgram.Collar.isWeakEquivalence_readingMap_wallPairReading`.
* `CobordismProgram.Collar.exists_attached_wallUpperLeft`: the attachment.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Set Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (Index Sub IsLocal boundary part corep upperLeftVertices)
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Sites (pairProfile cellProfile pairGrid singReading)
open CobordismGeneral (labelType CriticalData IsFrameChart criticalData HasCriticalPointsIn)
open CobordismGeneral.Generation (Coord cubeIndex cubeBox cubePairIndex cubeRegion pairCubeGrid
  upperLeftRegion faceGrid colour colour_faceHom_comp prefixGrid_cubeBox_last
  zero_mem_prefixGrid_cubeBox
  isBirthModel_pairCubeGrid framingLabel orthLast shearedLast linearIndependent_shearedLast
  continuous_shearedLast initVectors frameProjection_eq_sum cellFamily app_eq_map IsMorseStepData
  morseFormPart_univ mem_singleSub_siteParts_iff isReadable_framingRows isOpenCondition_morseStep
  timedRows foldProfile modelForm)
open CobordismProgram.Relative (WallFramingSpace wallMiddle wallOld wallMorseStep
  wallOld_le_wallMiddle)
open CobordismProgram.Models (framingOfWall)
open scoped unitInterval

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Collar

variable (j k : ℕ)

/-- The framings of the models, as framings in the hyperplane. -/
def wallOrthLast :
    C(WallFramingSpace (k + 1) (j + 1), WallFramingSpace (k + 1) (j + 1)) :=
  ⟨fun y ↦ ⟨(wallPairFraming j k y).1, (wallPairFraming j k y).2, wallPairFraming_last j k y⟩,
    (continuous_subtype_val.comp (wallPairFraming j k).continuous).subtype_mk _⟩

/-- The sheared framings stay in the hyperplane. -/
theorem shearedLast_framingOfWall_last (t : ℝ) (y : WallFramingSpace (k + 1) (j + 1))
    (i : Fin (k + 1)) :
    shearedLast t (framingOfWall (k + 1) (j + 1) y) i (Fin.last (j + 1)) = 0 := by
  cases i using Fin.lastCases with
  | cast l => simp [shearedLast, initVectors, Fin.init, framingOfWall, y.2.2]
  | last =>
    simp [shearedLast, frameProjection_eq_sum, Finset.sum_apply, initVectors, Fin.init,
      framingOfWall, y.2.2]

/-- **The framings of the models are homotopic to the parameters.** -/
theorem homotopic_wallOrthLast :
    (ContinuousMap.id (WallFramingSpace (k + 1) (j + 1))).Homotopic (wallOrthLast j k) :=
  ⟨{  toFun := fun q ↦ ⟨shearedLast q.1 (framingOfWall _ _ q.2),
        linearIndependent_shearedLast _ _, shearedLast_framingOfWall_last j k _ _⟩
      continuous_toFun := (continuous_shearedLast.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          ((framingOfWall (k + 1) (j + 1)).continuous.comp continuous_snd))).subtype_mk _
      map_zero_left := fun y ↦ Subtype.ext (by
        simp only [shearedLast, Set.Icc.coe_zero, zero_smul, sub_zero]
        exact Fin.snoc_init_self (framingOfWall (k + 1) (j + 1) y).1)
      map_one_left := fun y ↦ rfl }⟩

/-- The framings of the models read at the parameters. -/
def wallPairReading :
    DimensionOne.SimplexReading (wallSimplices j k) (WallFramingSpace (k + 1) (j + 1)) where
  read _ u := (wallOrthLast j k).comp ((singReading _).read u)
  read_map _ _ f u := by
    rw [(singReading _).read_map]
    rfl

/-- **Reading the framings of the models is a weak equivalence.** -/
theorem isWeakEquivalence_readingMap_wallPairReading :
    Canon.IsWeakEquivalence (Sites.readingMap (wallPairReading j k)) :=
  Canon.IsWeakEquivalence.toSSet_map (X := TopCat.of (WallFramingSpace (k + 1) (j + 1)))
    (Y := TopCat.of (WallFramingSpace (k + 1) (j + 1)))
    { toFun := wallOrthLast j k
      invFun := ContinuousMap.id _
      left_inv := by simpa using (homotopic_wallOrthLast j k).symm
      right_inv := by simpa using (homotopic_wallOrthLast j k).symm }

variable {j k} (hk : k + 1 ≤ j + 1) {l : SimplexCategoryᵒᵖ}

omit hk in
/-- The intervals of the cell in the last two directions. -/
theorem wallUpperLeft_intervals (y : WallFramingSpace (k + 1) (j + 1)) :
    let D := faceGrid (pairCubeGrid (WallFramingSpace (k + 1) (j + 1)) j)
      (((upperLeftRegion j).app _).app l (𝟙 (Index.mk 1 (cubeIndex (j + 2))))).1
    (D.lo (Fin.last j).castSucc 0 y = -4 ∧ D.hi (Fin.last j).castSucc (Fin.last _) y = -1 / 64) ∧
      D.lo (Fin.last (j + 1)) 0 y = 1 / 16 ∧ D.hi (Fin.last (j + 1)) (Fin.last _) y = 3 := by
  intro D
  exact ⟨⟨(DFunLike.congr_fun (prefixGrid_cubeBox_last (pairGrid _) upperLeftVertices j
      (Fin.last j).castSucc 0 rfl 0).1 y).trans rfl,
    (DFunLike.congr_fun (prefixGrid_cubeBox_last (pairGrid _) upperLeftVertices j
      (Fin.last j).castSucc 0 rfl 1).2 y).trans rfl⟩,
    (DFunLike.congr_fun (prefixGrid_cubeBox_last (pairGrid _) upperLeftVertices j
      (Fin.last (j + 1)) 1 rfl 0).1 y).trans rfl,
    (DFunLike.congr_fun (prefixGrid_cubeBox_last (pairGrid _) upperLeftVertices j
      (Fin.last (j + 1)) 1 rfl 1).2 y).trans rfl⟩

omit hk in
/-- The standard cubic is concave over the cell. -/
theorem deriv_deriv_pairProfile_neg_of_wallUpperLeft (y : WallFramingSpace (k + 1) (j + 1))
    (X : ℝ)
    (hX : X ∈ Ioo
      ((faceGrid (pairCubeGrid (WallFramingSpace (k + 1) (j + 1)) j)
        (((upperLeftRegion j).app _).app l (𝟙 (Index.mk 1 (cubeIndex (j + 2))))).1).lo
          (Fin.last j).castSucc 0 y)
      ((faceGrid (pairCubeGrid (WallFramingSpace (k + 1) (j + 1)) j)
        (((upperLeftRegion j).app _).app l (𝟙 (Index.mk 1 (cubeIndex (j + 2))))).1).hi
          (Fin.last j).castSucc (Fin.last _) y)) :
    deriv (deriv fun x ↦ pairProfile 0 x) X < 0 := by
  rw [(wallUpperLeft_intervals (l := l) y).1.2] at hX
  rw [CobordismGeneral.Generation.deriv_deriv_pairProfile]
  linarith [hX.2]

omit hk in
/-- The cell keeps the colour. -/
theorem colour_upperLeft :
    colour (k := cubePairIndex j)
        (((upperLeftRegion j).app _).app l (𝟙 (Index.mk 1 (cubeIndex (j + 2))))).1 =
      some (0 : Fin 1) :=
  (colour_faceHom_comp (cubeBox j upperLeftVertices)
    (𝟙 (Index.mk 1 (cubeIndex (j + 2))))).trans (finSuccEquiv_succ (n := 1) (0 : Fin 1))

/-- The configuration at the cell. -/
abbrev wallUpperLeftMap :
    corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight (wallSimplices j k) ⟶
    fieldBord (labelType (j + 2)) :=
  Functor.whiskerRight (upperLeftRegion j) (tensorRight _) ≫ wallPairFamilies j hk

/-- **The cell is in the step of the upper index along the wall.** -/
theorem wallUpperLeftMap_mem_wallMorseStep {d : Index (j + 2)}
    (z : ((corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight (wallSimplices j k)).obj d).obj l) :
    (wallMorseStep (j + 1) (k + 1) (collarSub (j + 1))).Mem
      (((wallUpperLeftMap hk).app d).app l z) := by
  rw [app_eq_map _ z]
  refine (wallMorseStep (j + 1) (k + 1) (collarSub (j + 1))).mem_app z.1 ?_
  let z₀ := ((upperLeftRegion j).app _).app l (𝟙 (Index.mk 1 (cubeIndex (j + 2))))
  let g := (singReading (WallFramingSpace (k + 1) (j + 1))).read z.2
  have hm := isBirthModel_pairCubeGrid (P := WallFramingSpace (k + 1) (j + 1)) (k + 1) z₀.1 z₀.2
  have h := hm.isProfileModel_standardFrame (wallPairFraming j k) k.succ_pos
    (hk.trans (Nat.le_succ _))
  have hW := (isWallModel_pairCubeGrid j hk).reindex
    (fun r ↦ Local.vertexMap z₀.1 r)
  have hta := (framingLabel (wallPairFraming j k)).continuous.continuousOn
    (s := {q | CobordismGeneral.Generation.profileTimes (timedRows (wallPairFraming j k))
      (foldProfile j fun q : ℝ × WallFramingSpace (k + 1) (j + 1) ↦ pairProfile 0 q.1)
      (modelForm (wallPairFraming j k) k) q ∈
        (faceGrid (pairCubeGrid (WallFramingSpace (k + 1) (j + 1)) j) z₀.1).span q.2})
  refine ⟨(mem_singleSub_siteParts_iff _ fun τ W hW hτ ↦ morseFormPart_univ τ W hW hτ).2
    ⟨fun p _ _ ↦ hW.hasCriticalPointsIn_family h hta g
        (isOpenCondition_morseStep (k + 1)).isKernelDetermined
        (hm.hasCriticalPointsIn_isMorseStepData (wallPairFraming j k) k.succ_pos
          (hk.trans (Nat.le_succ _)) g fun s ↦ deriv_deriv_pairProfile_neg_of_wallUpperLeft _) p,
      Or.inr (hW.isMorseForm_family h hta g (Option.isSome_iff_exists.2 ⟨_, colour_upperLeft⟩)
        (h.morseFormPart_birth g (Option.isSome_iff_exists.2 ⟨_, colour_upperLeft⟩) k.succ_pos
          (G := fun q ↦ cellProfile q.1)
          (IsSmoothAlongFibres.of_contDiff Sites.contDiff_cellProfile) (fun _ X ↦ ?_)
          fun p X hX ↦ ?_))⟩,
    wallPairFamilies_mem_collarSub j hk (z₀, z.2)⟩
  · have h := Sites.isConcave_cellProfile X
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h
    exact h
  · rw [(wallUpperLeft_intervals (l := l) p).1.2] at hX
    exact (Sites.eqOn_cellProfile (show X ≤ -1 / 64 from hX.2.le)).symm

/-- **The Morse points of the cell are on the wall with the framings read there as rows.** -/
theorem exists_morseChart_wallUpperLeft (l : SimplexCategoryᵒᵖ)
    (u : (wallSimplices j k).obj l) (s : Canon.TopologicalSimplex l.unop.len) :
    ∃ (p : (cellFamily (wallUpperLeftMap hk) u).family.total)
      (c : Coord (j + 2) → Bordism.Ambient (j + 2)), p.1.2 = s ∧ p.1.1.1 0 = 0 ∧
      IsFrameChart (fibre (cellFamily (wallUpperLeftMap hk) u).family.total p.1.2) p.1.1
        (value (cellFamily (wallUpperLeftMap hk) u) p).1 c ∧
      fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last (j + 1))) 0 = 0 ∧
      (criticalData c (value (cellFamily (wallUpperLeftMap hk) u) p).2).IsMorse (k + 1) ∧
      (criticalData c (value (cellFamily (wallUpperLeftMap hk) u) p).2).framingRows (k + 1) =
        ((wallPairReading j k).read u s).1 := by
  let z₀ := ((upperLeftRegion j).app _).app l (𝟙 (Index.mk 1 (cubeIndex (j + 2))))
  let g := (singReading (WallFramingSpace (k + 1) (j + 1))).read u
  have hm := isBirthModel_pairCubeGrid (P := WallFramingSpace (k + 1) (j + 1)) (k + 1) z₀.1 z₀.2
  have h := hm.isProfileModel_standardFrame (wallPairFraming j k) k.succ_pos
    (hk.trans (Nat.le_succ _))
  have hW := (isWallModel_pairCubeGrid j hk).reindex
    (fun r ↦ Local.vertexMap z₀.1 r)
  obtain ⟨⟨h₀, h₀'⟩, h₁, h₁'⟩ := wallUpperLeft_intervals (j := j) (k := k) (l := l) (g s)
  obtain ⟨x, c, hx, hc, hcrit, hM, hrows⟩ := hm.exists_morseChart_of_axis (wallPairFraming j k)
    k.succ_pos (hk.trans (Nat.le_succ _)) g
    (fun s ↦ deriv_deriv_pairProfile_neg_of_wallUpperLeft _) (colour_upperLeft (l := l)) s
    (X := -1)
    (fun r hr ↦ zero_mem_prefixGrid_cubeBox (pairGrid (WallFramingSpace (k + 1) (j + 1)))
      upperLeftVertices j r hr _)
    (by rw [h₀, h₀']; norm_num) (by rw [h₁, h₁']; norm_num [pairProfile])
    (by rw [show (fun x ↦ pairProfile 0 x) = pairProfile 0 from rfl,
      (Sites.iteratedDeriv_pairProfile 0 (-1)).1]; norm_num)
  obtain ⟨y, c', hys, h0, hc', hcrit', hM', hf⟩ := hW.exists_chart_family h
    (framingLabel (wallPairFraming j k)).continuous.continuousOn g
    (isReadable_framingRows (k + 1)) hc hcrit hM
  exact ⟨y, c', hys.trans hx, h0, hc', hcrit', hM', hf.trans hrows⟩

/-- **The upper left boxes attach the middle of the step along the wall.** -/
theorem exists_attached_wallUpperLeft
    (Φ : corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight (wallSimplices j k) ⟶
      (wallMiddle (j + 1) (k + 1) (collarSub (j + 1))).toDiagram)
    (hΦ : Φ ≫ (wallMiddle (j + 1) (k + 1) (collarSub (j + 1))).ι = wallUpperLeftMap hk) :
    ∃ (P : Local.Diagram (j + 2))
      (w₀ : (part (boundary 1 (cubeIndex (j + 2)))).toDiagram ⋙ tensorRight (wallSimplices j k) ⟶
        (wallOld (j + 1) (k + 1) (collarSub (j + 1))).toDiagram)
      (a : (wallOld (j + 1) (k + 1) (collarSub (j + 1))).toDiagram ⟶ P)
      (c : corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight (wallSimplices j k) ⟶ P)
      (e : P ⟶ (wallMiddle (j + 1) (k + 1) (collarSub (j + 1))).toDiagram),
      IsPushout w₀ (Functor.whiskerRight (part (boundary 1 (cubeIndex (j + 2)))).ι
          (tensorRight (wallSimplices j k))) a c ∧
        IsLocal e ∧ a ≫ e = Sub.homOfLE wallOld_le_wallMiddle ∧ c ≫ e = Φ :=
  exists_attached_wallMiddle (wallUpperLeftMap hk) (wallPairReading j k)
    (hk.trans (Nat.le_succ _)) (exists_morseChart_wallUpperLeft hk)
    (wallUpperLeftMap_mem_wallMorseStep hk)
    (isWeakEquivalence_readingMap_wallPairReading j k) Φ hΦ

end CobordismProgram.Collar
