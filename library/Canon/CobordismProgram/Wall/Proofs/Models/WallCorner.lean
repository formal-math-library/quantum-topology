import Canon.CobordismGeneral.Generation.Proofs.Cap.Attached
import Canon.CobordismProgram.Wall.Proofs.Collar.Hessian
import Canon.CobordismProgram.Wall.Proofs.Models.WallForms
import Canon.CobordismProgram.Wall.Proofs.Models.WallMap
import Canon.CobordismProgram.Wall.Proofs.Relative.MorseAttached

/-!
# The path lowering a corner on the wall

The framing of the corner of a pair of indices zero and one is the first coordinate vector, in
the hyperplane of the wall.  So the cubes lowering the corner, with the positions of the wall, are
collared bordisms with all centres on the wall and data of the middle of the step of minima, old
on the boundary, and at the end of the path the cube has a minimum on the wall.

## Main definitions

* `CobordismProgram.Collar.wallCornerPath j`, `wallCornerEnd j`: the path and its end.

## Main results

* `CobordismProgram.Collar.wallCornerPath_mem_wallMiddle`, `wallCornerPath_mem_wallOld`.
* `CobordismProgram.Collar.wallCornerEnd_mem_wallMorseStep`, `exists_minimum_wallCornerEnd`.
* `CobordismProgram.Collar.insertParam_wallCornerEnd`: the path ends at the end cube.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (Index Sub boundary part corep insertParam)
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Sites (pairProfile intervalReading)
open CobordismGeneral (labelType CriticalData HasCriticalPointsIn IsFrameChart criticalData)
open CobordismGeneral.Generation (Coord cubeIndex cornerCubeGrid cornerFraming cornerProfile
  foldProfile timedRows modelForm framingLabel isProfileModel_corner cornerPath
  cornerPath_mem_filtration cornerPath_mem_filtration_zero cornerEnd exists_convex_cornerEnd
  exists_minimum_cornerEnd isSome_colour_id isMorseStepData_zero cellFamily app_eq_map colour
  framingSimplices isInFiltration_one_iff morseFormPart morseFormPart_univ isReadable_framingRows
  mem_singleSub_siteParts_iff isOpenCondition_morseStep isOpenCondition_isInFiltration
  isOpenCondition_isBeforeBirths isRegular_criticalData)
open CobordismProgram.Relative (WallFramingSpace wallMiddle wallOld wallMorseStep)
open scoped unitInterval

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Collar

variable (j : ℕ)

/-- **The model of the corner suits the positions of the wall.** -/
theorem isWallModel_corner :
    IsWallModel (cornerCubeGrid j) (timedRows (cornerFraming j)) (foldProfile j cornerProfile)
      (modelForm (cornerFraming j) 0) := by
  obtain ⟨R, hR⟩ := (isCompact_range (f := fun p : I ↦ fun r : Fin (j + 2) ↦
    max |(cornerCubeGrid j).lo r 0 p| |(cornerCubeGrid j).hi r (Fin.last _) p|)
      (by fun_prop)).isBounded.exists_norm_le
  have hbox : ∀ r p, |(cornerCubeGrid j).lo r 0 p| ≤ R ∧
      |(cornerCubeGrid j).hi r (Fin.last _) p| ≤ R := fun r p ↦ by
    have h := ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (fun r : Fin (j + 2) ↦
      max |(cornerCubeGrid j).lo r 0 p| |(cornerCubeGrid j).hi r (Fin.last _) p|) r)).trans
      (hR _ (mem_range_self p))
    rw [abs_of_nonneg (le_max_of_le_left (abs_nonneg _))] at h
    exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
  obtain ⟨R', hR'⟩ := ((isCompact_Icc (a := -R) (b := R)).image_of_continuousOn
    (f := pairProfile 0) (by unfold pairProfile; fun_prop)).isBounded.exists_norm_le
  refine isWallModel_timedRows (fun p i ↦ ?_) (fun i hi ↦ absurd hi i.1.not_lt_zero) ⟨R, hbox⟩
    ⟨R', fun x p hx ↦ ?_⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [cornerFraming, CobordismGeneral.Values.coordinateTuple]
  · have h := hx (Fin.last j)
    have hmem : x (Fin.last j) ∈ Icc (-R) R :=
      ⟨by linarith [(abs_le.1 (hbox (Fin.last j).castSucc p).1).1, h.1],
        by linarith [(abs_le.1 (hbox (Fin.last j).castSucc p).2).2, h.2]⟩
    exact (abs_le.1 ((Real.norm_eq_abs _).symm.trans_le (hR' _ (mem_image_of_mem _ hmem)))).1

/-- **The path of cubes on the wall.** -/
def wallCornerPath : corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    fieldBord (labelType (j + 2)) :=
  wallProfileMap (framingLabel (cornerFraming j)) (isWallModel_corner j) (𝟙 _)
    (fun x ↦ isProfileModel_corner x) intervalReading

/-- The parameters of the minimum, read as the end of the path. -/
def wallEndReading :
    DimensionOne.SimplexReading (TopCat.toSSet.obj (TopCat.of (WallFramingSpace 0 (j + 1)))) I where
  read _ _ := ContinuousMap.const _ 1
  read_map _ _ _ _ := rfl

/-- The cube on the wall at the end of the path. -/
def wallCornerEnd : corep (Index.mk 1 (cubeIndex (j + 2))) ⋙
    tensorRight (TopCat.toSSet.obj (TopCat.of (WallFramingSpace 0 (j + 1)))) ⟶
      fieldBord (labelType (j + 2)) :=
  wallProfileMap (framingLabel (cornerFraming j)) (isWallModel_corner j) (𝟙 _)
    (fun x ↦ isProfileModel_corner x) (wallEndReading j)

/-- **The path ends at the end cube.** -/
theorem insertParam_wallCornerEnd
    (t : (TopCat.toSSet.obj (TopCat.of (WallFramingSpace 0 (j + 1)))) _⦋0⦌) :
    insertParam (corep (Index.mk 1 (cubeIndex (j + 2)))) t ≫ wallCornerEnd j =
      insertParam (corep (Index.mk 1 (cubeIndex (j + 2))))
        ((SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌)) ≫ wallCornerPath j := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  refine congrArg (fun g : C(Canon.TopologicalSimplex l.unop.len, I) ↦
    faceWallFamily (framingLabel (cornerFraming j)) (isWallModel_corner j)
      (isProfileModel_corner z) g) (ContinuousMap.ext fun x ↦ ?_)
  change (1 : I) = intervalReading.read ((Δ[1] : SSet.{0}).map
    (SimplexCategory.const l.unop ⦋0⦌ 0).op (SSet.stdSimplex.obj₀Equiv.symm 1)) x
  rw [intervalReading.read_map]
  exact (Subtype.ext ((edgeParam_const (L := op ⦋0⦌) 1 _).trans (by simp))).symm

variable {j}

section Path

variable {d : Index (j + 2)} {l : SimplexCategoryᵒᵖ}
  (y : ((corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight (Δ[1] : SSet.{0})).obj d).obj l)

/-- The cubes are collared. -/
theorem wallCornerPath_mem_collarSub :
    (collarSub (j + 1)).Mem (((wallCornerPath j).app d).app l y) :=
  hasCollar_wallProfileMap (framingLabel (cornerFraming j)) (isWallModel_corner j) (𝟙 _)
    (fun x ↦ isProfileModel_corner x) intervalReading (fun _ _ ↦ rfl) y

/-- **They are in the middle of the step of minima.** -/
theorem wallCornerPath_mem_wallMiddle :
    (wallMiddle (j + 1) 0 (collarSub (j + 1))).Mem (((wallCornerPath j).app d).app l y) :=
  ⟨fun p _ ↦ ((isWallModel_corner j).reindex _).hasCriticalPointsIn_family
      (isProfileModel_corner y.1) (framingLabel (cornerFraming j)).continuous.continuousOn _
      (isOpenCondition_isBeforeBirths 0).isKernelDetermined
      (fun q c hc hcrit ↦ isInFiltration_one_iff.1 (cornerPath_mem_filtration y q c hc hcrit)) p,
    wallCornerPath_mem_collarSub y⟩

/-- **Their boundary is old**: it has no critical points. -/
theorem wallCornerPath_mem_wallOld
    (hy : Local.face (y.1 : Index.mk 1 (cubeIndex (j + 2)) ⟶ d) ∈
      boundary 1 (cubeIndex (j + 2))) :
    (wallOld (j + 1) 0 (collarSub (j + 1))).Mem (((wallCornerPath j).app d).app l y) :=
  ⟨fun p _ ↦ ((isWallModel_corner j).reindex _).hasCriticalPointsIn_family
      (isProfileModel_corner y.1) (framingLabel (cornerFraming j)).continuous.continuousOn _
      (isOpenCondition_isInFiltration 0).isKernelDetermined
      (cornerPath_mem_filtration_zero y hy) p,
    wallCornerPath_mem_collarSub y⟩

end Path

/-- **The end cube is in the step of minima on the wall.** -/
theorem wallCornerEnd_mem_wallMorseStep {d : Index (j + 2)} {l : SimplexCategoryᵒᵖ}
    (z : ((corep (Index.mk 1 (cubeIndex (j + 2))) ⋙
      tensorRight (TopCat.toSSet.obj (TopCat.of (WallFramingSpace 0 (j + 1))))).obj d).obj l) :
    (wallMorseStep (j + 1) 0 (collarSub (j + 1))).Mem (((wallCornerEnd j).app d).app l z) := by
  rw [app_eq_map _ z]
  refine (wallMorseStep (j + 1) 0 (collarSub (j + 1))).mem_app z.1 ?_
  obtain ⟨G, hG, hB, hGeq⟩ := exists_convex_cornerEnd (j := j)
  have h := isProfileModel_corner (𝟙 (Index.mk 1 (cubeIndex (j + 2))))
  have hW := (isWallModel_corner j).reindex
    (fun r ↦ Local.vertexMap (𝟙 (Index.mk 1 (cubeIndex (j + 2)))) r)
  have hta := (framingLabel (cornerFraming j)).continuous.continuousOn
    (s := {q | CobordismGeneral.Generation.profileTimes (timedRows (cornerFraming j))
      (foldProfile j cornerProfile) (modelForm (cornerFraming j) 0) q ∈
        (CobordismGeneral.Generation.faceGrid (cornerCubeGrid j)
          (𝟙 (Index.mk 1 (cubeIndex (j + 2))))).span q.2})
  refine ⟨(mem_singleSub_siteParts_iff _ fun τ W hW hτ ↦ morseFormPart_univ τ W hW hτ).2
    ⟨fun p _ _ ↦ hW.hasCriticalPointsIn_family h hta _
        (isOpenCondition_morseStep 0).isKernelDetermined
        (fun q c hc hcrit ↦ isMorseStepData_zero (h.hasCriticalPointsIn_isMorse_zero hta
          ((wallEndReading j).read z.2) G hB (fun v _ hv ↦ hGeq v hv) q c hc hcrit)) p,
      Or.inr (hW.isMorseForm_family h hta _ isSome_colour_id
        (h.morseFormPart_zero hta ((wallEndReading j).read z.2) G hG hB
          (fun v _ hv ↦ hGeq v hv) isSome_colour_id))⟩,
    hasCollar_wallProfileMap (framingLabel (cornerFraming j)) (isWallModel_corner j) (𝟙 _)
      (fun x ↦ isProfileModel_corner x) (wallEndReading j) (fun _ _ ↦ rfl) _⟩

/-- **The end cube has a minimum on the wall.** -/
theorem exists_minimum_wallCornerEnd (l : SimplexCategoryᵒᵖ)
    (u : (TopCat.toSSet.obj (TopCat.of (WallFramingSpace 0 (j + 1)))).obj l)
    (s : Canon.TopologicalSimplex l.unop.len) :
    ∃ (p : (cellFamily (wallCornerEnd j) u).family.total)
      (c : Coord (j + 2) → Bordism.Ambient (j + 2)), p.1.2 = s ∧ p.1.1.1 0 = 0 ∧
      IsFrameChart (fibre (cellFamily (wallCornerEnd j) u).family.total p.1.2) p.1.1
        (value (cellFamily (wallCornerEnd j) u) p).1 c ∧
      fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last (j + 1))) 0 = 0 ∧
      (criticalData c (value (cellFamily (wallCornerEnd j) u) p).2).IsMorse 0 := by
  obtain ⟨G, hG, hB, hGeq⟩ := exists_convex_cornerEnd (j := j)
  let v : (framingSimplices 0 (j + 2)).obj l :=
    ((TopCat.of (CobordismGeneral.Generation.FramingSpace 0 (j + 2))).toSSetObjEquiv l).symm
      (ContinuousMap.const _ ⟨Fin.elim0, linearIndependent_empty_type⟩)
  obtain ⟨x, c, hx, hc, hcrit⟩ := exists_minimum_cornerEnd l v s
  have h := isProfileModel_corner (𝟙 (Index.mk 1 (cubeIndex (j + 2))))
  have hW := (isWallModel_corner j).reindex
    (fun r ↦ Local.vertexMap (𝟙 (Index.mk 1 (cubeIndex (j + 2)))) r)
  have hm := h.hasCriticalPointsIn_isMorse_zero
    (framingLabel (cornerFraming j)).continuous.continuousOn
    ((wallEndReading j).read u) G hB (fun v _ hv ↦ hGeq v hv) x c hc hcrit
  obtain ⟨y, c', hys, h0, hc', hcrit', hm', -⟩ := hW.exists_chart_family h
    (framingLabel (cornerFraming j)).continuous.continuousOn ((wallEndReading j).read u)
    (isReadable_framingRows 0) hc hcrit hm
  exact ⟨y, c', hys.trans hx, h0, hc', hcrit', hm'⟩

end CobordismProgram.Collar
