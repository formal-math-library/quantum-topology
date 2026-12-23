import Canon.CobordismGeneral.Values.Proofs.CapBoundary.RoundPositions
import Canon.CobordismProgram.Wall.Proofs.Base.Cap.WallBlend
import Canon.CobordismProgram.Wall.Proofs.Base.CornerPairs
import Canon.CobordismProgram.Wall.Proofs.Models.WallCap

/-!
# The cap on the wall moved to the round cap with coordinate positions

The framing of the corner stays in the hyperplane of the wall while the profile of the cap becomes
a parabola and then that of the paraboloid, so these models suit the positions of the wall, which
may then be moved to the coordinates.  All stages are collared and over the boundary of the corner
they have no critical points, so they are regular walls there and the pairs form passes along them.

## Main definitions

* `CobordismProgram.Walls.wallModelCap`, `wallModelBoundary`: a path of caps on the wall.
* `CobordismProgram.Walls.roundWallCap`, `roundWallCapBoundary`: the cap at the end.

## Main results

* `CobordismProgram.Walls.isPairsForm_roundWallCap`: **pairs with the cap on the wall are pairs
  with the round cap on the wall.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix HigherCat Canon Canon.Bordism
open CobordismLow
open CobordismLow.Local (Index part part_mono Sub Sub.homOfLE insertParam pairIndex)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (pairGrid pairProfile intervalReading singReading)
open CobordismGeneral (forgetLabels labelType)
open CobordismGeneral.Generation (Coord FramingSpace cubePairIndex cubeCorner cubeCornerBoundary
  cubeCornerBoundary_le cubeCorner_le_region cubeRegion prefixGrid prefixGrid_congr pairCubeGrid
  pairCubeGrid_eq foldProfile timedRows modelForm framingLabel standardFrame profileTimes faceGrid
  colour)
open CobordismGeneral.Values (IsCornerProfile cubeSqueezeGrid IsPairsForm presentedCaps cubeAll
  flattenProfile roundProfile roundEndProfile isCornerProfile_flatten isCornerProfile_round
  isCornerProfile_roundEnd roundFraming flatFraming roundEndFraming roundGrid fallingWeight
  intervalReading_read norm_le_two_of_roundEnd coordinateTuple coordinateTuple_mem squeezeFactor
  pairGrid_eq_roundGrid orthLast_coordinateFraming)
open CobordismProgram.Excision (sideSub)
open CobordismProgram.Collar (IsWallModel isWallModel_timedRows wallBlendMap faceBlendFamily
  collarFiltration wallPairFamilies wallPairFamilies_app wallPairFraming wallSimplices
  isWallModel_pairCubeGrid)
open CobordismProgram.Wall (wallSide)
open CobordismProgram.Relative (WallFramingSpace)
open scoped unitInterval

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Walls

variable {j : ℕ}

/-! ### Paths of caps of a profile -/

section Path

variable (B : C(I, FramingSpace 1 (j + 2))) (hB : ∀ s i, (B s).1 i (Fin.last (j + 1)) = 0)
  {E : MovingGrid I fun r ↦ (pairIndex r).len} {μ : ℝ × I → ℝ} (h : IsCornerProfile E μ)
  (c w : C(I, I))

include hB h in
/-- The models of a profile with framing in the hyperplane suit the positions of the wall. -/
theorem isWallModel_cornerProfile :
    IsWallModel (cubeSqueezeGrid E c j) (timedRows B) (foldProfile j μ) (modelForm B 0) := by
  obtain ⟨R, hR⟩ := (isCompact_range (f := fun p : I ↦ fun r : Fin (j + 2) ↦
    max |(cubeSqueezeGrid E c j).lo r 0 p| |(cubeSqueezeGrid E c j).hi r (Fin.last _) p|)
      (by fun_prop)).isBounded.exists_norm_le
  have hbox : ∀ r p, |(cubeSqueezeGrid E c j).lo r 0 p| ≤ R ∧
      |(cubeSqueezeGrid E c j).hi r (Fin.last _) p| ≤ R := fun r p ↦ by
    have h := ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (fun r : Fin (j + 2) ↦
      max |(cubeSqueezeGrid E c j).lo r 0 p| |(cubeSqueezeGrid E c j).hi r (Fin.last _) p|)
        r)).trans
      (hR _ (mem_range_self p))
    rw [abs_of_nonneg (le_max_of_le_left (abs_nonneg _))] at h
    exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
  obtain ⟨R', hR'⟩ := ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_univ (X := I))
    ).image_of_continuousOn (h.smooth.continuousOn.mono (subset_univ _)) |>.isBounded.exists_norm_le
  refine isWallModel_timedRows hB (fun i hi ↦ absurd hi i.1.not_lt_zero) ⟨R, hbox⟩
    ⟨R', fun x p hx ↦ ?_⟩
  have h' := hx (Fin.last j)
  have hmem : x (Fin.last j) ∈ Icc (-R) R :=
    ⟨by linarith [(abs_le.1 (hbox (Fin.last j).castSucc p).1).1, h'.1],
      by linarith [(abs_le.1 (hbox (Fin.last j).castSucc p).2).2, h'.2]⟩
  exact (abs_le.1 ((Real.norm_eq_abs _).symm.trans_le
    (hR' _ (mem_image_of_mem _ ⟨hmem, mem_univ p⟩)))).1

variable {R : ℝ}
  (hR : ∀ q, profileTimes (timedRows B) (foldProfile j μ) (modelForm B 0) q ∈
    (cubeSqueezeGrid E c j).span q.2 → (1 - (w q.2 : ℝ)) * ‖q.1‖ ≤ R)

/-- The labelled models of a path of caps on the wall. -/
def wallModelPath : (part (cubeCorner j)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    fieldBord (labelType (j + 2)) :=
  wallBlendMap (framingLabel B) (isWallModel_cornerProfile B hB h c) w hR (part (cubeCorner j)).ι
    (fun x ↦ (h.isBirthModel (c := c) _ x.2).isProfileModel_standardFrame B le_rfl (by omega))
    intervalReading

/-- They are collared. -/
theorem hasCollar_wallModelPath {d : Index (j + 2)} {l : SimplexCategoryᵒᵖ}
    (y : (((part (cubeCorner j)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0})).obj d).obj l) :
    (Collar.collarSub (j + 1)).Mem (((wallModelPath B hB h c w hR).app d).app l y) :=
  ((isWallModel_cornerProfile B hB h c).reindex _).hasCollar_blendFamily w
    (fun q hq ↦ hR q (MovingGrid.span_reindex_subset _ _ q.2 hq))
    ((h.isBirthModel (c := c) _ y.1.2).isProfileModel_standardFrame B le_rfl (by omega))
    (framingLabel B).continuous.continuousOn _ fun _ _ ↦ rfl

/-- **A path of caps on the wall.** -/
def wallModelCap : (part (cubeCorner j)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    (sideSub (wallSide (j + 1))).toDiagram :=
  Sub.lift (wallModelPath B hB h c w hR ≫ forgetLabels (j + 2)) _ fun y ↦ by
    have ha := Folded.isAdmissible_labelledWallSide_of_hasCollar
      (hasCollar_wallModelPath B hB h c w hR y)
    exact ⟨fun p h0 ↦ ha.1 ⟨p.1, p.2⟩ h0, fun i i' p hi h0 ↦ ha.2 i i' ⟨p.1, p.2⟩ hi h0⟩

/-- Over the boundary of the corner these caps are collared without critical points. -/
def wallModelBoundaryCollar :
    (part (cubeCornerBoundary j)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      (collarFiltration (j + 1) 0).toDiagram :=
  Sub.lift (Functor.whiskerRight (Sub.homOfLE (part_mono (cubeCornerBoundary_le j))) _ ≫
    wallModelPath B hB h c w hR) _ fun {_ _} y ↦ by
    have hM := (h.isBirthModel (c := c) _ (cubeCornerBoundary_le j y.1.2)
      ).isProfileModel_standardFrame B le_rfl (by omega)
    have hf : CobordismGeneral.HasCriticalPointsIn (fun J ↦ J.IsInFiltration 0)
        (hM.family (framingLabel B).continuous.continuousOn (intervalReading.read y.2)) :=
      CobordismGeneral.Generation.IsProfileModel.hasCriticalPointsIn_of_axis_zero B hM h.smooth _
        fun ho _ _ hlow hX hT hd _ _ _ ↦ absurd hd (h.deriv_ne_zero _ y.1.2 ho hlow hX hT)
    exact ⟨fun q _ ↦
      ((isWallModel_cornerProfile B hB h c).reindex _).hasCriticalPointsIn_blendFamily
      w (fun q hq ↦ hR q (MovingGrid.span_reindex_subset _ _ q.2 hq)) hM _ _
        (CobordismGeneral.Generation.isOpenCondition_isInFiltration 0).isKernelDetermined hf q,
      hasCollar_wallModelPath B hB h c w hR _⟩

/-- **Their boundaries are regular walls.** -/
def wallModelBoundary : (part (cubeCornerBoundary j)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    (baseSub (j + 1)).toDiagram :=
  wallModelBoundaryCollar B hB h c w hR ≫ collarToBase (j + 1)

/-- The boundaries are those of the caps. -/
theorem wallModelBoundary_comp :
    wallModelBoundary B hB h c w hR ≫ Sub.homOfLE (baseSub_le_wallSide (j + 1)) =
      Functor.whiskerRight (Sub.homOfLE (part_mono (cubeCornerBoundary_le j))) _ ≫
        wallModelCap B hB h c w hR :=
  (cancel_mono (sideSub (wallSide (j + 1))).ι).1 rfl

/-- At a parameter the boundary is that of the cap. -/
theorem insertParam_wallModelBoundary_comp (s : (Δ[1] : SSet.{0}) _⦋0⦌) :
    (insertParam _ s ≫ wallModelBoundary B hB h c w hR) ≫
        Sub.homOfLE (baseSub_le_wallSide (j + 1)) =
      Sub.homOfLE (part_mono (cubeCornerBoundary_le j)) ≫
        insertParam _ s ≫ wallModelCap B hB h c w hR := by
  rw [Category.assoc, wallModelBoundary_comp, ← Category.assoc, ← Local.insertParam_naturality,
    Category.assoc]

/-- **Paths with the same data at two parameters agree there.** -/
theorem insertParam_wallModelCap_congr (B' : C(I, FramingSpace 1 (j + 2)))
    (hB' : ∀ s i, (B' s).1 i (Fin.last (j + 1)) = 0)
    {E' : MovingGrid I fun r ↦ (pairIndex r).len} {μ' : ℝ × I → ℝ} (h' : IsCornerProfile E' μ')
    (c' w' : C(I, I)) {R' : ℝ}
    (hR' : ∀ q, profileTimes (timedRows B') (foldProfile j μ') (modelForm B' 0) q ∈
      (cubeSqueezeGrid E' c' j).span q.2 → (1 - (w' q.2 : ℝ)) * ‖q.1‖ ≤ R')
    {s s' : (Δ[1] : SSet.{0}) _⦋0⦌} {p p' : I}
    (hs : intervalReading.read s = ContinuousMap.const _ p)
    (hs' : intervalReading.read s' = ContinuousMap.const _ p')
    (hBp : (B p).1 = (B' p').1) (hcp : c p = c' p') (hwp : w p = w' p')
    (hE : ∀ r x, E.lo r x p = E'.lo r x p' ∧ E.hi r x p = E'.hi r x p')
    (hμ : ∀ x, μ (x, p) = μ' (x, p')) :
    insertParam _ s ≫ wallModelCap B hB h c w hR =
      insertParam _ s' ≫ wallModelCap B' hB' h' c' w' hR' := by
  refine (cancel_mono (sideSub (wallSide (j + 1))).ι).1
    (congrArg (· ≫ forgetLabels (j + 2)) (a₁ := insertParam _ s ≫ wallModelPath B hB h c w hR)
      (a₂ := insertParam _ s' ≫ wallModelPath B' hB' h' c' w' hR') ?_)
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  have hp : ∀ x, intervalReading.read ((Δ[1] : SSet.{0}).map
      (SimplexCategory.const l.unop ⦋0⦌ 0).op s) x = p := fun x ↦ by
    rw [intervalReading.read_map, hs]
    rfl
  have hp' : ∀ x, intervalReading.read ((Δ[1] : SSet.{0}).map
      (SimplexCategory.const l.unop ⦋0⦌ 0).op s') x = p' := fun x ↦ by
    rw [intervalReading.read_map, hs']
    rfl
  refine IsWallModel.blendFamily_congr w
    (fun q hq ↦ hR q (MovingGrid.span_reindex_subset _ _ q.2 hq))
    ((isWallModel_cornerProfile B hB h c).reindex _)
    ((h.isBirthModel (c := c) _ z.2).isProfileModel_standardFrame B le_rfl (by omega))
    (framingLabel B).continuous.continuousOn
    (intervalReading.read ((Δ[1] : SSet.{0}).map (SimplexCategory.const l.unop ⦋0⦌ 0).op s)) w'
    (fun q hq ↦ hR' q (MovingGrid.span_reindex_subset _ _ q.2 hq))
    ((isWallModel_cornerProfile B' hB' h' c').reindex _)
    ((h'.isBirthModel (c := c') _ z.2).isProfileModel_standardFrame B' le_rfl (by omega))
    (framingLabel B').continuous.continuousOn
    (intervalReading.read ((Δ[1] : SSet.{0}).map (SimplexCategory.const l.unop ⦋0⦌ 0).op s'))
    rfl ?_ (fun x ↦ ?_) (fun u x ↦ ?_)
    fun u x _ ↦ ⟨rfl, ?_⟩
  · refine funext fun r ↦ IntervalFamily.ext (funext fun i ↦ funext fun x ↦ ?_)
      (funext fun i ↦ funext fun x ↦ ?_)
    · change (if _ then _ else _) = (if _ then _ else _)
      rw [hp x, hp' x, hcp, (prefixGrid_congr hE j r _).1]
    · change (if _ then _ else _) = (if _ then _ else _)
      rw [hp x, hp' x, hcp, (prefixGrid_congr hE j r _).2]
  · rw [hp x, hp' x, hwp]
  · have hr : timedRows B p = timedRows B' p' :=
      congrArg CobordismGeneral.Generation.timedRow hBp
    have hf : modelForm B 0 p = modelForm B' 0 p' :=
      congrArg (CobordismGeneral.Generation.modelBilin 0) hBp
    refine funext fun r ↦ ?_
    show profileTimes (timedRows B') _ _ (u, intervalReading.read _ x) r =
      profileTimes (timedRows B) _ _ (u, intervalReading.read _ x) r
    cases r using Fin.lastCases with
    | last =>
      simp only [CobordismGeneral.Generation.profileTimes_last, foldProfile]
      rw [hp x, hp' x, hμ, hr, hf]
    | cast r =>
      simp only [CobordismGeneral.Generation.profileTimes_castSucc]
      rw [hp x, hp' x, hr]
  · rw [hp x, hp' x]
    funext i
    simp only [framingLabel, ContinuousMap.coe_mk, hBp]

end Path

/-! ### The stages -/

/-- The framings of the stages are in the hyperplane. -/
theorem roundFraming_last (s : I) (i : Fin 1) :
    (roundFraming j s).1 i (Fin.last (j + 1)) = 0 := by
  simp [roundFraming, Fin.ext_iff]

variable (j) in
/-- The profile of the cap becomes a parabola. -/
abbrev flattenWallCap :=
  wallModelCap (flatFraming j) (fun _ ↦ roundFraming_last 0) isCornerProfile_flatten
    (ContinuousMap.const I (0 : I)) (ContinuousMap.const I (1 : I)) (R := 0) fun _ _ ↦ by simp

/-- The points of the round cap over the box are bounded. -/
theorem blend_bound_roundEnd (q : Coord (j + 2) × I)
    (hq : profileTimes (timedRows (roundEndFraming j)) (foldProfile j roundEndProfile)
      (modelForm (roundEndFraming j) 0) q ∈ (cubeSqueezeGrid (roundGrid.comap
        (ContinuousMap.const I 1)) (ContinuousMap.const I 1) j).span q.2) :
    (1 - (fallingWeight q.2 : ℝ)) * ‖q.1‖ ≤ 2 :=
  (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (fallingWeight q.2).2.1)).trans
    (norm_le_two_of_roundEnd q hq)

variable (j) in
/-- The positions become the coordinates. -/
abbrev blendingWallCap :=
  wallModelCap (roundEndFraming j) (fun _ ↦ roundFraming_last 1) isCornerProfile_roundEnd
    (ContinuousMap.const I (1 : I)) fallingWeight blend_bound_roundEnd

variable (j) in
/-- **The round cap on the wall with coordinate positions.** -/
def roundWallCap : (part (cubeCorner j)).toDiagram ⟶ (sideSub (wallSide (j + 1))).toDiagram :=
  insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫ blendingWallCap j

variable (j) in
/-- Its boundary. -/
def roundWallCapBoundary : (part (cubeCornerBoundary j)).toDiagram ⟶ (baseSub (j + 1)).toDiagram :=
  insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
    wallModelBoundary (roundEndFraming j) (fun _ ↦ roundFraming_last 1) isCornerProfile_roundEnd
      (ContinuousMap.const I (1 : I)) fallingWeight blend_bound_roundEnd

/-- The boundary is that of the cap. -/
theorem roundWallCapBoundary_comp :
    roundWallCapBoundary j ≫ Sub.homOfLE (baseSub_le_wallSide (j + 1)) =
      Sub.homOfLE (part_mono (cubeCornerBoundary_le j)) ≫ roundWallCap j :=
  insertParam_wallModelBoundary_comp ..

/-- The first stage starts at the cap on the wall. -/
theorem flattenWallCap_start :
    (insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
        flattenWallCap j) ≫ (sideSub (wallSide (j + 1))).ι = wallFrameCorner j := by
  refine congrArg (· ≫ forgetLabels (j + 2))
    (a₁ := insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
      wallModelPath (flatFraming j) (fun _ ↦ roundFraming_last 0) isCornerProfile_flatten
        (ContinuousMap.const I (0 : I)) (ContinuousMap.const I (1 : I)) (R := 0) fun _ _ ↦ by simp)
    (a₂ := Sub.homOfLE (part_mono (cubeCorner_le_region j)) ≫
      insertParam _ (wallCoordinateFraming j) ≫ wallPairFamilies j (Nat.le_add_left 1 j)) ?_
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  let y : (((part (cubeRegion j)).toDiagram ⋙ tensorRight (wallSimplices j 0)).obj d).obj l :=
    (((Sub.homOfLE (part_mono (cubeCorner_le_region j))).app d).app l z,
      (wallSimplices j 0).map (SimplexCategory.const l.unop ⦋0⦌ 0).op (wallCoordinateFraming j))
  refine Eq.trans ?_ (wallPairFamilies_app j (Nat.le_add_left 1 j) y).symm
  have hp : ∀ x, (intervalReading.read ((Δ[1] : SSet.{0}).map
      (SimplexCategory.const l.unop ⦋0⦌ 0).op (SSet.stdSimplex.obj₀Equiv.symm 0))) x = 0 :=
    fun x ↦ by rw [intervalReading.read_map, intervalReading_read.1]; rfl
  let p₀ : WallFramingSpace 1 (j + 1) :=
    TopCat.toSSetObj₀Equiv (wallCoordinateFraming j)
  have hp' : ∀ x, (singReading _).read y.2 x = p₀ := fun x ↦ rfl
  have hq : (wallPairFraming j 0 p₀).1 = (flatFraming j (0 : I)).1 := by
    refine (congrArg Subtype.val (orthLast_coordinateFraming (Nat.le_add_left 1 (j + 1)))).trans ?_
    funext i
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    change _ = (1 - ((0 : I) : ℝ) / 2) • (Pi.single 0 1 : Coord (j + 2))
    simp [coordinateTuple]
  refine (IsWallModel.blendFamily_congr (ContinuousMap.const I (1 : I)) (R := 0) (fun q _ ↦ by simp)
    ((isWallModel_cornerProfile (flatFraming j) (fun _ ↦ roundFraming_last 0)
      isCornerProfile_flatten
      (ContinuousMap.const I (0 : I))).reindex _)
    ((isCornerProfile_flatten.isBirthModel (c := ContinuousMap.const I (0 : I)) _ z.2
      ).isProfileModel_standardFrame (flatFraming j) le_rfl (by omega))
    (framingLabel (flatFraming j)).continuous.continuousOn
    (intervalReading.read ((Δ[1] : SSet.{0}).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
      (SSet.stdSimplex.obj₀Equiv.symm 0)))
    (ContinuousMap.const _ (1 : I)) (R' := 0)
    (fun q _ ↦ by simp) ((isWallModel_pairCubeGrid j (Nat.le_add_left 1 j)).reindex _)
    ((CobordismGeneral.Generation.isBirthModel_pairCubeGrid 1 y.1.1 y.1.2
      ).isProfileModel_standardFrame (wallPairFraming j 0) le_rfl (by omega))
    (framingLabel (wallPairFraming j 0)).continuous.continuousOn ((singReading _).read y.2) rfl ?_
    (fun _ ↦ rfl) (fun u x ↦ ?_) fun u x _ ↦ ⟨rfl, ?_⟩).trans
      (IsWallModel.blendFamily_one _ _ _ _ _ _ fun _ ↦ rfl)
  · refine funext fun r ↦ IntervalFamily.ext (funext fun i ↦ funext fun x ↦ ?_)
      (funext fun i ↦ funext fun x ↦ ?_)
    · refine Eq.trans ?_
        (pairCubeGrid_eq (P := WallFramingSpace 1 (j + 1)) (Q := I) 0 _ j r _).1
      change (if _ then _ else _) = _
      rw [hp x]
      split_ifs <;> first | rfl | (simp [squeezeFactor]; rfl)
    · refine Eq.trans ?_
        (pairCubeGrid_eq (P := WallFramingSpace 1 (j + 1)) (Q := I) 0 _ j r _).2
      change (if _ then _ else _) = _
      rw [hp x]
      split_ifs <;> first | rfl | (simp [squeezeFactor]; rfl)
  · have hr : timedRows (wallPairFraming j 0) p₀ = timedRows (flatFraming j) (0 : I) :=
      congrArg CobordismGeneral.Generation.timedRow hq
    have hf : modelForm (wallPairFraming j 0) 0 p₀ = modelForm (flatFraming j) 0 (0 : I) :=
      congrArg (CobordismGeneral.Generation.modelBilin 0) hq
    refine funext fun r ↦ ?_
    cases r using Fin.lastCases with
    | last =>
      simp only [CobordismGeneral.Generation.profileTimes_last, foldProfile]
      rw [hp x, hp' x, hr, hf]
      simp [flattenProfile]
    | cast r =>
      simp only [CobordismGeneral.Generation.profileTimes_castSucc]
      rw [hp x, hp' x, hr]
  · rw [hp x, hp' x]
    funext i
    simp only [framingLabel, ContinuousMap.coe_mk, hq]

variable {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2)}

/-- **Pairs with the cap on the wall are pairs with the round cap on the wall.** -/
theorem isPairsForm_roundWallCap (hC : IsSymmetricMonoidalComplete C)
    (hP : IsWallPairsForm j C hC) :
    IsPairsForm (Z := Local.model C) (roundWallCapBoundary_comp (j := j))
      (presentedCaps (B := (part (cubeCorner j)).toDiagram) hC (cubeAll Local.pairCorner j)) := by
  have h₀ := hP _ _ flattenWallCap_start (insertParam_wallModelBoundary_comp (flatFraming j)
    (fun _ ↦ roundFraming_last 0) isCornerProfile_flatten _ _ (R := 0) (fun _ _ ↦ by simp) _)
  have step (B : C(I, FramingSpace 1 (j + 2))) (hB : ∀ s i, (B s).1 i (Fin.last (j + 1)) = 0)
      {E : MovingGrid I fun r ↦ (pairIndex r).len} {μ : ℝ × I → ℝ} (h : IsCornerProfile E μ)
      (c w : C(I, I)) {R : ℝ} (hR : ∀ q, profileTimes (timedRows B) (foldProfile j μ)
        (modelForm B 0) q ∈ (cubeSqueezeGrid E c j).span q.2 → (1 - (w q.2 : ℝ)) * ‖q.1‖ ≤ R)
      {c₀} {v₀ : (part (cubeCornerBoundary j)).toDiagram ⟶ (baseSub (j + 1)).toDiagram}
      {w₀ : v₀ ≫ Sub.homOfLE (baseSub_le_wallSide (j + 1)) =
        Sub.homOfLE (part_mono (cubeCornerBoundary_le j)) ≫ c₀}
      (hc : insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
        wallModelCap B hB h c w hR = c₀)
      (hP₀ : IsPairsForm (Z := Local.model C) w₀
        (presentedCaps (B := (part (cubeCorner j)).toDiagram) hC (cubeAll Local.pairCorner j))) :
      IsPairsForm (Z := Local.model C) (insertParam_wallModelBoundary_comp B hB h c w hR
          (SSet.stdSimplex.obj₀Equiv.symm 1))
        (presentedCaps (B := (part (cubeCorner j)).toDiagram) hC (cubeAll Local.pairCorner j)) := by
    subst hc
    obtain rfl : v₀ = insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
        wallModelBoundary B hB h c w hR :=
      (cancel_mono (Sub.homOfLE (baseSub_le_wallSide (j + 1)))).1
        (w₀.trans (insertParam_wallModelBoundary_comp B hB h c w hR _).symm)
    exact IsPairsForm.of_path hC (wallModelCap B hB h c w hR) (wallModelBoundary B hB h c w hR)
      (wallModelBoundary_comp B hB h c w hR) _ _ hP₀ _
  refine step (roundEndFraming j) (fun _ ↦ roundFraming_last 1) isCornerProfile_roundEnd
    (ContinuousMap.const I (1 : I)) fallingWeight blend_bound_roundEnd
    (insertParam_wallModelCap_congr _ _ _ _ _ _ _ _ _ _ _ _ intervalReading_read.1
      intervalReading_read.2 rfl rfl ?_ (fun _ _ ↦ ⟨rfl, rfl⟩) fun _ ↦ rfl)
    (step (roundFraming j) roundFraming_last isCornerProfile_round (ContinuousMap.id I)
      (ContinuousMap.const I (1 : I)) (R := 0) (fun _ _ ↦ by simp)
      (insertParam_wallModelCap_congr _ _ _ _ _ _ _ _ _ _ _ _ intervalReading_read.1
        intervalReading_read.2 rfl rfl rfl (fun r x ↦ ?_) fun x ↦ ?_)
      (step (flatFraming j) (fun _ ↦ roundFraming_last 0) isCornerProfile_flatten
        (ContinuousMap.const I (0 : I)) (ContinuousMap.const I (1 : I)) (R := 0)
        (fun _ _ ↦ by simp) rfl h₀))
  · exact Subtype.ext (by simp)
  · exact ⟨(pairGrid_eq_roundGrid r x).1.symm, (pairGrid_eq_roundGrid r x).2.symm⟩
  · simp [flattenProfile, roundProfile]

end CobordismProgram.Walls

end
