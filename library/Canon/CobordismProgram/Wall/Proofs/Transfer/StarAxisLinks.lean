import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisLinks
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarAxisMarking
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarAxisStages
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarLines

/-!
# From a stage across the wall to straight data on the wall

At constant data along the axis of models across the wall the moves of the positions to the marks
on the wall start at the models, are links and end at the families of the line data with the
positions of the wall.  So a path of links to the start of a stage across the wall gives a
straightening of the stars with their fold on the wall.

## Main results

* `isAxisChange_wallMarking`, `isAxisChange_wallPacking`: the moves agree along changes.
* `CobordismProgram.Transfer.family_wallMarked`: the families at the end.
* `CobordismProgram.Transfer.exists_isFoldStraightening_of_isAxisStage`: the straightening.
-/

open CategoryTheory Simplicial Opposite Set Filter Function Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (Sweep spanFold)
open CobordismLow.DimensionOne (shiftStage moveStage)
open CobordismGeneral (labelType)
open CobordismGeneral (CriticalData frameMap frameMap_apply bijective_frameMap)
open CobordismGeneral.Sites (movedPosition markPosition)
open CobordismGeneral.Generation (Coord AxisModel IsAxisModel IsAxisBirth IsAxisChange IsAxisStage
  IsAxisLine isAxisChange_refl axisModelSweep axisPatches profileTimes foldProfile profilePatches
  standardFrame StraightData starPart axisStarPart starChart lastTwoGrid atTime
  inclLinear_zoomPosition_zero inclLinear_zoomPosition_one)
open Relation (TransGen)
open scoped unitInterval Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Transfer

section Change

variable {j m : ℕ} {P : Type} [TopologicalSpace P] {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)}
  {A A' : AxisModel P k m} {ℓ ℓ' : C(P, Coord (j + 2) →L[ℝ] Coord (j + 2))}
  {Ψ : Coord (j + 2) × P → Coord (j + 2)}

/-- A change keeps the first position. -/
theorem wallHead_change (hΨ : IsAxisChange p A A' Ψ) (q : Coord (j + 2) × P) :
    wallHead A' (Ψ q, q.2) = wallHead A q := by
  simp only [wallHead]
  rw [headCoord_eq (j := j) _ 0, hΨ.place_eq q 0, ← headCoord_eq]

/-- **Moves of models agreeing up to a change which keeps the coordinates agree up to it.** -/
theorem isAxisChange_wallMarking (hΨ : IsAxisChange p A A' Ψ)
    (hℓ : ∀ q, ℓ' q.2 (Ψ q) = ℓ q.2 q.1) :
    IsAxisChange p (wallMarking A ℓ) (wallMarking A' ℓ') fun q ↦ Ψ (q.1, q.2.1) :=
  (hΨ.comap (⟨Prod.fst, continuous_fst⟩ : C(P × I, P))).withPlace fun q t ↦ by
    dsimp only [ContinuousMap.coe_mk]
    simp only [markingPositions, inclLinear_add_single, inclLinear_moveSlots]
    rw [hℓ (q.1, q.2.1), hΨ.place_eq (q.1, q.2.1) t, wallHead_change hΨ (q.1, q.2.1)]

/-- The moves between the slots agree likewise. -/
theorem isAxisChange_wallPacking (hΨ : IsAxisChange p A A' Ψ)
    (hℓ : ∀ q, ℓ' q.2 (Ψ q) = ℓ q.2 q.1) :
    IsAxisChange p (wallPacking A ℓ) (wallPacking A' ℓ') fun q ↦ Ψ (q.1, q.2.1) :=
  (hΨ.comap (⟨Prod.fst, continuous_fst⟩ : C(P × I, P))).withPlace fun q t ↦ by
    dsimp only [ContinuousMap.coe_mk]
    simp only [packingPositions]
    rw [hℓ (q.1, q.2.1), wallHead_change hΨ (q.1, q.2.1)]

/-- The move to the even slots starts at the model. -/
theorem isAxisChange_wallMarking_zero : IsAxisChange p A
    ((wallMarking A ℓ).comap ((ContinuousMap.id P).prodMk (ContinuousMap.const P 0)))
      fun q ↦ q.1 :=
  (isAxisChange_refl A).withPlace fun q t ↦ by
    obtain ⟨h₁, h₂, -⟩ := DimensionOne.stage_zero_one
    change inclLinear (j + 2) _ (markingPositions A ℓ (q.1, q.2, 0), t) = _
    simp only [markingPositions, inclLinear_add_single, inclLinear_moveSlots, wallHead]
    rw [headCoord_eq (j := j) _ t]
    refine Prod.ext (funext fun r ↦ ?_) (add_zero _)
    rcases eq_or_ne r 0 with rfl | hr
    · simp [movedPosition, h₁, h₂]
    · simp [movedPosition, h₁, h₂, hr]

/-- The move to the first slots starts where that to the even slots ends. -/
theorem isAxisChange_wallPacking_zero : IsAxisChange p
    ((wallMarking A ℓ).comap ((ContinuousMap.id P).prodMk (ContinuousMap.const P 1)))
    ((wallPacking A ℓ).comap ((ContinuousMap.id P).prodMk (ContinuousMap.const P 0)))
      fun q ↦ q.1 :=
  (isAxisChange_refl A).withPlace fun q t ↦ by
    obtain ⟨-, -, h₃⟩ := DimensionOne.stage_zero_one
    change inclLinear (j + 2) _ (packingPositions A ℓ (q.1, q.2, 0), t) =
      inclLinear (j + 2) _ (markingPositions A ℓ (q.1, q.2, 1), t)
    simp only [packingPositions, markingPositions, inclLinear_add_single, inclLinear_moveSlots]
    refine congrArg (· + _) ((inclLinear_zoomPosition_zero _ t).trans ?_)
    refine Prod.ext (funext fun r ↦ ?_) rfl
    simp [movedPosition, h₃]

/-- The move to the first slots ends at the marks. -/
theorem isAxisChange_wallPacking_one : IsAxisChange p
    ((wallPacking A ℓ).comap ((ContinuousMap.id P).prodMk (ContinuousMap.const P 1)))
    (wallMarked A ℓ) fun q ↦ q.1 :=
  (isAxisChange_refl A).withPlace fun q t ↦ by
    change inclLinear (j + 2) _ (markedPositions A ℓ q, t) =
      inclLinear (j + 2) _ (packingPositions A ℓ (q.1, q.2, 1), t)
    simp only [packingPositions, markedPositions, inclLinear_add_single]
    exact congrArg (· + _) (inclLinear_zoomPosition_one _ t).symm

variable {Q : CriticalData (j + 2) → Prop} [CompactSpace P] [T2Space P]

/-- **At the marks on the wall the families are those of the line data** with the positions of
the wall. -/
theorem family_wallMarked (hw : IsWallAxis p A) (hl : IsAxisLine p A) (h : IsAxisBirth p Q A)
    (hQ : ∀ J : CriticalData (j + 1 + 1),
      Q J → J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ))
    (hbirth : ∀ s, ∀ X ∈ spanFold (lastTwoGrid A.grid) A.profile s,
      deriv (fun x ↦ A.profile (x, s)) X = 0 → A.profileSecond (X, s) = 0 →
        (CobordismGeneral.ofJet (A.axisDataAt p (X, s) 0)).IsBirthSlope (p : ℕ))
    {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P)) :
    (IsWallAxis.marked hw hl h).family g =
      (isWallLine_lineData hw hl h hQ).family (hl.isLineData h hQ hbirth) g := by
  set X := hl.lineData h hQ
  set hX := isWallLine_lineData hw hl h hQ
  set M : P → Coord (j + 2) → Coord (j + 2) := fun s ↦ frameMap (A.frame (0, s))
  have htimes : ∀ v s, (wallMarked A h.lineCoords).axisTimes p (M s v, s) =
      profileTimes h.lineRows (foldProfile j A.profile) h.lineForms (v, s) :=
    fun v s ↦ hl.axisTimes_frame h v s
  have hfac : ∀ s, lineWallFactor X s = wallNorm A (0, s) := fun s ↦ by
    change Real.sqrt (h.lineForms s (normalVec j) (normalVec j)) = _
    rw [h.lineForms_apply, frameMap_normalVec]
  have hparam : ∀ v s,
      (axisPatches p (wallMarked A h.lineCoords)).param 0 (M s v, s) =
        (wallLinePatches X).param (0 : Fin 1) (v, s) :=
    fun v s ↦ by
      refine Prod.ext ?_ (htimes v s)
      change markedPositions A h.lineCoords (M s v, s) =
        wallPosition (lineWallFactor X) (fun q ↦ wallMark q.1) (v, s)
      simp only [markedPositions, wallPosition, hfac, wallHead_eq hw hl h, M, h.lineCoords_frame]
  have hframe : ∀ v s i, (axisPatches p (wallMarked A h.lineCoords)).frame 0 (M s v, s) i =
      M s (Pi.single i 1) := fun v s i ↦ by
    change (wallMarked A h.lineCoords).tiltedFrame p (M s v, s) i = _
    simp [AxisModel.tiltedFrame, wallMarked, AxisModel.withPlace, hl.tilt_eq, hl.frame_eq, M,
      frameMap_apply, Pi.single_apply]
  set hm := (IsWallAxis.marked hw hl h).toIsAxisModel
  set hLD := hl.isLineData h hQ hbirth
  refine CobordismGeneral.Sites.eq_labelled (hX.isPlaced hLD) (tag := fun _ q ↦ X.label q.2)
    (fun _ ↦ (X.label.continuous.comp continuous_snd).continuousOn) g rfl
    (fun β ↦ Set.ext fun x ↦ ?_) fun i v x hv he ↦ ?_
  · change (x ∈ (axisPatches p (wallMarked A h.lineCoords)).piece g fun _ ↦ A.colour = β) ↔ _
    refine ((axisPatches p (wallMarked A h.lineCoords)).mem_piece_iff g _ x).trans
      (Iff.trans ?_ ((wallLinePatches X).mem_piece_iff g _ x).symm)
    constructor
    · rintro ⟨i, u, hi, hu, he⟩
      obtain rfl := Subsingleton.elim (α := Fin 1) i 0
      obtain ⟨v, rfl⟩ := (bijective_frameMap (h.frame_indep (0, g x.2))).2 u
      refine ⟨(0 : Fin 1), v, hi, ?_, ?_⟩
      · change profileTimes h.lineRows (foldProfile j A.profile) h.lineForms (v, g x.2) ∈
          A.grid.span (g x.2)
        rw [← htimes]
        exact hu
      · rw [← he]
        exact congrArg (inclLinear (j + 2) _) (hparam v (g x.2)).symm
    · rintro ⟨i, v, hi, hv, he⟩
      obtain rfl := Subsingleton.elim (α := Fin 1) i 0
      refine ⟨0, M (g x.2) v, hi, ?_, ?_⟩
      · change (wallMarked A h.lineCoords).axisTimes p (M (g x.2) v, g x.2) ∈ A.grid.span (g x.2)
        rw [htimes]
        exact hv
      · rw [← he]
        exact congrArg (inclLinear (j + 2) _) (hparam v (g x.2))
  · obtain rfl := Subsingleton.elim (α := Fin 1) i 0
    set s := g x.1.2
    have hu : (M s v, s) ∈ (axisPatches p (wallMarked A h.lineCoords)).dom 0 := by
      change (wallMarked A h.lineCoords).axisTimes p (M s v, s) ∈ A.grid.span s
      rw [htimes]
      exact hv
    refine (CobordismGeneral.Sites.value_labelled hm.isPlaced _ g x (i := 0) hu
      ((congrArg (inclLinear (j + 2) _) (hparam v s)).trans he)).trans
        (Prod.ext (funext fun l ↦ congrArg (inclLinear (j + 2) _) ?_) ?_)
    · rw [hframe]
      have h₀ := hm.isSmoothAlongFibres_param.hasFDerivAt (q := (M s v, s)) trivial
      exact DFunLike.congr_fun ((h₀.comp v (frameMap (A.frame (0, s))).hasFDerivAt
        ).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (hparam y s).symm)).fderiv.symm
          (Pi.single l 1)
    · exact hl.label_eq _ s

end Change

section Stage

variable {j : ℕ} {p : Fin (j + 2)} {d : Local.Index (j + 2)}
  {R : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (axisStarPart p d : SSet.{0}).obj L →
    AxisModel (Canon.TopologicalSimplex L.unop.len × I) (fun r ↦ (d.2.unop r).len)
      (Bridge.toCanonGamma.obj d.1).card}
  (hR : IsAxisStage R)
  (hline : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (axisStarPart p d : SSet.{0}).obj L),
    IsAxisLine p ((R x).comap (atTime 1)))
  (hW : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (foldStarPart p d : SSet.{0}).obj L),
    IsWallAxis p ((R (foldStar x)).comap (atTime 1)))
include hR hline hW

/-- **The move to the even slots is a link** from the end of the stage. -/
theorem foldLink_wallMarking :
    FoldLink (fun _ x ↦ hR.terminal (foldStar x) : FoldValues p d) fun L x ↦
      (((IsWallAxis.marking (hW x) (hline _) (hR.birth_end (foldStar x))).2.comap
        (atTime 1)).family (a := L.unop) (ContinuousMap.id _)) := by
  have hm := fun (L : SimplexCategoryᵒᵖ) (x : (foldStarPart p d : SSet.{0}).obj L) ↦
    IsWallAxis.marking (hW x) (hline _) (hR.birth_end (foldStar x))
  refine ⟨axisModelSweep (K := (foldStarPart p d : SSet.{0}))
      (A := fun L x ↦ wallMarking ((R (foldStar x)).comap (atTime 1))
        (hR.birth_end (foldStar x)).lineCoords)
      (fun L x ↦ (hm L x).2.toIsAxisModel) fun L L' f x ↦ ?_,
    keepsFoldClasses_axisModelSweep (fun L x ↦ (hm L x).2) _ (fun L x ↦ (hm L x).1)
      (fun L x q ↦ hR.slope (foldStar x) (q.1, 1)) (fun L x q ↦ hR.rise (foldStar x) (q.1, 1))
      fun L x q ↦ hR.fall (foldStar x) (q.1, 1), fun L x ↦ ?_, fun L x ↦ ?_⟩
  · obtain ⟨Ψ, hΨ⟩ := hR.face_end f (foldStar x)
    exact ⟨_, isAxisChange_wallMarking hΨ.toIsAxisChange
      (ℓ := (hR.birth_end (foldStar x)).lineCoords.comp _)
      (hR.lineCoords_change hline f (foldStar x) hΨ)⟩
  · exact (((hm L x).2.family_comap (atTime 0) (a := L.unop) (ContinuousMap.id _)).symm.trans
      (isAxisChange_wallMarking_zero.family_eq (hR.birth_end (foldStar x)).toIsAxisModel _
        (a := L.unop) (ContinuousMap.id _))).trans (hR.sweep_one (foldStar x)).symm
  · exact ((hm L x).2.family_comap (atTime 1) (a := L.unop) (ContinuousMap.id _)).symm

/-- **The move to the first slots is a link** to the families of the line data. -/
theorem foldLink_wallPacking :
    FoldLink (fun L x ↦
        (((IsWallAxis.marking (hW x) (hline _) (hR.birth_end (foldStar x))).2.comap
          (atTime 1)).family (a := L.unop) (ContinuousMap.id _)) : FoldValues p d)
      (wallLineValues (hR.isLineFamily_lineEnd hline)
        fun _ x ↦ isWallLine_lineData (hW x) (hline _) (hR.birth_end _) fun _ h ↦ h) := by
  have hp := fun (L : SimplexCategoryᵒᵖ) (x : (foldStarPart p d : SSet.{0}).obj L) ↦
    IsWallAxis.packing (hW x) (hline _) (hR.birth_end (foldStar x))
  refine ⟨axisModelSweep (K := (foldStarPart p d : SSet.{0}))
      (A := fun L x ↦ wallPacking ((R (foldStar x)).comap (atTime 1))
        (hR.birth_end (foldStar x)).lineCoords)
      (fun L x ↦ (hp L x).2.toIsAxisModel) fun L L' f x ↦ ?_,
    keepsFoldClasses_axisModelSweep (fun L x ↦ (hp L x).2) _ (fun L x ↦ (hp L x).1)
      (fun L x q ↦ hR.slope (foldStar x) (q.1, 1)) (fun L x q ↦ hR.rise (foldStar x) (q.1, 1))
      fun L x q ↦ hR.fall (foldStar x) (q.1, 1), fun L x ↦ ?_, fun L x ↦ ?_⟩
  · obtain ⟨Ψ, hΨ⟩ := hR.face_end f (foldStar x)
    exact ⟨_, isAxisChange_wallPacking hΨ.toIsAxisChange
      (ℓ := (hR.birth_end (foldStar x)).lineCoords.comp _)
      (hR.lineCoords_change hline f (foldStar x) hΨ)⟩
  · exact ((hp L x).2.family_comap (atTime 0) (a := L.unop) (ContinuousMap.id _)).symm.trans
      (isAxisChange_wallPacking_zero.family_eq
        ((IsWallAxis.marking (hW x) (hline _) (hR.birth_end (foldStar x))).2.comap
          (atTime 1)).toIsAxisModel _ (a := L.unop) (ContinuousMap.id _))
  · exact (((hp L x).2.family_comap (atTime 1) (a := L.unop) (ContinuousMap.id _)).symm.trans
      (isAxisChange_wallPacking_one.family_eq ((hp L x).2.comap (atTime 1)).toIsAxisModel _
        (a := L.unop) (ContinuousMap.id _)).symm).trans
      (family_wallMarked (hW x) (hline _) (hR.birth_end (foldStar x)) (fun _ h ↦ h)
        (fun s ↦ hR.slope (foldStar x) (s, 1)) (a := L.unop) _)

/-- **The two moves lead to the families of the line data.** -/
theorem transGen_wallLineValues
    (h : TransGen FoldLink (fun _ x ↦ x.1 : FoldValues p d)
      fun _ x ↦ hR.terminal (foldStar x)) :
    TransGen FoldLink (fun _ x ↦ x.1 : FoldValues p d)
      (wallLineValues (hR.isLineFamily_lineEnd hline)
        fun _ x ↦ isWallLine_lineData (hW x) (hline _) (hR.birth_end _) fun _ h ↦ h) :=
  (h.tail (foldLink_wallMarking hR hline hW)).tail (foldLink_wallPacking hR hline hW)

end Stage

/-- **A path of links to the start of a stage across the wall gives a straightening** of the stars
with their fold on the wall. -/
theorem exists_isFoldStraightening_of_isAxisStage {j : ℕ} {p : Fin (j + 2)}
    {d : Local.Index (j + 2)}
    {R : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (axisStarPart p d : SSet.{0}).obj L →
      AxisModel (Canon.TopologicalSimplex L.unop.len × I) (fun r ↦ (d.2.unop r).len)
        (Bridge.toCanonGamma.obj d.1).card}
    (hR : IsAxisStage R)
    (hW : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (foldStarPart p d : SSet.{0}).obj L),
      IsWallAxis p (R (foldStar x)))
    (h : TransGen FoldLink (fun _ x ↦ x.1 : FoldValues p d)
      fun _ x ↦ hR.initial (foldStar x)) :
    ∃ (n : ℕ) (H : Fin (n + 1) →
        Sweep (foldStarPart p d : SSet.{0}) ((fieldBord (labelType (j + 2))).obj d))
      (T : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (foldStarPart p d : SSet.{0}).obj L →
        StraightData (Canon.TopologicalSimplex L.unop.len) (fun r ↦ (d.2.unop r).len)
          (Bridge.toCanonGamma.obj d.1).card ((p : ℕ) + 1)),
      IsFoldStraightening H T := by
  have h₂ := hR.isAxisStage_retracting (Q := Relative.AxisData p) fun _ ↦ Iff.rfl
  exact exists_isFoldStraightening_of_wallLine (h₂.isAxisStage_centring.isLineFamily_lineEnd
      fun L x ↦ hR.isAxisLine_centring (fun _ ↦ Iff.rfl) x)
    _ (transGen_wallLineValues h₂.isAxisStage_centring _
      (fun L x ↦ (isWallAxis_centring h₂ (isWallAxis_retracting hR hW) x).comap (atTime 1))
      (transGen_centred hR hW h))

end CobordismProgram.Transfer
