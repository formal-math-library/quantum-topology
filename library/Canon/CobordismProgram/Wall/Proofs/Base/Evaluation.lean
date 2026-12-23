import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapPoints
import Canon.CobordismProgram.Wall.Proofs.Base.Crossing
import Canon.CobordismProgram.Wall.Proofs.Base.Halves
import Canon.CobordismProgram.Wall.Proofs.Base.PairTurn
import Canon.CobordismProgram.Wall.Proofs.Overlap.CrossingRead
import Canon.CobordismProgram.Wall.Proofs.Overlap.HeightShear

/-!
# The crossing in the lower part

Tilted downwards, the crossing one dimension down with its height reversed is, among the bordisms
with regular walls, the crossing turned in the plane of the height and the vector before it by an
invertible matrix of positive determinant.  Turning back on the way keeps the wall regular, so
evaluation there is, up to homotopy, evaluation at the crossing; and it is a weak equivalence on
theories of the lower part when these are theories one dimension down.

## Main definitions

* `CobordismProgram.Walls.flippedRead j`: the crossing read in one direction more, its height
  reversed.
* `CobordismProgram.Walls.lowerCrossing j`: its tilt downwards.

## Main results

* `CobordismProgram.Walls.π₀_mk_lowerCrossing`
* `CobordismProgram.Walls.isWeakEquivalence_precomp_lowerCrossing`
* `CobordismProgram.Walls.isHomotopic_precomp_lowerCrossing`
-/

open CategoryTheory Simplicial Opposite Set HigherCat HigherBord Canon.Bordism
open CobordismLow (Local.Sub Local.Sub.homOfLE Local.model Local.Diagram Opens.value)
open CobordismLow.Slices (elementMap)
open CobordismGeneral.Slices (forgetLast suspFrame lastTimes slicedType)
open CobordismGeneral.Values (graphVector)
open CobordismProgram.Excision (sideSub)
open CobordismProgram.Wall (wallSide crossingIndex crossingVec sideCrossing)
open Canon (mapSpace)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Walls

variable (j : ℕ)

/-- Reversing the height of framed bordisms with walls. -/
def flipWall : (wallFrames (j + 1)).toDiagram ⟶ (sideSub (wallSide (j + 1))).toDiagram :=
  heightShear (k := j) 0 (-1) (neg_ne_zero.2 one_ne_zero) rfl ≫
    Local.Sub.homOfLE (wallFrames_eq_sideSub (j + 1)).le

/-- **The crossing read in one direction more, its height reversed.** -/
def flippedRead : ((forgetLast (j + 2) ⋙ (sideSub (wallSide (j + 1))).toDiagram).obj
    (crossingIndex (j + 2))) _⦋0⦌ :=
  ((Functor.whiskerLeft (forgetLast (j + 2)) (flipWall j)).app (crossingIndex (j + 2))).app
    (op ⦋0⦌) (crossingRead (j + 1))

/-- **The tilt downwards of the flipped crossing.** -/
def lowerCrossing : ((lowerBase (j + 1)).toDiagram.obj (crossingIndex (j + 2))) _⦋0⦌ :=
  ((lowerWallMap (j + 1)).app (crossingIndex (j + 2))).app (op ⦋0⦌) (flippedRead j)

/-- **The flipped crossing generates.** -/
theorem isWeakEquivalence_precomp_flippedRead
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)} (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    (hlow : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2), IsSymmetricMonoidalComplete D →
      HasDuals D → HigherCat.IsWeakEquivalence (PBordFrWallGamma.evalCrossing (j + 1) D)) :
    Canon.IsWeakEquivalence (mapSpace.precomp (elementMap (flippedRead j)) (Local.model C)) := by
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hflip : CobordismLow.Local.IsLocal (flipWall j) :=
    haveI := isIso_heightShear (k := j) 0 (-1) (neg_ne_zero.2 (one_ne_zero' ℝ)) rfl
    (CobordismLow.Local.isLocal_of_isIso _).comp
      (isLocal_homOfLE_of_eq _ (wallFrames_eq_sideSub (j + 1)))
  rw [flippedRead, ← CobordismGeneral.Slices.elementMap_comp, Canon.mapSpace.precomp_comp]
  exact (CobordismGeneral.Slices.isWeakEquivalence_precomp_forgetLast hflip hC).comp
    (isWeakEquivalence_precomp_crossingRead (j + 1) hC hd hlow)

/-- **Evaluation at the lower crossing** is a weak equivalence when the lower part is seen as the
framed bordisms with walls. -/
theorem isWeakEquivalence_precomp_lowerCrossing
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)} (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    (hlow : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2), IsSymmetricMonoidalComplete D →
      HasDuals D → HigherCat.IsWeakEquivalence (PBordFrWallGamma.evalCrossing (j + 1) D))
    (hlower : Canon.IsWeakEquivalence
      (mapSpace.precomp (lowerWallMap (j + 1)) (Local.model C))) :
    Canon.IsWeakEquivalence (mapSpace.precomp (elementMap (lowerCrossing j)) (Local.model C)) := by
  rw [lowerCrossing, ← CobordismGeneral.Slices.elementMap_comp, Canon.mapSpace.precomp_comp]
  exact hlower.comp (isWeakEquivalence_precomp_flippedRead j hC hd hlow)

/-- The index of the vector before the height. -/
abbrev planeIndex : Fin (j + 1 + 1 + 1) := (heightIndex j).castSucc

/-- It is not that of the height. -/
theorem planeIndex_ne : planeIndex j ≠ heightIndex (j + 1) := by
  simp [Fin.ext_iff]

/-- The matrices of the turn from the identity. -/
def turnMatrix (t : I) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - 2 * (t : ℝ), -(t : ℝ); (t : ℝ), 1 - 2 * (t : ℝ)]

/-- They are invertible. -/
theorem det_turnMatrix_ne_zero (t : I) : (turnMatrix t).det ≠ 0 := by
  rw [turnMatrix, Matrix.det_fin_two_of]
  intro h
  have : (t : ℝ) = 0 := by nlinarith [mul_self_nonneg (1 - 2 * (t : ℝ))]
  rw [this] at h
  norm_num at h

/-- The vectors of the crossing that the turn mixes. -/
theorem crossingVec_plane :
    crossingVec (j + 2) (planeIndex j) =
      ((0, Pi.single (heightIndex (j + 1)) 1) : Ambient (j + 1 + 1 + 1)) ∧
    crossingVec (j + 2) (heightIndex (j + 1)) =
      ((0, Pi.single (Fin.last (j + 2)) 1) : Ambient (j + 1 + 1 + 1)) :=
  ⟨(Wall.crossingVec_castSucc (j + 2) _).trans
      (by rw [Fin.succ_castSucc, Fin.succ_last]),
    (Wall.crossingVec_castSucc (j + 2) _).trans (by rw [Fin.succ_last])⟩

/-- The first coordinates of a turned crossing. -/
theorem wallDiff_turned (c : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin (j + 2)) :
    wallDiff (pairTurned (planeIndex j) (heightIndex (j + 1)) c (crossingVec (j + 2)))
      i.castSucc = 0 := by
  have h₀ : ∀ i : Fin (j + 2), (crossingVec (j + 2) i.castSucc).1 0 = 0 := fun i ↦ by
    simp [Wall.crossingVec_castSucc]
  change (pairTurned _ _ c (crossingVec (j + 2)) i.castSucc).1 0 = 0
  rcases eq_or_ne i.castSucc (heightIndex (j + 1)) with e | hb
  · rw [e, pairTurned_right]
    simp [h₀]
  rcases eq_or_ne i.castSucc (planeIndex j) with e | ha
  · rw [e, pairTurned_left _ (planeIndex_ne j)]
    simp [h₀]
  · rw [pairTurned_of_ne _ _ _ ha hb, h₀]

/-- The places of the crossing. -/
def crossingPlace
    (z : Ambient (j + 1 + 1 + 1) × (frameType (j + 1 + 1 + 1) (j + 1 + 1 + 1)).Value) : Prop :=
  z.2 = crossingVec (j + 2)

/-- The turn of the frames of the crossing. -/
def turnDeform : C(I × {z : Ambient (j + 1 + 1 + 1) ×
      (frameType (j + 1 + 1 + 1) (j + 1 + 1 + 1)).Value // crossingPlace j z},
    (frameType (j + 1 + 1 + 1) (j + 1 + 1 + 1)).Value) :=
  ⟨fun w ↦ pairTurned (planeIndex j) (heightIndex (j + 1)) (turnMatrix w.1) w.2.1.2, by
    have hc : Continuous turnMatrix := by
      refine continuous_matrix fun a b ↦ ?_
      fin_cases a <;> fin_cases b <;>
        simp only [turnMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
          Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop
    have hw : Continuous fun w : I × {z : Ambient (j + 1 + 1 + 1) ×
        (frameType (j + 1 + 1 + 1) (j + 1 + 1 + 1)).Value // crossingPlace j z} ↦ w.2.1.2 :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
    exact (continuous_pairTurned (planeIndex j) (heightIndex (j + 1))).comp
      ((hc.comp continuous_fst).prodMk hw)⟩

/-- The turn starts at the given frames. -/
theorem turnDeform_zero (z : {z : Ambient (j + 1 + 1 + 1) ×
      (frameType (j + 1 + 1 + 1) (j + 1 + 1 + 1)).Value // crossingPlace j z}) :
    turnDeform j (0, z) = z.1.2 := by
  have e : turnMatrix 0 = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [turnMatrix]
  exact (congrArg (fun c ↦ pairTurned _ _ c z.1.2) e).trans (pairTurned_one (planeIndex_ne j) _)

/-- Turned frames are frames. -/
theorem isPlaceMap_turnDeform (t : I) : IsPlaceMap (placeAt (turnDeform j) t) :=
  fun W z _ _ hz ↦ isAdmissible_pairTurned (planeIndex_ne j) (det_turnMatrix_ne_zero t) W z.1.2 hz

/-- On the way the wall is regular. -/
theorem basePlace_turnDeform (t : I) (z : {z : Ambient (j + 1 + 1 + 1) ×
      (frameType (j + 1 + 1 + 1) (j + 1 + 1 + 1)).Value // crossingPlace j z}) :
    basePlace (withPlace (placeAt (turnDeform j) t) z) := fun _ ↦ by
  change IsRegularPair (lastTimes (pairTurned (planeIndex j) (heightIndex (j + 1)) (turnMatrix t)
      z.1.2)) (wallDiff (pairTurned (planeIndex j) (heightIndex (j + 1)) (turnMatrix t) z.1.2))
  rw [show z.1.2 = crossingVec (j + 2) from z.2]
  have hlast : wallDiff (pairTurned (planeIndex j) (heightIndex (j + 1)) (turnMatrix t)
      (crossingVec (j + 2))) (Fin.last (j + 2)) = 1 := by
    change (pairTurned _ _ _ (crossingVec (j + 2)) (Fin.last (j + 2))).1 0 = 1
    rw [pairTurned_of_ne _ _ _ (Fin.castSucc_ne_last _).symm (Fin.castSucc_ne_last _).symm,
      Wall.crossingVec_last]
    simp
  refine (isRegularPair_iff_of_eq_zero (hlast.symm ▸ one_pos) fun i ↦ wallDiff_turned j _ i).2 ?_
  obtain ⟨hp, hh⟩ := crossingVec_plane j
  have e : heightIndex (j + 1) ≠ Fin.last (j + 2) := Fin.castSucc_ne_last _
  rcases eq_or_ne (t : ℝ) 0 with h0 | h0
  · refine ⟨Fin.last (j + 1), ?_⟩
    change (pairTurned (planeIndex j) (heightIndex (j + 1)) (turnMatrix t) (crossingVec (j + 2))
      (heightIndex (j + 1))).2 (Fin.last (j + 2)) ≠ 0
    rw [pairTurned_right, hp, hh]
    simp [turnMatrix, h0]
  · refine ⟨heightIndex j, ?_⟩
    change (pairTurned (planeIndex j) (heightIndex (j + 1)) (turnMatrix t) (crossingVec (j + 2))
      (planeIndex j)).2 (Fin.last (j + 2)) ≠ 0
    rw [pairTurned_left _ (planeIndex_ne j), hp, hh]
    simp [turnMatrix, h0]

/-- The lower crossing has the family of the crossing. -/
theorem family_lowerCrossing :
    (lowerCrossing j).1.family = (sideCrossing (j + 2)).1.family :=
  suspBordism_crossingRead (j + 1)

/-- The frame of a tilt downwards of the flipped crossing is the crossing, turned. -/
theorem suspFrame_tilt_flipped :
    suspFrame (heightTilt (k := j + 1) (-1) (neg_ne_zero.2 one_ne_zero)
      (heightShearVec (k := j) 0 (-1) (crossingVec (j + 1)))) =
      pairTurned (planeIndex j) (heightIndex (j + 1)) (turnMatrix 1) (crossingVec (j + 2)) := by
  obtain ⟨hp, hh⟩ := crossingVec_plane j
  let v : Fin (j + 1 + 1) → Ambient (j + 1 + 1) :=
    heightShearVec (k := j) 0 (-1) (crossingVec (j + 1))
  have hv : v (heightIndex j) = ((0, -Pi.single (Fin.last (j + 1)) 1) : Ambient (j + 1 + 1)) := by
    change heightShearVec _ _ _ _ = _
    rw [heightShearVec_height, Wall.crossingVec_castSucc, Fin.succ_last]
    simp
  have hv' : ∀ i, i ≠ heightIndex j → v i = crossingVec (j + 1) i := fun i hi ↦ by
    change heightShearVec _ _ _ _ = _
    rw [heightShearVec_of_ne _ _ _ hi]
    simp
  have hz : ∀ i, i ≠ heightIndex j → (v i).2 (Fin.last (j + 1)) = 0 := fun i hi ↦ by
    rw [hv' i hi]
    induction i using Fin.lastCases with
    | last => simp [Wall.crossingVec_last, (Fin.last_pos' (n := j + 1)).ne']
    | cast q =>
      rw [Wall.crossingVec_castSucc]
      refine Pi.single_eq_of_ne (fun e ↦ hi ?_) _
      rw [Fin.succ_injective _ (e.symm.trans (Fin.succ_last j).symm)]
  have hb : ∀ i, tiltedTimes (-1) v ((heightIndex (j + 1)).succAbove i) =
      (v i).2 (Fin.last (j + 1)) :=
    fun i ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) _ _ _ i
  change (fun r ↦ CobordismGeneral.Slices.upVec
    (graphVector (heightIndex (j + 1)) (tiltedTimes (-1) v) v r) (tiltedTimes (-1) v r)) = _
  funext r
  induction r using Fin.succAboveCases (heightIndex (j + 1)) with
  | x =>
    rw [CobordismGeneral.Values.graphVector_self, tiltedTimes_height, pairTurned_right, hp, hh,
      Finset.sum_eq_single (heightIndex j) (fun i _ hi ↦ by rw [hb, hz i hi, zero_smul])
        (fun h ↦ absurd (Finset.mem_univ _) h), hb, hv]
    refine Prod.ext ?_ (funext fun i ↦ ?_)
    · simp [CobordismGeneral.Slices.upVec, turnMatrix]
    · induction i using Fin.lastCases with
      | last =>
        simp [CobordismGeneral.Slices.upVec, turnMatrix, (Fin.castSucc_ne_last _).symm]
        norm_num
      | cast i =>
        simp [CobordismGeneral.Slices.upVec, turnMatrix, Pi.single_apply, Fin.ext_iff, i.isLt.ne]
  | p q =>
    rw [CobordismGeneral.Values.graphVector_succAbove, hb]
    have e₁ : (heightIndex (j + 1)).succAbove (heightIndex j) = planeIndex j :=
      heightIndex_succAbove_castSucc (Fin.last j)
    rcases eq_or_ne q (heightIndex j) with rfl | hq
    · rw [e₁, pairTurned_left _ (planeIndex_ne j), hp, hh, hv]
      refine Prod.ext ?_ (funext fun i ↦ ?_)
      · simp [CobordismGeneral.Slices.upVec, turnMatrix]
      · induction i using Fin.lastCases with
        | last => simp [CobordismGeneral.Slices.upVec, turnMatrix, (Fin.castSucc_ne_last _).symm]
        | cast i =>
          simp [CobordismGeneral.Slices.upVec, turnMatrix, Pi.single_apply, Fin.ext_iff, i.isLt.ne]
          split_ifs <;> ring
    · rw [pairTurned_of_ne _ _ _
        (fun e ↦ hq (Fin.succAbove_right_injective (e.trans e₁.symm))) (Fin.succAbove_ne _ q),
        hz q hq, hv' q hq]
      induction q using Fin.lastCases with
      | last =>
        rw [heightIndex_succAbove_last, Wall.crossingVec_last, Wall.crossingVec_last]
        refine Prod.ext ?_ (funext fun i ↦ ?_)
        · simp [CobordismGeneral.Slices.upVec]
        · induction i using Fin.lastCases with
          | cast i => simp [CobordismGeneral.Slices.upVec, Pi.single_apply]
          | last => simp [CobordismGeneral.Slices.upVec]
      | cast q =>
        rw [heightIndex_succAbove_castSucc, Wall.crossingVec_castSucc, Wall.crossingVec_castSucc]
        refine Prod.ext ?_ (funext fun i ↦ ?_)
        · simp [CobordismGeneral.Slices.upVec]
        · induction i using Fin.lastCases with
          | cast i =>
            simp [CobordismGeneral.Slices.upVec, Pi.single_apply, Fin.ext_iff]
          | last =>
            have : (q : ℕ) ≠ j := fun h ↦ hq (Fin.ext (by simpa using h))
            simp [CobordismGeneral.Slices.upVec, Pi.single_apply, Fin.ext_iff]
            omega

/-- The frame of the lower crossing is that of the crossing, turned. -/
theorem value_lowerCrossing (p : (lowerCrossing j).1.family.total) :
    Opens.value (lowerCrossing j).1 p =
      pairTurned (planeIndex j) (heightIndex (j + 1)) (turnMatrix 1) (crossingVec (j + 2)) := by
  let q : (crossingRead (j + 1)).1.family.total :=
    CobordismGeneral.Slices.suspBase (k := fun i ↦ (arrowIndex (j + 2) i).len)
      (crossingRead (j + 1)).1.family p
  change suspFrame (heightTilt (k := j + 1) (-1) (neg_ne_zero.2 one_ne_zero)
    (heightShearVec (k := j) 0 (-1) (Opens.value (crossingRead (j + 1)).1 q))) = _
  rw [value_crossingRead]
  exact suspFrame_tilt_flipped j

/-- **The lower crossing is in the component of the crossing.** -/
theorem π₀_mk_lowerCrossing :
    SSet.π₀.mk (((Local.Sub.homOfLE (lowerBase_le_baseSub (k := j + 1))).app
      (crossingIndex (j + 2))).app (op ⦋0⦌) (lowerCrossing j)) =
      SSet.π₀.mk (crossingBase (j + 1)) := by
  let D := frameType (j + 1 + 1 + 1) (j + 1 + 1 + 1)
  let x : ((placeSub D isShapeProperty_isTransverse (crossingPlace j)).toDiagram.obj
      (crossingIndex (j + 2))) _⦋0⦌ :=
    ⟨(sideCrossing (j + 2)).1, (crossingBase (j + 1)).2.1,
      fun p ↦ Wall.value_sideCrossing (j + 2) p⟩
  have h := congrFun (HigherCat.mapπ₀_eq_of_homotopyClass_mk_eq (homotopyClass_placeMap_eq
    isShapeProperty_isTransverse (turnDeform j) (Q := basePlace)
    (v₀ := keepValue) (v₁ := placeAt (turnDeform j) 1) (hv₀ := fun _ _ _ _ hz ↦ hz)
    (hv₁ := isPlaceMap_turnDeform j 1)
    (hQ₀ := fun z ↦ by
      have := basePlace_turnDeform j 0 z
      change basePlace (z.1.1, turnDeform j (0, z)) at this
      rwa [turnDeform_zero] at this)
    (hQ₁ := basePlace_turnDeform j 1)
    (fun _ z _ ↦ turnDeform_zero j z)
    (fun _ _ _ ↦ rfl) (isPlaceMap_turnDeform j) (basePlace_turnDeform j)
    (crossingIndex (j + 2)))) (SSet.π₀.mk x)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · refine congrArg SSet.π₀.mk (Subtype.ext
      (StructuredFamily.eq_of_value_eq (family_lowerCrossing j) fun p hp hp' ↦ ?_))
    refine (value_lowerCrossing j ⟨p, hp⟩).trans ?_
    exact congrArg (pairTurned (planeIndex j) (heightIndex (j + 1)) (turnMatrix 1))
      (Wall.value_sideCrossing (j + 2) ⟨p, hp'⟩).symm
  · exact congrArg SSet.π₀.mk (Subtype.ext (StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl))

/-- **Evaluation in the component of the crossing is evaluation at the lower crossing**, up to
homotopy. -/
theorem isHomotopic_precomp_lowerCrossing
    {x : ((baseSub (j + 2)).toDiagram.obj (crossingIndex (j + 2))) _⦋0⦌}
    (hx : SSet.π₀.mk x = SSet.π₀.mk (crossingBase (j + 1))) (Z : Local.Diagram (j + 3)) :
    Canon.IsHomotopic (mapSpace.precomp (elementMap x) Z)
      (mapSpace.precomp (Local.Sub.homOfLE (lowerBase_le_baseSub (k := j + 1))) Z ≫
        mapSpace.precomp (elementMap (lowerCrossing j)) Z) := by
  rw [← Canon.mapSpace.precomp_comp, CobordismGeneral.Slices.elementMap_comp]
  exact CobordismLow.Slices.isHomotopic_precomp_elementMap
    (hx.trans (π₀_mk_lowerCrossing j).symm) Z

end CobordismProgram.Walls
