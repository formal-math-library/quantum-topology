import Canon.CobordismProgram.Wall.Proofs.Base.Cap.Corner
import Canon.CobordismProgram.Wall.Proofs.Base.Cap.Turn

/-!
# The round cap on the wall is the turned round cap

With the coordinates as positions the round cap on the wall has the last coordinate in the
position of the wall and the others after it.  Reflecting the last coordinate, which changes no
time, these are the turned positions of the round cap with coordinate positions, and the frame is
the turned one.

## Main results

* `CobordismProgram.Walls.roundWallCap_eq`: **the caps agree.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Function Matrix HigherCat Canon
  Canon.Bordism
open CobordismLow
open CobordismLow.Local (Index part insertParam)
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Sites (intervalReading)
open CobordismGeneral.Generation (Coord cubeCorner profileTimes timedRows modelForm foldProfile
  faceGrid colour)
open CobordismGeneral.Values (timeSign timeSign_self timeSign_of_ne timeSign_mul_self flipVector
  lastZero lastZero_apply roundEndFraming roundEndProfile roundEndGrid fallingWeight coordinateCap
  positionPatches positionFamily isPlaced_position norm_le_of_face norm_le_two_of_roundEnd
  isProfileModel_roundEnd value_patchField intervalReading_read blendPosition_zero)
open CobordismProgram.Collar (IsWallModel wallCoords wallCoords_last blendPlace blendPlace_zero
  blendPatches)
open CobordismProgram.Excision (sideSub)
open CobordismProgram.Wall (wallSide)
open scoped unitInterval

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Walls

variable {d : ℕ}

/-- The inclusion of finitely many coordinates commutes with moved positions. -/
theorem place_inclLinear {n N : ℕ} (T : PositionPerm) (hN : T.bound ≤ N)
    (q : (Fin N → ℝ) × (Fin n → ℝ)) :
    T.place n (inclLinear n N q) = inclLinear n N (T.chart hN q) := by
  refine Prod.ext (funext fun r ↦ ?_) rfl
  by_cases h : r < N
  · simp [PositionPerm.chart, inclLinear, h, T.perm_lt hN h]
  · simp [inclLinear, h, T.perm_eq_self r (hN.trans (not_lt.1 h))]

/-- The last coordinate reflected. -/
def reflectLast (d : ℕ) : Coord (d + 1) →L[ℝ] Coord (d + 1) :=
  ContinuousLinearMap.pi fun r ↦ timeSign (Fin.last d) r • ContinuousLinearMap.proj r

/-- A reflected coordinate. -/
@[simp]
theorem reflectLast_apply (u : Coord (d + 1)) (r : Fin (d + 1)) :
    reflectLast d u r = timeSign (Fin.last d) r * u r :=
  rfl

/-- Reflecting twice changes nothing. -/
theorem reflectLast_reflectLast (u : Coord (d + 1)) : reflectLast d (reflectLast d u) = u :=
  funext fun r ↦ by simp [← mul_assoc, timeSign_mul_self]

/-- The coordinate vectors are reflected by their signs. -/
theorem reflectLast_single (r : Fin (d + 1)) :
    reflectLast d (Pi.single r 1) = timeSign (Fin.last d) r • Pi.single r 1 :=
  funext fun s ↦ by
    rcases eq_or_ne s r with rfl | h <;> simp [*]

/-- The part on the wall is kept. -/
theorem wallCoords_reflectLast (u : Coord (d + 1)) :
    wallCoords (reflectLast d u) = wallCoords u :=
  funext fun r ↦ by
    rcases eq_or_ne r (Fin.last d) with rfl | h
    · simp [wallCoords_last]
    · simp [wallCoords, h, timeSign_of_ne _ h]

/-- **The coordinates as positions, turned**, are those on the wall of the reflected point. -/
theorem chart_turnPositions (hN : (turnPositions d).bound ≤ d + 1 + 1) (u t : Coord (d + 1)) :
    (turnPositions d).chart hN (lastZero (d + 1) u, t) =
      (blendPlace 0 (reflectLast d u) + Pi.single 0 (1 * reflectLast d u (Fin.last d)), t) := by
  refine Prod.ext (funext fun r ↦ ?_) rfl
  rw [blendPlace_zero, wallCoords_reflectLast, lastZero_apply]
  induction r using Fin.cases with
  | zero =>
    simp [PositionPerm.chart, turnPositions, Fin.snoc, timeSign_self]
    rfl
  | succ r =>
    simp only [Pi.add_apply, Fin.cons_succ, Pi.single_eq_of_ne (Fin.succ_ne_zero r), add_zero]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 r.2) with h | h
    · have hr : r ≠ Fin.last d := fun e ↦ h.ne (congrArg Fin.val e)
      simp [PositionPerm.chart, turnPositions, wallCoords, hr, Fin.snoc, Nat.succ_le_of_lt h]
      omega
    · obtain rfl : r = Fin.last d := Fin.ext h
      simp [PositionPerm.chart, turnPositions, wallCoords_last, Fin.snoc]

section Families

variable {m : ℕ} {P : Type} [TopologicalSpace P] [T2Space P]
  {L : CobordismGeneral.Generation.Rows P d} {μ : Coord d × P → ℝ}
  {B : CobordismGeneral.Generation.Forms P d} {k : Fin (d + 1) → ℕ} {D : MovingGrid P k}
  {o : Option (Fin m)} (hW : IsWallModel D L μ B)
  (h : CobordismGeneral.Generation.IsProfileModel D L μ B
    (CobordismGeneral.Generation.standardFrame d P) o)
  {tag : Coord (d + 1) × P → Fin (d + 1) → Coord (d + 1)}
  (ha : ContinuousOn tag {q | profileTimes L μ B q ∈ D.span q.2}) (w : C(P, I)) {R R' : ℝ}
  (hR : ∀ q, profileTimes L μ B q ∈ D.span q.2 → ‖q.1‖ ≤ R)
  (hR' : ∀ q, profileTimes L μ B q ∈ D.span q.2 → (1 - (w q.2 : ℝ)) * ‖q.1‖ ≤ R')
  {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))

omit [T2Space P] in
include hW in
/-- The times do not see the sign of the last coordinate. -/
theorem profileTimes_reflectLast (u : Coord (d + 1)) (p : P) :
    profileTimes L μ B (reflectLast d u, p) = profileTimes L μ B (u, p) := by
  rw [hW.profileTimes_eq (reflectLast d u, p), hW.profileTimes_eq (u, p)]
  simp [wallCoords_reflectLast]

/-- **At weight zero the family on the wall, its labels forgotten, is the turned family at
coordinate positions.** -/
theorem value_blendFamily_turned (hw : ∀ s, (w (g s) : ℝ) = 0)
    (p : (hW.blendFamily w hR' h ha g).family.total)
    (hp : p.1 ∈ ((turnPositions d).movedStructured (positionFamily h hR w g)).family.total) :
    (value (hW.blendFamily w hR' h ha g) p).1 = flipVector (Fin.last d)
      (value ((turnPositions d).movedStructured (positionFamily h hR w g)) ⟨p.1, hp⟩) := by
  have hN : (turnPositions d).bound ≤ d + 1 + 1 := Nat.le_succ _
  let q : (positionFamily h hR w g).family.total := (turnPositions d).oldPoint ⟨p.1, hp⟩
  obtain ⟨i, u, hu, he⟩ := ((isPlaced_position h hR w).mem_total_family_iff g q.1).1 q.2
  have hw' : (w (g p.1.2) : ℝ) = 0 := hw _
  let A := blendPatches D L μ B (CobordismGeneral.Generation.standardFrame d P) o w
  let A' := positionPatches L μ B D o w
  let T := (turnPositions d).chart (n := d + 1) hN
  have hpar : ∀ v, A.param i (v, g p.1.2) = T (A'.param i (reflectLast d v, g p.1.2)) := fun v ↦ by
    change (blendPlace (w (g p.1.2) : ℝ) v + Pi.single 0 (1 * v (Fin.last d)),
        profileTimes L μ B (v, g p.1.2)) =
      T (CobordismGeneral.Values.blendPosition (w (g p.1.2) : ℝ) (reflectLast d v),
        profileTimes L μ B (reflectLast d v, g p.1.2))
    rw [hw', blendPosition_zero, chart_turnPositions, reflectLast_reflectLast,
      profileTimes_reflectLast hW]
  have hpoint : A.point i (reflectLast d u, g p.1.2) = p.1.1 := by
    refine (congrArg (inclLinear (d + 1) (d + 1 + 1)) (hpar _)).trans ?_
    rw [reflectLast_reflectLast]
    refine (place_inclLinear _ hN _).symm.trans ?_
    refine (congrArg ((turnPositions d).place (d + 1)) he).trans ?_
    exact congrArg Prod.fst ((turnPositions d).point_symm_point p.1)
  have hdom : (reflectLast d u, g p.1.2) ∈ A.dom i := by
    change profileTimes L μ B (reflectLast d u, g p.1.2) ∈ D.span (g p.1.2)
    rw [profileTimes_reflectLast hW]
    exact hu
  refine (congrArg Prod.fst (CobordismGeneral.Sites.value_labelled (hW.isPlaced_blend w hR' h)
    (tag := fun _ ↦ tag) (fun _ ↦ ha) g p hdom hpoint)).trans ?_
  funext l
  change inclLinear (d + 1) (d + 1 + 1) (A.deriv i (reflectLast d u, g p.1.2) (Pi.single l 1)) =
    timeSign (Fin.last d) l • (turnPositions d).place (d + 1)
      (value (positionFamily h hR w g) q l)
  rw [show value (positionFamily h hR w g) q = fun l ↦ inclLinear (d + 1) (d + 1 + 1)
    (A'.deriv i (u, g p.1.2) (Pi.single l 1)) from value_patchField _ _ _ g q hu he]
  have hd : HasFDerivAt (fun v ↦ A.param i (v, g p.1.2))
      ((T.comp (A'.deriv i (u, g p.1.2))).comp (reflectLast d)) (reflectLast d u) := by
    have h' : HasFDerivAt (fun v ↦ A'.param i (v, g p.1.2)) (A'.deriv i (u, g p.1.2))
        (reflectLast d (reflectLast d u)) := by
      rw [reflectLast_reflectLast]
      exact ((isPlaced_position h hR w).smooth i).hasFDerivAt hu
    exact ((T.hasFDerivAt.comp _ h').comp _ (reflectLast d).hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hpar)
  rw [show A.deriv i (reflectLast d u, g p.1.2) = _ from hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, reflectLast_single, map_smul]
  exact congrArg (timeSign (Fin.last d) l • ·) (place_inclLinear _ hN _).symm

/-- The families of points agree. -/
theorem movedFamily_eq_blendFamily (hw : ∀ s, (w (g s) : ℝ) = 0) :
    ((turnPositions d).movedStructured (positionFamily h hR w g)).family =
      (hW.blendFamily w hR' h ha g).family := by
  have hN : (turnPositions d).bound ≤ d + 1 + 1 := Nat.le_succ _
  refine BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_)
  change (turnPositions d).symm.point p ∈
      (positionPatches L μ B D o w).piece g (fun i ↦ o.toList.get i = β) ↔
    p ∈ (blendPatches D L μ B (CobordismGeneral.Generation.standardFrame d P) o w).piece g
      (fun i ↦ o.toList.get i = β)
  refine (((positionPatches L μ B D o w).mem_piece_iff g _ _).trans ?_).trans
    ((blendPatches D L μ B (CobordismGeneral.Generation.standardFrame d P) o w).mem_piece_iff
      g _ p).symm
  have key : ∀ i v, (positionPatches L μ B D o w).point i (v, g p.2) =
        ((turnPositions d).symm.point p).1 ↔
      (blendPatches D L μ B (CobordismGeneral.Generation.standardFrame d P) o w).point i
        (reflectLast d v, g p.2) = p.1 := fun i v ↦ by
    have e : (blendPatches D L μ B (CobordismGeneral.Generation.standardFrame d P) o w).point i
        (reflectLast d v, g p.2) = (turnPositions d).place (d + 1)
          ((positionPatches L μ B D o w).point i (v, g p.2)) := by
      change inclLinear (d + 1) (d + 1 + 1) (blendPlace (w (g p.2) : ℝ) (reflectLast d v) +
          Pi.single 0 (1 * reflectLast d v (Fin.last d)),
          profileTimes L μ B (reflectLast d v, g p.2)) =
        (turnPositions d).place (d + 1) (inclLinear (d + 1) (d + 1 + 1)
          (CobordismGeneral.Values.blendPosition (w (g p.2) : ℝ) v,
            profileTimes L μ B (v, g p.2)))
      rw [hw, blendPosition_zero, place_inclLinear _ hN, chart_turnPositions,
        profileTimes_reflectLast hW]
    rw [e]
    exact ⟨fun h' ↦ by rw [h']; exact (turnPositions d).place_symm_place p.1,
      fun h' ↦ ((turnPositions d).symm_place_place _).symm.trans (congrArg _ h')⟩
  refine exists_congr fun i ↦ ⟨fun ⟨v, hl, hv, he⟩ ↦ ⟨reflectLast d v, hl, ?_, (key i v).1 he⟩,
    fun ⟨v, hl, hv, he⟩ ↦ ⟨reflectLast d v, hl, ?_, (key i _).2 ?_⟩⟩
  · change profileTimes L μ B (reflectLast d v, g p.2) ∈ D.span (g p.2)
    rw [profileTimes_reflectLast hW]
    exact hv
  · change profileTimes L μ B (reflectLast d v, g p.2) ∈ D.span (g p.2)
    rw [profileTimes_reflectLast hW]
    exact hv
  · rwa [reflectLast_reflectLast]

end Families

/-- **The round cap on the wall is the turned round cap with coordinate positions.** -/
theorem roundWallCap_eq (j : ℕ) :
    roundWallCap j ≫ (sideSub (wallSide (j + 1))).ι =
      coordinateCap j ≫ turnTilted (j + 1) := by
  refine NatTrans.ext (funext fun c ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  let g : C(Canon.TopologicalSimplex l.unop.len, I) := intervalReading.read
    ((Δ[1] : SSet.{0}).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
      (SSet.stdSimplex.obj₀Equiv.symm 1))
  have hw : ∀ s, (fallingWeight (g s) : ℝ) = 0 := fun s ↦ by
    have e : g s = 1 := by
      change intervalReading.read _ s = 1
      rw [intervalReading.read_map, intervalReading_read.2]
      rfl
    rw [e]
    exact congrArg Subtype.val unitInterval.symm_one
  let hW := (isWallModel_cornerProfile (roundEndFraming j) (fun _ ↦ roundFraming_last 1)
    CobordismGeneral.Values.isCornerProfile_roundEnd (ContinuousMap.const I (1 : I))).reindex
      fun r ↦ Local.vertexMap z.1 r
  have hR' : ∀ q, profileTimes (timedRows (roundEndFraming j)) (foldProfile j roundEndProfile)
      (modelForm (roundEndFraming j) 0) q ∈ (faceGrid (roundEndGrid j) z.1).span q.2 →
        (1 - (fallingWeight q.2 : ℝ)) * ‖q.1‖ ≤ 2 := fun q hq ↦
    blend_bound_roundEnd q (MovingGrid.span_reindex_subset _ _ q.2 hq)
  have hfam := movedFamily_eq_blendFamily hW (isProfileModel_roundEnd z.1 z.2)
    (CobordismGeneral.Generation.framingLabel (roundEndFraming j)).continuous.continuousOn
    fallingWeight (norm_le_of_face norm_le_two_of_roundEnd z.1) hR' g hw
  refine StructuredFamily.eq_of_value_eq hfam.symm fun p hp hp' ↦ ?_
  exact value_blendFamily_turned hW (isProfileModel_roundEnd z.1 z.2)
    (CobordismGeneral.Generation.framingLabel (roundEndFraming j)).continuous.continuousOn
    fallingWeight (norm_le_of_face norm_le_two_of_roundEnd z.1) hR' g hw ⟨p, hp⟩ hp'

end CobordismProgram.Walls

end
