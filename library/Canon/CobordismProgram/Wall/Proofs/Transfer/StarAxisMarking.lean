import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisLineData
import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisMarking
import Canon.CobordismProgram.Wall.Proofs.Transfer.MorseNatural
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarAxis
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarLineData

/-!
# Moving positions across the wall to the marks

Constant data along the axis of a model across the wall are line data across the wall.  Keeping
the first position, the other positions of the model move to the marks in the even slots of the
coordinates on the wall, and these to the first slots.  The stages are models across the wall, and
the last model gives the families of the line data with the positions of the wall.

## Main definitions

* `CobordismProgram.Transfer.wallMarking`, `wallPacking`, `wallMarked`: the models.

## Main results

* `CobordismProgram.Transfer.isWallLine_lineData`: the line data lie across the wall.
* `CobordismProgram.Transfer.IsWallAxis.wallMarking`, `wallPacking`, `wallMarked`: the stages.
* `CobordismProgram.Transfer.family_wallMarked`: the families of the line data.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.DimensionOne (shiftStage moveStage shiftCoords keepCoords oddCoords)
open CobordismLow.Opens (value)
open CobordismGeneral (CriticalData)
open CobordismGeneral.Sites (evenCoords)
open CobordismGeneral.Generation (Coord AxisModel IsAxisBirth IsAxisModel IsAxisLine axisRows
  axisPatches profileTimes foldProfile zoomPosition injective_zoomPosition profilePatches
  standardFrame linearIndependent_standardFrame)
open CobordismGeneral (frameMap frameMap_apply bijective_frameMap)
open scoped ContDiff Topology unitInterval

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Transfer

variable {j m : ℕ} {P : Type} [TopologicalSpace P] {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)}

/-! ### Positions with a chosen first slot -/

/-- In `ℝ^∞` a number added in the first slot is added to the first position. -/
theorem inclLinear_add_single {n K : ℕ} (g : Fin (K + 1) → ℝ) (c : ℝ) (t : Coord n) :
    inclLinear n (K + 1) (g + Pi.single 0 c, t) =
      inclLinear n (K + 1) (g, t) + (Pi.single 0 c, 0) := by
  refine Prod.ext (funext fun i ↦ ?_) (add_zero _).symm
  simp only [Prod.fst_add, Pi.add_apply, CobordismGeneral.Sites.inclLinear_fst]
  split_ifs with hi
  · rcases eq_or_ne i 0 with rfl | h0
    · simp
    · simp [h0, show (⟨i, hi⟩ : Fin (K + 1)) ≠ 0 from fun e ↦ h0 (congrArg Fin.val e)]
  · simp [show i ≠ 0 by omega]

/-- Its first slot, when that of the rest is free. -/
theorem headCoord_add_single {K : ℕ} {g : Fin (K + 1) → ℝ} (hg : g 0 = 0) (c : ℝ) :
    headCoord (K + 1) (g + Pi.single 0 c) = c := by
  simp [headCoord, hg]

/-- Its other slots. -/
theorem tailCoords_add_single {K : ℕ} (g : Fin (K + 1) → ℝ) (c : ℝ) :
    tailCoords (K + 1) (g + Pi.single 0 c) = tailCoords (K + 1) g := by
  refine funext fun i ↦ ?_
  simp only [tailCoords, ContinuousLinearMap.coe_pi']
  split_ifs with hi
  · simp [show (⟨(i : ℕ) + 1, hi⟩ : Fin (K + 1)) ≠ 0 from fun e ↦ Nat.succ_ne_zero _
      (congrArg Fin.val e)]
  · rfl

/-- The first position of a model. -/
def wallHead (A : AxisModel P k m) (q : Coord (j + 2) × P) : ℝ :=
  headCoord A.size (A.place q)

/-- The first position is smooth along fibres. -/
theorem isSmoothAlongFibres_wallHead {A : AxisModel P k m}
    (hA : IsSmoothAlongFibres A.place univ) : IsSmoothAlongFibres (wallHead A) univ :=
  hA.comp_left (headCoord A.size)

/-! ### The models -/

variable (A : AxisModel P k m) (ℓ : C(P, Coord (j + 2) →L[ℝ] Coord (j + 2)))

/-- The positions of the move to the even slots. -/
def markingPositions (q : Coord (j + 2) × P × I) :
    Fin (2 * A.size + 2 + 2 * (j + 1 + 1 + 1) + 1) → ℝ :=
  moveSlots (j + 1) A.size
      (A.place (q.1, q.2.1), ℓ q.2.1 q.1, shiftStage q.2.2, moveStage q.2.2) +
    Pi.single 0 (wallHead A (q.1, q.2.1))

/-- The positions of the move to the first slots. -/
def packingPositions (q : Coord (j + 2) × P × I) : Fin (2 * (j + 2) + 1 + 1) → ℝ :=
  zoomPosition (j + 2) (q.2.2 : ℝ) (wallMark (ℓ q.2.1 q.1)) +
    Pi.single 0 (wallHead A (q.1, q.2.1))

/-- The positions at the marks on the wall. -/
def markedPositions (q : Coord (j + 2) × P) : Fin (j + 1 + 1 + 1) → ℝ :=
  wallMark (ℓ q.2 q.1) + Pi.single 0 (wallHead A q)

/-- The other positions move to the marks of the coordinates on the wall in the even slots. -/
def wallMarking : AxisModel (P × I) k m :=
  (A.comap ⟨Prod.fst, continuous_fst⟩).withPlace _ (markingPositions A ℓ)

/-- The marks move from the even slots to the first ones. -/
def wallPacking : AxisModel (P × I) k m :=
  (A.comap ⟨Prod.fst, continuous_fst⟩).withPlace _ (packingPositions A ℓ)

/-- The model at the marks on the wall. -/
def wallMarked : AxisModel P k m :=
  A.withPlace _ (markedPositions A ℓ)

variable {A} {Q : CriticalData (j + 2) → Prop}

/-! ### Constant data along the axis -/

/-- The frame at zero takes the last vector to the vector across the wall. -/
theorem frameMap_normalVec (z : ℝ × P) :
    frameMap (A.frame z) (normalVec j) = wallVector A z := by
  simp [frameMap_apply, normalVec, Pi.single_apply]

/-- **Constant data along the axis of a model across the wall lie across the wall.** -/
theorem isWallLine_lineData (hw : IsWallAxis p A) (hl : IsAxisLine p A) (h : IsAxisBirth p Q A)
    (hQ : ∀ J : CriticalData (j + 1 + 1),
      Q J → J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) :
    IsWallLine (hl.lineData h hQ) where
  rows_single s := funext fun r ↦ by
    change h.lineRows s (normalVec j) r = 0
    rw [h.lineRows_apply, frameMap_normalVec, hw.rows, hw.cross]
    simp
  form_single s v := by
    change h.lineForms s (normalVec j) v =
      h.lineForms s (normalVec j) (normalVec j) * v (Fin.last (j + 1))
    conv_lhs => rw [pi_eq_sum_univ' v, map_sum, Fin.sum_univ_castSucc]
    rw [Finset.sum_eq_zero fun i _ ↦ ?_, zero_add, map_smul, smul_eq_mul, mul_comm]
    rw [map_smul, h.lineForms_apply, frameMap_normalVec,
      show frameMap (A.frame (0, s)) (Pi.single i.castSucc 1) = A.frame (0, s) i.castSucc by
        simp [frameMap_apply, Pi.single_apply], hw.split, smul_zero]
  coeff_pos s := by
    change 0 < h.lineForms s (normalVec j) (normalVec j)
    rw [h.lineForms_apply, frameMap_normalVec]
    exact hw.pos (0, s)

variable (hw : IsWallAxis p A) (hl : IsAxisLine p A) (h : IsAxisBirth p Q A)
include hw hl h

/-- **The first position is a multiple of the last coordinate in the frame at zero.** -/
theorem wallHead_eq (u : Coord (j + 2)) (s : P) :
    wallHead A (u, s) = wallNorm A (0, s) * h.lineCoords s u (Fin.last (j + 1)) := by
  set v := h.lineCoords s u with hv
  have hu : u = frameMap (A.frame (0, s)) v := (h.frame_lineCoords s u).symm
  have hf : wallVector A (u p, s) = wallVector A (0, s) := by
    simp only [wallVector, hl.frame_eq (u p) s]
  have hsum : A.form (0, s) (wallVector A (0, s)) u =
      v (Fin.last (j + 1)) * A.form (0, s) (wallVector A (0, s)) (wallVector A (0, s)) := by
    rw [hu, frameMap_apply, map_sum, Fin.sum_univ_castSucc]
    simp [hw.split]
  rw [wallHead, hw.head]
  simp only [wallNorm, hf, hl.form_eq (u p) s]
  rw [h.symm, hsum]
  have hne := (hw.norm_pos (0, s)).ne'
  field_simp
  rw [Real.sq_sqrt (hw.pos (0, s)).le]

/-- The first position and the wall marks determine the point. -/
theorem eq_of_wallHead_wallMark {s : P} {u u' : Coord (j + 2)}
    (h₀ : wallHead A (u, s) = wallHead A (u', s))
    (h₁ : wallMark (h.lineCoords s u) = wallMark (h.lineCoords s u')) : u = u' := by
  rw [wallHead_eq hw hl h, wallHead_eq hw hl h] at h₀
  exact h.injective_lineCoords s
    (eq_of_wallMark_eq h₁ (mul_left_cancel₀ (hw.norm_pos _).ne' h₀))

/-- So do their differentials. -/
theorem eq_zero_of_wallHead_wallMark {u v : Coord (j + 2)} {s : P}
    (h₀ : fibreDeriv (wallHead A) (u, s) v = 0)
    (h₁ : fderiv ℝ wallMark (h.lineCoords s u) (h.lineCoords s v) = 0) : v = 0 := by
  have hlin : HasFDerivAt (fun x ↦ wallHead A (x, s))
      (wallNorm A (0, s) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (j + 2) ↦ ℝ)
        (Fin.last (j + 1))).comp (h.lineCoords s)) u := by
    simp only [wallHead_eq hw hl h]
    exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (j + 2) ↦ ℝ)
      (Fin.last (j + 1))).comp (h.lineCoords s)).hasFDerivAt).const_mul _
  have e : wallNorm A (0, s) * h.lineCoords s v (Fin.last (j + 1)) = 0 :=
    ((DFunLike.congr_fun hlin.fderiv v).symm.trans h₀ :)
  exact h.injective_lineCoords s ((eq_zero_of_fderiv_wallMark h₁
    ((mul_eq_zero.1 e).resolve_left (hw.norm_pos _).ne')).trans (map_zero _).symm)

omit hw hl in
/-- The coordinates of the marks are smooth along fibres. -/
theorem isSmoothAlongFibres_wallMark {R : Type} [TopologicalSpace R] (g : C(R, P)) :
    IsSmoothAlongFibres (fun q : Coord (j + 2) × R ↦ wallMark (h.lineCoords (g q.2) q.1)) univ :=
  (IsSmoothAlongFibres.of_contDiff_param
    (g := fun z : Coord (j + 2) × (Coord (j + 2) →L[ℝ] Coord (j + 2)) ↦ z.2 z.1)
    (contDiff_snd.clm_apply contDiff_fst) (φ := fun r ↦ h.lineCoords (g r))
    (h.lineCoords.continuous.comp g.continuous) univ).comp_contDiff contDiff_wallMark isOpen_univ

omit hw hl in
/-- Along the vector across the wall the wall marks do not change. -/
theorem wallMark_lineCoords_add (s : P) (u : Coord (j + 2)) (t : ℝ) :
    wallMark (h.lineCoords s (u + t • wallVector A (0, s))) = wallMark (h.lineCoords s u) := by
  rw [map_add, map_smul, ← frameMap_normalVec, h.lineCoords_frame, ← wallMark_wallCoords,
    ← wallMark_wallCoords (h.lineCoords s u)]
  congr 1
  refine funext fun r ↦ ?_
  rcases eq_or_ne r (Fin.last (j + 1)) with rfl | hr
  · simp [Collar.wallCoords_last]
  · simp [Collar.wallCoords, hr, normalVec]

omit hl h in
/-- The positions other than the first do not change along the vector across the wall. -/
theorem dropFirst_fibreDeriv (q : Coord (j + 2) × P) :
    dropFirst A.size (fibreDeriv A.place q (wallVector A (q.1 p, q.2))) = 0 := by
  refine funext fun i ↦ ?_
  rw [dropFirst_apply]
  split_ifs with hi
  · rfl
  · obtain ⟨i, hi'⟩ := i
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    have := congrFun (hw.collar q) ⟨r, by omega⟩
    simpa [tailCoords, hi'] using this

/-- **New positions with the old first one and others constant along the vector across the wall
keep models across the wall.** -/
theorem IsWallAxis.withPlace {R : Type} [TopologicalSpace R] (φ : C(R, P)) {N : ℕ}
    {G : Coord (j + 2) × R → Fin N → ℝ} (hG : IsSmoothAlongFibres G univ)
    (h₀ : ∀ q, headCoord N (G q) = wallHead A (q.1, φ q.2))
    (h₁ : ∀ (u : Coord (j + 2)) (r : R), HasDerivAt
      (fun t : ℝ ↦ tailCoords N (G (u + t • wallVector A (0, φ r), r))) 0 0) :
    IsWallAxis p ((A.comap φ).withPlace N G) where
  cross z := hw.cross (z.1, φ z.2)
  rows z := hw.rows (z.1, φ z.2)
  pos z := hw.pos (z.1, φ z.2)
  split z := hw.split (z.1, φ z.2)
  head q := (h₀ q).trans (hw.head (q.1, φ q.2))
  collar q := by
    obtain ⟨u, r⟩ := q
    have e : wallVector ((A.comap φ).withPlace N G) (u p, r) = wallVector A (0, φ r) :=
      congrFun (hl.frame_eq (u p) (φ r)) _
    rw [e]
    exact ((((tailCoords N).hasFDerivAt.comp u (hG.hasFDerivAt (q := (u, r)) trivial))
      ).comp_hasDerivAt_of_eq (0 : ℝ)
        (CobordismGeneral.Sites.hasDerivAt_add_smul u (wallVector A (0, φ r)) 0) (by simp)).unique
          (h₁ u r)
  shear q hq := by
    obtain ⟨u, r⟩ := q
    have hq' : headCoord A.size (A.place (u, φ r)) = 0 := (h₀ (u, r)).symm.trans hq
    have e₁ := ((headCoord N).hasFDerivAt.comp u (hG.hasFDerivAt (q := (u, r)) trivial))
    have e₂ := ((headCoord A.size).hasFDerivAt.comp u
      (h.smooth_place.hasFDerivAt (q := (u, φ r)) trivial))
    have e₃ := e₁.unique (e₂.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ h₀ (x, r)))
    exact (DFunLike.congr_fun e₃ (Pi.single p 1 + A.tilt (u, φ r))).trans
      (hw.shear (u, φ r) hq')

/-! ### The stages -/

omit hw hl in
/-- The positions of the move are smooth along fibres. -/
theorem isSmoothAlongFibres_wallMarking :
    IsSmoothAlongFibres (markingPositions A h.lineCoords) univ := by
  have hst : Continuous fun w : P × I ↦ (shiftStage w.2, moveStage w.2) := by
    unfold shiftStage moveStage
    fun_prop
  have hp : IsSmoothAlongFibres (fun q : Coord (j + 2) × P × I ↦ A.place (q.1, q.2.1)) univ :=
    (h.smooth_place.pullback (continuous_fst : Continuous fun z : P × I ↦ z.1)).mono
      fun _ _ ↦ trivial
  have hℓ : IsSmoothAlongFibres (fun q : Coord (j + 2) × P × I ↦ h.lineCoords q.2.1 q.1) univ :=
    CobordismGeneral.Generation.isSmoothAlongFibres_markCoords
  have h₁ : IsSmoothAlongFibres (fun q : Coord (j + 2) × P × I ↦ moveSlots (j + 1) A.size
      (A.place (q.1, q.2.1), h.lineCoords q.2.1 q.1, shiftStage q.2.2, moveStage q.2.2)) univ :=
    IsSmoothAlongFibres.comp_contDiff (contDiff_moveSlots (j + 1) A.size)
      (hp.prodMk (hℓ.prodMk (IsSmoothAlongFibres.of_contDiff_param
        (g := fun z : Coord (j + 2) × ℝ × ℝ ↦ z.2) contDiff_snd
        (φ := fun w : P × I ↦ (shiftStage w.2, moveStage w.2)) hst univ))) isOpen_univ
  exact (h₁.add ((((isSmoothAlongFibres_wallHead h.smooth_place).pullback
    (continuous_fst : Continuous fun z : P × I ↦ z.1)).mono fun _ _ ↦ trivial).comp_left
      (ContinuousLinearMap.single ℝ
        (fun _ : Fin (2 * A.size + 2 + 2 * (j + 1 + 1 + 1) + 1) ↦ ℝ) 0))).congr isOpen_univ
    fun _ _ ↦ rfl

/-- **The move to the even slots is by models of births across the wall.** -/
theorem IsWallAxis.marking :
    IsWallAxis p (wallMarking A h.lineCoords) ∧ IsAxisBirth p Q (wallMarking A h.lineCoords) := by
  have hG := isSmoothAlongFibres_wallMarking h
  have hhead : ∀ q : Coord (j + 2) × P × I,
      headCoord _ (markingPositions A h.lineCoords q) = wallHead A (q.1, q.2.1) :=
    fun q ↦ headCoord_add_single (moveSlots_zero _) _
  refine ⟨hw.withPlace hl h ⟨Prod.fst, continuous_fst⟩ hG hhead fun u r ↦ ?_,
    (h.comap (⟨Prod.fst, continuous_fst⟩ : C(P × I, P))).withPlace hG (fun w u u' hu e ↦ ?_)
      fun q v hv e ↦ ?_⟩
  · -- along the vector across the wall only the first position changes
    obtain ⟨s, w⟩ := r
    have hd : HasDerivAt (fun t : ℝ ↦ dropFirst A.size
        (A.place (u + t • wallVector A (0, s), s))) 0 0 := by
      have hd' := ((dropFirst A.size).hasFDerivAt.comp u
        (h.smooth_place.hasFDerivAt (q := (u, s)) trivial)).comp_hasDerivAt_of_eq (0 : ℝ)
          (CobordismGeneral.Sites.hasDerivAt_add_smul u (wallVector A (0, s)) 0) (by simp)
      refine hd'.congr_deriv ?_
      have := dropFirst_fibreDeriv hw (u, s)
      rwa [show wallVector A (u p, s) = wallVector A (0, s) from
        congrFun (hl.frame_eq (u p) s) _] at this
    let L : (Fin A.size → ℝ) →L[ℝ] Fin (2 * A.size + 2 + 2 * (j + 1 + 1 + 1) + 1) → ℝ :=
      (tailCoords _).comp ((1 - moveStage w) • (Patches.padCoords (2 * A.size + 3) _).comp
        ((1 - shiftStage w) • keepCoords A.size + shiftStage w • oddCoords A.size))
    have e : (fun t : ℝ ↦ tailCoords _ (markingPositions A h.lineCoords
        (u + t • wallVector A (0, s), s, w))) =
      fun t ↦ L (dropFirst A.size (A.place (u + t • wallVector A (0, s), s))) +
        tailCoords _ (moveStage w • evenCoords (j + 1 + 1) _
          (wallMark (h.lineCoords s u))) := funext fun t ↦ by
      simp only [markingPositions]
      rw [tailCoords_add_single]
      simp only [moveSlots, wallMark_lineCoords_add h s u t]
      simp [L, shiftCoords, map_add, map_smul]
    simp only [ContinuousMap.coe_mk]
    rw [e]
    simpa using (L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd).add_const
      (tailCoords _ (moveStage w • evenCoords (j + 1 + 1) _ (wallMark (h.lineCoords s u))))
  · have h₀ := congrArg (headCoord _) e
    rw [show headCoord _ (markingPositions A h.lineCoords (u, w)) = _ from hhead (u, w),
      show headCoord _ (markingPositions A h.lineCoords (u', w)) = _ from
        hhead (u', w)] at h₀
    replace e := (add_left_injective _) (e.trans (congrArg (fun c ↦ _ + Pi.single 0 c) h₀.symm))
    rcases eq_or_lt_of_le (DimensionOne.moveStage_mem w.2).1 with hb | hb
    · simp only [moveSlots, ← hb, sub_zero, one_smul, zero_smul, add_zero] at e
      have hx := DimensionOne.shiftCoords_injective _ _ (Patches.padCoords_injective (by omega) e)
      refine h.inj_place w.1 u u' hu (funext fun i ↦ ?_)
      rcases eq_or_ne (i : ℕ) 0 with hi | hi
      · obtain ⟨i, hi'⟩ := i
        simp only at hi
        subst hi
        simpa [wallHead, headCoord, hi'] using h₀
      · simpa [dropFirst_apply, hi] using congrFun hx i
    · refine eq_of_wallHead_wallMark hw hl h h₀ (funext fun r ↦ ?_)
      have h' := congrFun e (⟨2 * r, by omega⟩ :
        Fin (2 * A.size + 2 + 2 * (j + 1 + 1 + 1) + 1))
      simp only [DimensionOne.shiftStage_eq_one hb, moveSlots_even] at h'
      exact mul_left_cancel₀ hb.ne' h'
  · obtain ⟨u, s, w⟩ := q
    have hg := hG.hasFDerivAt (q := (u, s, w)) trivial
    have hd := h.smooth_place.hasFDerivAt (q := (u, s)) trivial
    have h₀ : fibreDeriv (wallHead A) (u, s) v = 0 := by
      have e₁ := ((headCoord _).hasFDerivAt.comp u hg).unique
        (((headCoord A.size).hasFDerivAt.comp u hd).congr_of_eventuallyEq
          (Eventually.of_forall fun x ↦ hhead (x, s, w)))
      exact (DFunLike.congr_fun ((headCoord A.size).hasFDerivAt.comp u hd).fderiv v).trans
        ((DFunLike.congr_fun e₁ v).symm.trans ((congrArg (headCoord _) e).trans (map_zero _)))
    rcases eq_or_lt_of_le (DimensionOne.moveStage_mem w).1 with hb | hb
    · let L : (Fin A.size → ℝ) →L[ℝ] Fin (2 * A.size + 2 + 2 * (j + 1 + 1 + 1) + 1) → ℝ :=
        ((Patches.padCoords (2 * A.size + 3) _).comp
          ((1 - shiftStage w) • keepCoords A.size + shiftStage w • oddCoords A.size)).comp
            (dropFirst A.size) +
          (ContinuousLinearMap.single ℝ
            (fun _ : Fin (2 * A.size + 2 + 2 * (j + 1 + 1 + 1) + 1) ↦ ℝ) 0).comp
              (headCoord A.size)
      have hL : HasFDerivAt (fun x ↦ markingPositions A h.lineCoords (x, s, w))
          (L.comp (fibreDeriv A.place (u, s))) u :=
        (L.hasFDerivAt.comp u hd).congr_of_eventuallyEq (.of_forall fun x ↦ by
          simp [markingPositions, moveSlots, shiftCoords, ← hb, L,
            wallHead])
      have e' := (DFunLike.congr_fun (hL.unique hg) v).trans e
      have hh : headCoord A.size (fibreDeriv A.place (u, s) v) = 0 :=
        (DFunLike.congr_fun ((headCoord A.size).hasFDerivAt.comp u hd).fderiv v).symm.trans h₀
      have hx : dropFirst A.size (fibreDeriv A.place (u, s) v) = 0 :=
        DimensionOne.shiftCoords_injective _ (shiftStage w) (Patches.padCoords_injective
          (show 2 * A.size + 3 ≤ 2 * A.size + 2 + 2 * (j + 1 + 1 + 1) + 1 by omega)
          (by simpa [shiftCoords, L, hh] using e'))
      refine h.imm_place (u, s) v hv (funext fun i ↦ ?_)
      rcases eq_or_ne (i : ℕ) 0 with hi | hi
      · obtain ⟨i, hi'⟩ := i
        simp only at hi
        subst hi
        simpa [headCoord, hi'] using hh
      · simpa [dropFirst_apply, hi] using congrFun hx i
    · refine eq_zero_of_wallHead_wallMark hw hl h h₀ (funext fun r ↦ ?_)
      let π : (Fin (2 * A.size + 2 + 2 * (j + 1 + 1 + 1) + 1) → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj ⟨2 * r, by omega⟩
      have hne : ∀ x, π (markingPositions A h.lineCoords (x, s, w)) =
          moveStage w * wallMark (h.lineCoords s x) r +
            (if (r : ℕ) = 0 then wallHead A (x, s) else 0) := fun x ↦ by
        change markingPositions A h.lineCoords (x, s, w) ⟨2 * r, _⟩ = _
        rw [markingPositions, Pi.add_apply, DimensionOne.shiftStage_eq_one hb, moveSlots_even,
          Pi.single_apply]
        simp only [Fin.ext_iff, Fin.val_zero, Nat.mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
      rcases eq_or_ne (r : ℕ) 0 with hr | hr
      · obtain rfl : r = 0 := Fin.ext hr
        have hz : ∀ᶠ x in 𝓝 (h.lineCoords s u), wallMark x (0 : Fin (j + 1 + 1 + 1)) = (0 : ℝ) :=
          Eventually.of_forall fun x ↦ wallMark_zero x
        have := (hasFDerivAt_pi'.1 ((contDiff_wallMark (n := j + 1)).differentiable (by simp)
          (h.lineCoords s u)).hasFDerivAt 0).unique
            ((hasFDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hz)
        exact DFunLike.congr_fun this (h.lineCoords s v)
      · simp only [hr, if_false, add_zero] at hne
        have h₁ : HasFDerivAt (fun x ↦ moveStage w * wallMark (h.lineCoords s x) r)
            (moveStage w • (((ContinuousLinearMap.proj r).comp
              (fderiv ℝ wallMark (h.lineCoords s u))).comp (h.lineCoords s))) u :=
          ((hasFDerivAt_pi'.1 ((contDiff_wallMark (n := j + 1)).differentiable (by simp)
            (h.lineCoords s u)).hasFDerivAt r).comp u (h.lineCoords s).hasFDerivAt).const_mul _
        have h₃ := DFunLike.congr_fun (((π.hasFDerivAt.comp u hg).congr_of_eventuallyEq
          (.of_forall fun x ↦ (hne x).symm)).unique h₁) v
        simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          ContinuousLinearMap.proj_apply, e, map_zero, Pi.zero_apply] at h₃ ⊢
        exact (mul_eq_zero.1 h₃.symm).resolve_left hb.ne'

/-- **The move to the first slots is by models of births across the wall.** -/
theorem IsWallAxis.packing :
    IsWallAxis p (wallPacking A h.lineCoords) ∧ IsAxisBirth p Q (wallPacking A h.lineCoords) := by
  have hz : ∀ (t : ℝ) (x : Fin (j + 1 + 1 + 1) → ℝ), x 0 = 0 →
      (zoomPosition (j + 2) t x : Fin (2 * (j + 2) + 1 + 1) → ℝ) 0 = 0 := fun t x hx ↦ by
    simp [zoomPosition, CobordismGeneral.Sites.evenCoords, Patches.padCoords, hx]
  have hG : IsSmoothAlongFibres (packingPositions A h.lineCoords) univ := by
    have hL : Continuous fun b : P × I ↦ zoomPosition (j + 2) (b.2 : ℝ) := by
      unfold zoomPosition
      fun_prop
    have h₁ : IsSmoothAlongFibres (fun q : Coord (j + 2) × P × I ↦
        zoomPosition (j + 2) (q.2.2 : ℝ) (wallMark (h.lineCoords q.2.1 q.1))) univ :=
      ((isSmoothAlongFibres_wallMark h (R := P × I) ⟨Prod.fst, continuous_fst⟩).prodMk
        (IsSmoothAlongFibres.of_contDiff_param
          (g := fun z : Coord (j + 2) ×
            ((Fin (j + 2 + 1) → ℝ) →L[ℝ] (Fin (2 * (j + 2 + 1)) → ℝ)) ↦ z.2)
          contDiff_snd (φ := fun b : P × I ↦ zoomPosition (j + 2) (b.2 : ℝ)) hL univ)).comp_contDiff
        (g := fun z : (Fin (j + 2 + 1) → ℝ) ×
          ((Fin (j + 2 + 1) → ℝ) →L[ℝ] (Fin (2 * (j + 2 + 1)) → ℝ)) ↦ z.2 z.1)
        (contDiff_snd.clm_apply contDiff_fst) isOpen_univ
    exact (h₁.add ((((isSmoothAlongFibres_wallHead h.smooth_place).pullback
      (continuous_fst : Continuous fun z : P × I ↦ z.1)).mono fun _ _ ↦ trivial).comp_left
        (ContinuousLinearMap.single ℝ (fun _ : Fin (2 * (j + 2) + 1 + 1) ↦ ℝ) 0))).congr isOpen_univ
      fun _ _ ↦ rfl
  have hhead : ∀ q : Coord (j + 2) × P × I,
      headCoord _ (packingPositions A h.lineCoords q) = wallHead A (q.1, q.2.1) :=
    fun q ↦ headCoord_add_single (hz _ _ (wallMark_zero _)) _
  refine ⟨hw.withPlace hl h ⟨Prod.fst, continuous_fst⟩ hG hhead fun u r ↦ ?_,
    (h.comap (⟨Prod.fst, continuous_fst⟩ : C(P × I, P))).withPlace hG (fun w u u' _ e ↦ ?_)
      fun q v _ e ↦ ?_⟩
  · have e : (fun t : ℝ ↦ tailCoords _ (packingPositions A h.lineCoords
        (u + t • wallVector A (0, r.1), r))) = fun _ ↦
      tailCoords _ (zoomPosition (j + 2) (r.2 : ℝ) (wallMark (h.lineCoords r.1 u))) :=
      funext fun t ↦ by
        simp only [packingPositions]
        rw [tailCoords_add_single, wallMark_lineCoords_add h r.1 u t]
        rfl
    simp only [ContinuousMap.coe_mk]
    rw [e]
    exact hasDerivAt_const _ _
  · have h₀ := congrArg (headCoord _) e
    rw [show headCoord _ (packingPositions A h.lineCoords (u, w)) = _ from hhead (u, w),
      show headCoord _ (packingPositions A h.lineCoords (u', w)) = _ from
        hhead (u', w)] at h₀
    replace e := (add_left_injective _) (e.trans (congrArg (fun c ↦ _ + Pi.single 0 c) h₀.symm))
    exact eq_of_wallHead_wallMark hw hl h h₀ (injective_zoomPosition _ _ e)
  · obtain ⟨u, s, w⟩ := q
    have hg := hG.hasFDerivAt (q := (u, s, w)) trivial
    have hd : HasFDerivAt (fun x ↦ wallHead A (x, s)) (fibreDeriv (wallHead A) (u, s)) u :=
      (isSmoothAlongFibres_wallHead h.smooth_place).hasFDerivAt (q := (u, s)) trivial
    have h₀ : fibreDeriv (wallHead A) (u, s) v = 0 :=
      (DFunLike.congr_fun (((headCoord _).hasFDerivAt.comp u hg).unique
        (hd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ hhead (x, s, w)))) v).symm.trans
          ((congrArg (headCoord _) e).trans (map_zero _))
    have hm : HasFDerivAt (fun x ↦ zoomPosition (j + 2) (w : ℝ) (wallMark (h.lineCoords s x)) +
        Pi.single 0 (wallHead A (x, s)))
      (((zoomPosition (j + 2) (w : ℝ)).comp ((fderiv ℝ wallMark (h.lineCoords s u)).comp
        (h.lineCoords s))) + (ContinuousLinearMap.single ℝ
          (fun _ : Fin (2 * (j + 2) + 1 + 1) ↦ ℝ) 0).comp (fibreDeriv (wallHead A) (u, s))) u :=
      ((zoomPosition (j + 2) (w : ℝ)).hasFDerivAt.comp u
        ((((contDiff_wallMark (n := j + 1)).differentiable (by simp)
          (h.lineCoords s u)).hasFDerivAt).comp u (h.lineCoords s).hasFDerivAt)).add
        ((ContinuousLinearMap.single ℝ
          (fun _ : Fin (2 * (j + 2) + 1 + 1) ↦ ℝ) 0).hasFDerivAt.comp u hd)
    have h₁ := (DFunLike.congr_fun (hm.unique hg) v).trans e
    refine eq_zero_of_wallHead_wallMark hw hl h h₀
      (injective_zoomPosition (j + 2) (w : ℝ) (Eq.trans ?_ (map_zero _).symm))
    simpa [h₀] using h₁

/-- **The model at the marks is a model of a birth across the wall.** -/
theorem IsWallAxis.marked : IsAxisBirth p Q (wallMarked A h.lineCoords) := by
  have hm := isSmoothAlongFibres_wallMark h (ContinuousMap.id P)
  have hd := isSmoothAlongFibres_wallHead h.smooth_place
  have hG : IsSmoothAlongFibres (fun q : Coord (j + 2) × P ↦
      wallMark (h.lineCoords q.2 q.1) +
        (Pi.single 0 (wallHead A q) : Fin (j + 1 + 1 + 1) → ℝ)) univ :=
    (hm.add (hd.comp_left (ContinuousLinearMap.single ℝ
      (fun _ : Fin (j + 1 + 1 + 1) ↦ ℝ) 0))).congr isOpen_univ fun _ _ ↦ rfl
  refine h.withPlace hG (fun s u u' _ e ↦ ?_) fun q v _ e ↦ ?_
  · simp only [markedPositions] at e
    have h₀ := congrArg (headCoord (j + 1 + 1 + 1)) e
    rw [headCoord_add_single (wallMark_zero _), headCoord_add_single (wallMark_zero _)] at h₀
    exact eq_of_wallHead_wallMark hw hl h h₀
      ((add_left_injective _) (e.trans (congrArg (fun c ↦ _ + Pi.single 0 c) h₀.symm)))
  · obtain ⟨u, s⟩ := q
    have hg := hG.hasFDerivAt (q := (u, s)) trivial
    have hd' : HasFDerivAt (fun x ↦ wallHead A (x, s)) (fibreDeriv (wallHead A) (u, s)) u :=
      hd.hasFDerivAt (q := (u, s)) trivial
    have h₀ : fibreDeriv (wallHead A) (u, s) v = 0 :=
      (DFunLike.congr_fun (((headCoord (j + 1 + 1 + 1)).hasFDerivAt.comp u hg).unique
        (hd'.congr_of_eventuallyEq (Eventually.of_forall fun x ↦
          headCoord_add_single (wallMark_zero _) _))) v).symm.trans
          ((congrArg (headCoord _) e).trans (map_zero _))
    have h₁ := (DFunLike.congr_fun ((((((contDiff_wallMark (n := j + 1)).differentiable (by simp)
      (h.lineCoords s u)).hasFDerivAt).comp u (h.lineCoords s).hasFDerivAt).add
        ((ContinuousLinearMap.single ℝ (fun _ : Fin (j + 1 + 1 + 1) ↦ ℝ) 0).hasFDerivAt.comp u
          hd')).unique hg) v).trans e
    exact eq_zero_of_wallHead_wallMark hw hl h h₀ (by simpa [h₀] using h₁)

end CobordismProgram.Transfer
