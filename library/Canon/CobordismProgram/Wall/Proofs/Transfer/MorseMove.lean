import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseZoomStart
import Canon.CobordismProgram.Wall.Proofs.Transfer.CentreCoords
import Canon.CobordismProgram.Wall.Proofs.Transfer.WallPositions

/-!
# A squeezed family moving to standard positions inside a collar

Let a family with a Morse centre on the wall of a collar be cut to intervals about the centres.
Its positions other than the first move to the marks of the coordinates on the wall, with the
first position, the times, frames and labels fixed.  Every stage has a standard collar.

## Main definitions

* `CobordismProgram.Transfer.dropFirst`: a position with its first slot put to zero.
* `CobordismProgram.Transfer.moveSlots`, `wallMove`: the moving patches.

## Main results

* `CobordismProgram.Transfer.inclLinear_wallPosition`: a point with a collared position.
* `CobordismProgram.Transfer.isWallPositions_wallMove`, `isCollarPatches_wallMove`.
* `CobordismProgram.Transfer.point_wallMove`, `point_wallMove_zero`, `point_wallMove_one`.
-/

open Set Filter Function Canon Canon.Bordism CobordismLow
open CobordismLow.DimensionOne (shiftCoords keepCoords oddCoords shiftStage moveStage)
open CobordismLow.Patches (padCoords)
open CobordismGeneral (labelType)
open CobordismGeneral.Sites (evenCoords evenCoords_apply inclLinear_fst coordinateFrame)
open CobordismGeneral.Generation (Coord IsZoomCut squeezedDomain squeezedPatches squeezedMove
  squeezedTag pointBound pointMap coordDomain coordPoint inclLinear_projLinear_pointBound)
open CobordismProgram.Collar (wallCoords collarShear IsCollarPatches)
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Transfer

/-- A point with a collared position is the point with `g` moved along the first position. -/
theorem inclLinear_wallPosition {n K : ℕ} {P : Type*} (lam : P → ℝ)
    (g : Coord (n + 1) × P → Fin (K + 1) → ℝ) (q : Coord (n + 1) × P) (t : Coord (n + 1)) :
    inclLinear (n + 1) (K + 1) (wallPosition lam g q, t) =
      inclLinear (n + 1) (K + 1) (g q, t) + (Pi.single 0 (lam q.2 * q.1 (Fin.last n)), 0) := by
  refine Prod.ext (funext fun j ↦ ?_) (add_zero _).symm
  simp only [Prod.fst_add, Pi.add_apply, inclLinear_fst]
  split_ifs with hj
  · rcases eq_or_ne j 0 with rfl | hj0
    · simp [wallPosition]
    · have hj' : (⟨j, hj⟩ : Fin (K + 1)) ≠ 0 := fun e ↦ hj0 (congrArg Fin.val e)
      simp [wallPosition, hj', hj0]
  · simp [show j ≠ 0 by omega]

/-- A position with its first slot put to zero. -/
def dropFirst (N : ℕ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun j ↦ if (j : ℕ) = 0 then 0 else ContinuousLinearMap.proj j

/-- Its slots. -/
theorem dropFirst_apply {N : ℕ} (x : Fin N → ℝ) (j : Fin N) :
    dropFirst N x j = if (j : ℕ) = 0 then 0 else x j := by
  rw [dropFirst, ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

/-- A position part of the way from odd slots to a mark in the even ones. -/
def moveSlots (n N : ℕ) (z : (Fin N → ℝ) × Coord (n + 1) × ℝ × ℝ) :
    Fin (2 * N + 2 + 2 * (n + 1 + 1) + 1) → ℝ :=
  (1 - z.2.2.2) • padCoords (2 * N + 3) _ (shiftCoords N z.2.2.1 (dropFirst N z.1)) +
    z.2.2.2 • evenCoords (n + 1) _ (wallMark z.2.1)

variable {n m : ℕ}

/-- Its first slot is free. -/
theorem moveSlots_zero {N : ℕ} (z : (Fin N → ℝ) × Coord (n + 1) × ℝ × ℝ) :
    moveSlots n N z 0 = 0 := by
  have h0 : padCoords (2 * N + 3) (2 * N + 2 + 2 * (n + 1 + 1) + 1)
      (shiftCoords N z.2.2.1 (dropFirst N z.1)) 0 = 0 := by
    rw [Patches.padCoords_apply_of_lt _ _ (show ((0 : Fin _) : ℕ) < 2 * N + 3 by simp)]
    by_cases h : 0 < N <;> simp [shiftCoords, keepCoords, oddCoords, dropFirst_apply, h]
  simp [moveSlots, h0, evenCoords, wallMark_zero]

/-- It is smooth in all its arguments. -/
theorem contDiff_moveSlots (n N : ℕ) : ContDiff ℝ ∞ (moveSlots n N) := by
  have h := contDiff_wallMark (n := n)
  unfold moveSlots shiftCoords
  fun_prop

/-- After the shift the even slots hold the mark. -/
theorem moveSlots_even {N : ℕ} (x : Fin N → ℝ) (u : Coord (n + 1)) (b : ℝ) (r : Fin (n + 1 + 1)) :
    moveSlots n N (x, u, 1, b) ⟨2 * r, by omega⟩ = b * wallMark u r := by
  simp only [moveSlots, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [evenCoords_apply]
  by_cases h : 2 * (r : ℕ) < 2 * N + 3
  · rw [Patches.padCoords_apply_of_lt _ _ (show ((⟨2 * r, _⟩ : Fin _) : ℕ) < _ from h)]
    simp [shiftCoords, oddCoords]
  · rw [Patches.padCoords_apply_of_le _ _ (show 2 * N + 3 ≤ _ from not_lt.1 h)]
    simp

variable {k : ℕ} {k₀ : Fin (n + 1) → ℕ} {a : SimplexCategory}
  (σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a)
  (c : Canon.TopologicalSimplex a.len → Bordism.Ambient (n + 1))
  (ρ : Canon.TopologicalSimplex a.len → ℝ)
  (D : MovingGrid (Canon.TopologicalSimplex a.len) k₀) (β : Fin m)

/-- The positions of the move other than the first. -/
def movePositions (_ : Fin 1)
    (q : Coord (n + 1) × (Canon.TopologicalSimplex a.len × unitInterval)) :
    Fin (2 * pointBound σ + 2 + 2 * (n + 1 + 1) + 1) → ℝ :=
  moveSlots n (pointBound σ)
    ((pointMap σ c (q.1, q.2.1)).1, q.1, shiftStage q.2.2, moveStage q.2.2)

/-- **The moving patches in the collar.** -/
abbrev wallMove : Patches (Canon.TopologicalSimplex a.len × unitInterval) (n + 1) m :=
  wallPatches (squeezedMove σ c ρ D β) (fun p ↦ collarScale σ c p.1) (movePositions σ c)

/-- Its points. -/
theorem point_wallMove (i : Fin 1)
    (q : Coord (n + 1) × (Canon.TopologicalSimplex a.len × unitInterval)) :
    (wallMove σ c ρ D β).point i q =
      inclLinear (n + 1) _ (movePositions σ c i q, (pointMap σ c (q.1, q.2.1)).2) +
        (Pi.single 0 (collarScale σ c q.2.1 * q.1 (Fin.last n)), 0) :=
  inclLinear_wallPosition _ _ q _

variable {σ c ρ D β} (h : IsWallCentre σ c k)
  {τ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a}
  (hτ : IsZoomCut σ c ρ D β τ)
include h

omit D β in
/-- The first position of a point over a vector, in its coordinates. -/
theorem IsWallCentre.pointMap_fst_zero {q : Coord (n + 1) × Canon.TopologicalSimplex a.len}
    (hq : q ∈ coordDomain σ c) :
    (pointMap σ c q).1 ⟨0, h.zero_lt_pointBound⟩ = collarScale σ c q.2 * q.1 (Fin.last n) := by
  rw [← h.fst_coordPoint hq]
  rfl

include hτ

/-- **The positions of the move are positions across the wall.** -/
theorem isWallPositions_wallMove (hρ : Continuous ρ) :
    IsWallPositions (squeezedMove σ c ρ D β) (fun p ↦ collarScale σ c p.1)
      (movePositions σ c) := by
  have hσ := h.isPatchedAround
  obtain ⟨hA, hA₀⟩ := hτ.isPlaced_squeezedMove hσ hρ
  have hdom : ∀ q ∈ (squeezedMove σ c ρ D β).dom (0 : Fin 1),
      (q.1, q.2.1) ∈ coordDomain σ c := fun q hq ↦ hq.1
  have hxd : IsSmoothAlongFibres (fun q : Coord (n + 1) ×
      (Canon.TopologicalSimplex a.len × unitInterval) ↦ pointMap σ c (q.1, q.2.1))
      {q | (q.1, q.2.1) ∈ coordDomain σ c} :=
    (hσ.isSmoothAlongFibres_coordPoint.pullback (g := Prod.fst) continuous_fst).mono fun _ hq ↦ hq
  have hst : Continuous fun w : Canon.TopologicalSimplex a.len × unitInterval ↦
      (shiftStage w.2, moveStage w.2) := by
    unfold shiftStage moveStage
    fun_prop
  have hopen : IsOpen {q : Coord (n + 1) × (Canon.TopologicalSimplex a.len × unitInterval) |
      (q.1, q.2.1) ∈ coordDomain σ c} :=
    hσ.isOpen_coordDomain.preimage (by fun_prop)
  have hsm : IsSmoothAlongFibres (movePositions σ c (0 : Fin 1))
      {q | (q.1, q.2.1) ∈ coordDomain σ c} := by
    have h₃ : IsSmoothAlongFibres
        (fun q : Coord (n + 1) × (Canon.TopologicalSimplex a.len × unitInterval) ↦
          (q.1, (shiftStage q.2.2, moveStage q.2.2)))
        {q | (q.1, q.2.1) ∈ coordDomain σ c} :=
      IsSmoothAlongFibres.of_contDiff_param (g := fun x : Coord (n + 1) × ℝ × ℝ ↦ x) contDiff_id
        (φ := fun w : Canon.TopologicalSimplex a.len × unitInterval ↦
          (shiftStage w.2, moveStage w.2)) hst _
    change IsSmoothAlongFibres (fun q : Coord (n + 1) ×
      (Canon.TopologicalSimplex a.len × unitInterval) ↦ moveSlots n (pointBound σ)
        ((pointMap σ c (q.1, q.2.1)).1, q.1, shiftStage q.2.2, moveStage q.2.2)) _
    exact IsSmoothAlongFibres.comp_contDiff (contDiff_moveSlots n (pointBound σ))
      ((hxd.comp_left (ContinuousLinearMap.fst ℝ (Fin (pointBound σ) → ℝ) (Coord (n + 1)))).prodMk
        h₃) hopen
  refine
    { pos := fun p ↦ h.collarScale_pos p.1
      continuous := h.continuous_collarScale.comp continuous_fst
      apply_zero := fun i q _ ↦ moveSlots_zero _
      smooth := fun i ↦ Subsingleton.elim (α := Fin 1) 0 i ▸ hsm.mono fun q hq ↦ hdom q hq
      bounded := fun i ↦ ?_
      bounded_last := fun i ↦ ?_
      inj := ?_
      immersive := fun i q hq v hv hN _ ↦ ?_ }
  · obtain ⟨C, hC⟩ := (hA₀.bounded (0 : Fin 1)).exists_norm_le
    refine (((isCompact_closedBall (0 : Fin (pointBound σ) → ℝ) C).prod
      ((isCompact_closedBall (0 : Fin (n + 1 + 1) → ℝ) ((0 : ℕ) + Real.pi)).prod
        ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
          (isCompact_Icc (a := (0 : ℝ)) (b := 1))))).image
      (f := fun z : (Fin (pointBound σ) → ℝ) × (Fin (n + 1 + 1) → ℝ) × ℝ × ℝ ↦
        (1 - z.2.2.2) • padCoords (2 * pointBound σ + 3)
          (2 * pointBound σ + 2 + 2 * (n + 1 + 1) + 1)
          (shiftCoords (pointBound σ) z.2.2.1 (dropFirst (pointBound σ) z.1)) +
          z.2.2.2 • evenCoords (n + 1) _ z.2.1)
      (by unfold shiftCoords; fun_prop)).isBounded.subset ?_
    rintro _ ⟨⟨u, p, w⟩, hq, rfl⟩
    refine ⟨((pointMap σ c (u, p)).1, wallMark u, shiftStage w, moveStage w), ⟨?_, ?_, ?_, ?_⟩,
      rfl⟩
    · exact mem_closedBall_zero_iff.2 (hC _ ⟨(u, p), hq, rfl⟩)
    · exact mem_closedBall_zero_iff.2 (Patches.norm_markPoint_le _ _)
    · exact ⟨le_min (mul_nonneg zero_le_two w.2.1) zero_le_one, min_le_right _ _⟩
    · exact DimensionOne.moveStage_mem w
  · obtain ⟨C, hC⟩ := (hA₀.bounded (0 : Fin 1)).exists_norm_le
    refine ⟨C, fun q hq ↦ ?_⟩
    rw [← h.pointMap_fst_zero (q := (q.1, q.2.1)) hq.1, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans (hC _ ⟨(q.1, q.2.1), hq, rfl⟩)
  · rintro ⟨p, w⟩ i i' u u' hu hu' e hN et
    refine ⟨Subsingleton.elim (α := Fin 1) i i', ?_⟩
    rcases eq_or_lt_of_le (DimensionOne.moveStage_mem w).1 with hb | hb
    · have h' := e
      simp only [movePositions, moveSlots, ← hb, sub_zero, one_smul, zero_smul, add_zero] at h'
      have hx := DimensionOne.shiftCoords_injective _ _
        (Patches.padCoords_injective (by omega) h')
      refine (hA₀.inj (i := (0 : Fin 1)) (i' := (0 : Fin 1)) hu hu'
        (Prod.ext (funext fun j ↦ ?_) et)).2
      revert j
      suffices ∀ j : Fin (pointBound σ),
          (pointMap σ c (u, p)).1 j = (pointMap σ c (u', p)).1 j from this
      intro j
      rcases eq_or_ne (j : ℕ) 0 with hj | hj
      · obtain rfl : j = ⟨0, h.zero_lt_pointBound⟩ := Fin.ext hj
        rw [h.pointMap_fst_zero (q := (u, p)) hu.1, h.pointMap_fst_zero (q := (u', p)) hu'.1]
        exact congrArg (collarScale σ c p * ·) hN
      · have := congrFun hx j
        simp only [dropFirst_apply, if_neg hj] at this
        exact this
    · refine eq_of_wallMark_eq (funext fun r ↦ ?_) hN
      have h' := congrFun e (⟨2 * r, by omega⟩ :
        Fin (2 * pointBound σ + 2 + 2 * (n + 1 + 1) + 1))
      simp only [movePositions, DimensionOne.shiftStage_eq_one hb, moveSlots_even] at h'
      exact mul_left_cancel₀ hb.ne' h'
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨u, p, w⟩ := q
    have hd := hσ.isSmoothAlongFibres_coordPoint.hasFDerivAt (q := (u, p)) (hdom _ hq)
    have hg := hsm.hasFDerivAt (q := (u, p, w)) (hdom _ hq)
    rcases eq_or_lt_of_le (DimensionOne.moveStage_mem w).1 with hb | hb
    · let L : (Fin (pointBound σ) → ℝ) × Coord (n + 1) →L[ℝ]
          Fin (2 * pointBound σ + 2 + 2 * (n + 1 + 1) + 1) → ℝ :=
        (((padCoords (2 * pointBound σ + 3) _).comp
          ((1 - shiftStage w) • keepCoords (pointBound σ) +
            shiftStage w • oddCoords (pointBound σ))).comp (dropFirst (pointBound σ))).comp
          (ContinuousLinearMap.fst ℝ _ _)
      have hL : HasFDerivAt (fun x ↦ movePositions σ c (0 : Fin 1) (x, p, w))
          (L.comp (fibreDeriv (pointMap σ c) (u, p))) u :=
        (L.hasFDerivAt.comp u hd).congr_of_eventuallyEq (.of_forall fun x ↦ by
          simp [movePositions, moveSlots, shiftCoords, ← hb, L, pointMap])
      have e := (DFunLike.congr_fun (hL.unique hg) v).trans hv
      have hx : dropFirst (pointBound σ) (fibreDeriv (pointMap σ c) (u, p) v).1 = 0 :=
        DimensionOne.shiftCoords_injective _ (shiftStage w)
          (Patches.padCoords_injective
            (show 2 * pointBound σ + 3 ≤ 2 * pointBound σ + 2 + 2 * (n + 1 + 1) + 1 by omega)
            (by simpa [shiftCoords, L] using e))
      have h0 : (fibreDeriv (pointMap σ c) (u, p) v).1 ⟨0, h.zero_lt_pointBound⟩ = 0 := by
        have := h.fst_fibreDeriv_pointMap (q := (u, p)) (hdom _ hq) v
        rw [inclLinear_fst, dif_pos h.zero_lt_pointBound, hN, mul_zero] at this
        exact this
      have ht : (fibreDeriv (pointMap σ c) (u, p) v).2 = 0 := by
        have := CobordismGeneral.Sites.deriv_moved_snd
          (F := fun _ q ↦ coordinateFrame σ (pointMap σ c) (q.1, q.2.1)) hA₀ (i := (0 : Fin 1))
          (q := (u, p, w)) hq v
        exact this.symm.trans ‹_›
      obtain ⟨W, hW⟩ := hσ.exists_isPatchOf_pointMap
      refine (injective_iff_map_eq_zero _).1 (hW.injective_fibreDeriv (u, p) (hdom _ hq)) v
        (Prod.ext (funext fun j ↦ ?_) ht)
      rcases eq_or_ne (j : ℕ) 0 with hj | hj
      · obtain rfl : j = ⟨0, h.zero_lt_pointBound⟩ := Fin.ext hj
        exact h0
      · simpa [dropFirst_apply, hj] using congrFun hx j
    · refine eq_zero_of_fderiv_wallMark (u := u) (funext fun r ↦ ?_) hN
      have h₁ : HasFDerivAt (fun x ↦ moveStage w * wallMark x r)
          (moveStage w • ((ContinuousLinearMap.proj r).comp (fderiv ℝ wallMark u))) u :=
        (hasFDerivAt_pi'.1 ((contDiff_wallMark (n := n)).differentiable (by simp) u).hasFDerivAt
          r).const_mul _
      have h₂ := hasFDerivAt_pi'.1 hg
        (⟨2 * r, by omega⟩ : Fin (2 * pointBound σ + 2 + 2 * (n + 1 + 1) + 1))
      have h₃ := (h₂.congr_of_eventuallyEq (.of_forall fun x ↦ by
        show moveStage w * wallMark x r = movePositions σ c (0 : Fin 1) (x, p, w) _
        rw [movePositions, DimensionOne.shiftStage_eq_one hb, moveSlots_even])).unique h₁
      have e := DFunLike.congr_fun h₃ v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hv, Pi.zero_apply] at e
      exact (mul_eq_zero.1 e.symm).resolve_left hb.ne'

/-- **All stages of the move have a standard collar.** -/
theorem isCollarPatches_wallMove (hρ : Continuous ρ) :
    IsCollarPatches (wallMove σ c ρ D β) fun p ↦ collarScale σ c p.1 := by
  have hσ := h.isPatchedAround
  refine (isWallPositions_wallMove h hτ hρ).isCollarPatches
    (hτ.isPlaced_squeezedMove hσ hρ).1 (fun i q hq h0 ↦ ?_)
    (fun i q hq h0 j ↦ h.coordinateFrame_tangent (q := (q.1, q.2.1)) hq.1 h0 j)
    fun i q hq h0 ↦ h.coordinateFrame_normal (q := (q.1, q.2.1)) hq.1 h0
  have hπ : Continuous fun q : Coord (n + 1) × (Canon.TopologicalSimplex a.len × unitInterval) ↦
      ((q.1, q.2.1) : Coord (n + 1) × Canon.TopologicalSimplex a.len) := by fun_prop
  filter_upwards [(hπ.tendsto q).eventually ((h.eventually_collarShear (q := (q.1, q.2.1)) hq.1
    h0).and (hσ.isOpen_coordDomain.mem_nhds hq.1))] with ⟨u, p, w⟩ ⟨⟨hWd, he⟩, hd⟩
  have hW : wallMark (wallCoords u) = wallMark u := wallMark_wallCoords u
  refine ⟨?_, ?_⟩
  · have hx : dropFirst (pointBound σ) (pointMap σ c (u, p)).1 =
        dropFirst (pointBound σ) (pointMap σ c (wallCoords u, p)).1 := funext fun j ↦ by
      simp only [dropFirst_apply]
      split_ifs with hj
      · rfl
      · have := congrFun (congrArg Prod.fst he) (j : ℕ)
        simp only [collarShear, ne_eq, hj, not_false_eq_true, Function.update_of_ne] at this
        exact this
    simp only [movePositions, moveSlots, hx, hW]
  · have := congrArg Prod.snd he
    simp only [collarShear, h.fst_coordPoint (q := (u, p)) hd] at this
    exact this

omit hτ

/-- **The move starts at the points over vectors.** -/
theorem point_wallMove_zero (i : Fin 1) {u : Coord (n + 1)} {p : Canon.TopologicalSimplex a.len}
    (hu : (u, p) ∈ coordDomain σ c) :
    (wallMove σ c ρ D β).point i (u, p, 0) = coordPoint σ c (u, p) := by
  obtain ⟨h₁, h₂, -⟩ := DimensionOne.stage_zero_one
  have hback := inclLinear_projLinear_pointBound (h.isPatchedAround.coordPoint_spec hu).1
  rw [point_wallMove]
  refine Prod.ext (funext fun j ↦ ?_) ?_
  · simp only [Prod.fst_add, Pi.add_apply, inclLinear_fst]
    rcases eq_or_ne j 0 with rfl | hj
    · simp [movePositions, moveSlots_zero, h.fst_coordPoint hu]
    · have hzero : pointBound σ ≤ j → (coordPoint σ c (u, p)).1 j = 0 := fun hle ↦
        CobordismGeneral.Generation.apply_eq_zero_of_le σ
          (h.isPatchedAround.coordPoint_spec hu).1 hle
      simp only [Pi.single_eq_of_ne hj, add_zero]
      split_ifs with hjK
      · by_cases hjN : j < 2 * pointBound σ + 3
        · simp only [movePositions, moveSlots, h₁, h₂, sub_zero, one_smul, zero_smul, add_zero,
            Patches.padCoords_apply_of_lt _ (⟨j, hjK⟩ : Fin _) hjN]
          by_cases hjb : j < pointBound σ
          · simp [shiftCoords, keepCoords, oddCoords, hjb, dropFirst_apply, hj, pointMap,
              projLinear]
          · simp [shiftCoords, keepCoords, hjb, hzero (not_lt.1 hjb)]
        · simp only [movePositions, moveSlots, h₁, h₂, sub_zero, one_smul, zero_smul, add_zero]
          rw [Patches.padCoords_apply_of_le _ _ (show 2 * pointBound σ + 3 ≤ _ from not_lt.1 hjN),
            hzero (by omega)]
      · rw [hzero (by omega)]
  · simp only [Prod.snd_add, add_zero]
    rfl

omit h in
/-- **It ends at the marks of the coordinates on the wall.** -/
theorem point_wallMove_one (i : Fin 1) (u : Coord (n + 1)) (p : Canon.TopologicalSimplex a.len) :
    (wallMove σ c ρ D β).point i (u, p, 1) =
      inclLinear (n + 1) (2 * (n + 1 + 1)) (evenCoords (n + 1) _ (wallMark u),
        (pointMap σ c (u, p)).2) +
          (Pi.single 0 (collarScale σ c p * u (Fin.last n)), 0) := by
  obtain ⟨-, -, h₃⟩ := DimensionOne.stage_zero_one
  rw [point_wallMove]
  refine congrArg (· + _) (Prod.ext (funext fun j ↦ ?_) rfl)
  simp only [inclLinear_fst, movePositions, moveSlots, h₃, sub_self, zero_smul, one_smul, zero_add]
  split_ifs with h₁ h₂ h₂
  · simp [evenCoords]
  · simp [evenCoords, show ¬ (j % 2 = 0 ∧ j / 2 ≤ n + 1) by omega]
  · omega
  · rfl

end CobordismProgram.Transfer
