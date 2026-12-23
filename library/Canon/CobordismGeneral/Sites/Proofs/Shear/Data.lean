import Canon.CobordismGeneral.Generation.Proofs.Classes.Basic
import Canon.CobordismGeneral.Generation.Proofs.Classes.CriticalOpen
import Canon.CobordismGeneral.Sites.Proofs.Shear.Move

/-!
# The data at the critical points of a sheared member

A move of the lower times by shears keeps the last time.  So a frame chart of the moved member at
a critical point comes from one of the member, with the same Hessian, cubic term and label, and
the differential of the times changes in the lower times by the differential of the functions.

## Main definitions

* `CobordismGeneral.Shear.slopeShift`: the change of the differential of the times at a point.

## Main results

* `CobordismGeneral.Shear.exists_isFrameChart_of_moveField`: the data at critical points.
-/

open CategoryTheory Set Filter Canon Canon.Bordism CobordismLow
open CobordismLow.Opens (value)
open CobordismGeneral.Generation
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Shear

variable {n N : ℕ} {ι : Type} [Fintype ι]

/-- The change of the differential of the times at a point with a frame. -/
def slopeShift (H : ι → Slot n N → Fin n → ℝ) (a : ℝ) (w : ι → ℝ) (e : Ambient (n + 1))
    (v : Fin (n + 1) → Ambient (n + 1)) : Coord (n + 1) →L[ℝ] Coord (n + 1) :=
  lowerTimes.comp (((timeShift H a w (projLinear (n + 1) (N + n) e)).comp
    (projLinear (n + 1) (N + n))).comp (frameMap v))

/-- The slot of a point of the moved member. -/
def readSlot (e : Ambient (n + 1)) : Slot n N :=
  ((projLinear (n + 1) (N + n) e).1, e.2 (Fin.last n))

/-- The times of the point under a point of the moved member. -/
def oldTimes (H : ι → Slot n N → Fin n → ℝ) (w : ι → ℝ) (e : Ambient (n + 1)) :
    Fin (n + 1) → ℝ :=
  e.2 - lowerTimes (∑ i, w i • H i (readSlot e))

/-- The point under a point of the moved member. -/
def backPoint (H : ι → Slot n N → Fin n → ℝ) (a : ℝ) (w : ι → ℝ) (e : Ambient (n + 1)) :
    Ambient (n + 1) :=
  (e.1 - (inclLinear (n + 1) (N + n) (a • spare (spread (oldTimes H w e)), 0)).1, oldTimes H w e)

/-- A point and the one under it have the same slot. -/
theorem slot_backPoint (H : ι → Slot n N → Fin n → ℝ) (a : ℝ) (w : ι → ℝ)
    (e : Ambient (n + 1)) :
    slot a (projLinear (n + 1) (N + n) (backPoint H a w e)) = readSlot e := by
  refine Prod.ext (funext fun j ↦ ?_) (by simp [slot, projLinear, backPoint, readSlot, oldTimes])
  simp [slot, projLinear, backPoint, readSlot, inclLinear]

section Moved

variable {H : ι → Slot n N → Fin n → ℝ} {m : ℕ} {k : Fin (n + 1) → ℕ} {b : SimplexCategory}
  (hH : ∀ i, ContDiff ℝ ∞ (H i)) (hHs : ∀ i, HasCompactSupport (H i))
  (a : C(TopologicalSimplex b.len, ℝ)) (ha : ∀ p, |a p| ≤ 1)
  (w : C(TopologicalSimplex b.len, ι → ℝ)) (hw : ∀ p i, |w p i| ≤ 1)
  {x : StructuredFamily (fieldStructure (labelType (n + 1))) m k b}

/-- The move carries the point under a point to it. -/
theorem apply_backPoint (e : Ambient (n + 1)) (s : TopologicalSimplex b.len) :
    (move hH hHs a ha w hw).apply (backPoint H (a s) (w s) e, s) = (e, s) := by
  refine Prod.ext (Prod.ext (funext fun j ↦ ?_) ?_) rfl
  · simp only [Generic.Move.apply, move, change, Prod.fst_add, Pi.add_apply]
    by_cases hj : j < N + n
    · simp [backPoint, inclLinear, projLinear, hj]
    · simp [backPoint, inclLinear, hj]
  · rw [time_apply]
    simp only [slot_backPoint]
    simp [backPoint, oldTimes]

variable (h : (move hH hHs a ha w hw).Fits x.family)
  (p : (Generic.Move.moveField x h).family.total)

/-- The parameter of the point under a point. -/
theorem oldPoint_snd : (h.oldPoint p).1.2 = p.1.2 :=
  (congrArg Prod.snd ((move hH hHs a ha w hw).homeo.apply_symm_apply p.1) :)

/-- The point under a point of the moved member is the stated one. -/
theorem backPoint_eq_oldPoint :
    backPoint H (a (h.oldPoint p).1.2) (w (h.oldPoint p).1.2) p.1.1 = (h.oldPoint p).1.1 := by
  let F := move hH hHs a ha w hw
  have hs := oldPoint_snd hH hHs a ha w hw h p
  have e : F.homeo (backPoint H (a (h.oldPoint p).1.2) (w (h.oldPoint p).1.2) p.1.1,
      (h.oldPoint p).1.2) = p.1 :=
    (apply_backPoint hH hHs a ha w hw p.1.1 _).trans (Prod.ext rfl hs)
  exact (congrArg Prod.fst (F.homeo.symm_apply_eq.2 e.symm)).symm

/-- The frame of the moved member, from the frame under it. -/
theorem tangentMap_frameMap (v : Coord (n + 1)) :
    (move hH hHs a ha w hw).tangentMap (h.oldPoint p).1
        (frameMap (value x (h.oldPoint p)).1 v) =
      frameMap (value x (h.oldPoint p)).1 v + inclLinear (n + 1) (N + n)
        (a (h.oldPoint p).1.2 • spare (spreadForm (projLinear (n + 1) (N + n) (h.oldPoint p).1.1)
            (projLinear (n + 1) (N + n) (frameMap (value x (h.oldPoint p)).1 v))),
          lowerTimes (timeShift H (a (h.oldPoint p).1.2) (w (h.oldPoint p).1.2)
            (projLinear (n + 1) (N + n) (h.oldPoint p).1.1)
            (projLinear (n + 1) (N + n) (frameMap (value x (h.oldPoint p)).1 v)))) := by
  have hdF : fibreDeriv (move hH hHs a ha w hw).change
      (projLinear (n + 1) (N + n) (h.oldPoint p).1.1, (h.oldPoint p).1.2) = _ :=
    (hasFDerivAt_change hH (a (h.oldPoint p).1.2) (w (h.oldPoint p).1.2)
      (projLinear (n + 1) (N + n) (h.oldPoint p).1.1)).fderiv
  rw [Generic.Move.tangentMap, hdF]
  rfl

variable {c : Coord (n + 1) → Ambient (n + 1)}
  (hc : IsFrameChart (fibre (Generic.Move.moveField x h).family.total p.1.2) p.1.1
    (value (Generic.Move.moveField x h) p).1 c)

include hc

/-- The derivatives of a frame chart of the moved member. -/
theorem hasFDerivAt_chart :
    (∀ j, HasFDerivAt (fun ξ ↦ (c ξ).1 j)
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) j).comp
        (ContinuousLinearMap.fst ℝ _ (Fin (n + 1) → ℝ))).comp
          (((move hH hHs a ha w hw).tangentMap (h.oldPoint p).1).comp
            (frameMap (value x (h.oldPoint p)).1))) 0) ∧
      HasFDerivAt (fun ξ ↦ (c ξ).2)
        ((ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin (n + 1) → ℝ)).comp
        (((move hH hHs a ha w hw).tangentMap (h.oldPoint p).1).comp
          (frameMap (value x (h.oldPoint p)).1))) 0 := by
  have hv : ∀ i, (value (Generic.Move.moveField x h) p).1 i =
      (move hH hHs a ha w hw).tangentMap (h.oldPoint p).1 ((value x (h.oldPoint p)).1 i) :=
    fun i ↦ rfl
  refine ⟨fun j ↦ ?_, ?_⟩
  · refine ((hc.contDiffAt_fst j).differentiableAt (by simp)).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [hc.fderiv_fst]
    simp [hv, frameMap_apply, map_sum, map_smul]
  · refine (hc.contDiffAt_snd.differentiableAt (by simp)).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [hc.fderiv_snd]
    simp [hv, frameMap_apply, map_sum, map_smul]

/-- Along a chart of the moved member the old times are smooth, with differential the times of the
frame under it. -/
theorem hasFDerivAt_oldTimes :
    ContDiffAt ℝ ∞ (fun ξ ↦ oldTimes H (w (h.oldPoint p).1.2) (c ξ)) 0 ∧
      HasFDerivAt (fun ξ ↦ oldTimes H (w (h.oldPoint p).1.2) (c ξ))
        ((ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin (n + 1) → ℝ)).comp
          (frameMap (value x (h.oldPoint p)).1)) 0 := by
  obtain ⟨hd₁, hd₂⟩ := hasFDerivAt_chart hH hHs a ha w hw h p hc
  have hν := tangentMap_frameMap hH hHs a ha w hw h p
  set s := (h.oldPoint p).1.2
  set y := (h.oldPoint p).1.1
  set ν := frameMap (value x (h.oldPoint p)).1
  have hdz : HasFDerivAt (fun ξ ↦ (readSlot (c ξ) : Slot n N))
      ((slotDeriv (a s) (projLinear (n + 1) (N + n) y)).comp
        ((projLinear (n + 1) (N + n)).comp ν)) 0 := by
    refine ((hasFDerivAt_pi.2 fun j : Fin (N + n) ↦ hd₁ j).prodMk
      (hasFDerivAt_pi'.1 hd₂ (Fin.last n))).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    refine Prod.ext (funext fun j ↦ ?_) ?_ <;> simp [hν, inclLinear, projLinear, slotDeriv]
  have hcs : ContDiffAt ℝ ∞ (fun ξ ↦ (readSlot (c ξ) : Slot n N)) 0 :=
    (contDiffAt_pi.2 fun j : Fin (N + n) ↦ hc.contDiffAt_fst j).prodMk
      (contDiffAt_pi.1 hc.contDiffAt_snd (Fin.last n))
  refine ⟨hc.contDiffAt_snd.sub ((lowerTimes (n := n)).contDiff.contDiffAt.comp 0
    (ContDiffAt.sum fun i _ ↦ ((hH i).contDiffAt.comp 0 hcs).const_smul (w s i))), ?_⟩
  have hsum : HasFDerivAt (fun ξ ↦ ∑ i, w s i • H i (readSlot (c ξ)))
      (∑ i, w s i • (fderiv ℝ (H i) (readSlot (c 0))).comp
        ((slotDeriv (a s) (projLinear (n + 1) (N + n) y)).comp
          ((projLinear (n + 1) (N + n)).comp ν))) 0 :=
    HasFDerivAt.fun_sum fun i _ ↦
      ((((hH i).differentiable (by simp)) (readSlot (c 0))).hasFDerivAt.comp 0 hdz).const_smul
        (w s i)
  refine (hd₂.sub ((lowerTimes (n := n)).hasFDerivAt.comp 0 hsum)).congr_fderiv ?_
  rw [hc.apply_zero, ← slot_backPoint H (a s) (w s), backPoint_eq_oldPoint]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [hν, inclLinear, timeShift, y, s, -map_sum]

/-- The points under a chart of the moved member form a frame chart. -/
theorem isFrameChart_backPoint :
    IsFrameChart (fibre x.family.total (h.oldPoint p).1.2) (h.oldPoint p).1.1
      (value x (h.oldPoint p)).1
      fun ξ ↦ backPoint H (a (h.oldPoint p).1.2) (w (h.oldPoint p).1.2) (c ξ) := by
  obtain ⟨hd₁, hd₂⟩ := hasFDerivAt_chart hH hHs a ha w hw h p hc
  obtain ⟨hTs, hdT⟩ := hasFDerivAt_oldTimes hH hHs a ha w hw h p hc
  have hν := tangentMap_frameMap hH hHs a ha w hw h p
  have hq := backPoint_eq_oldPoint hH hHs a ha w hw h p
  have hs := oldPoint_snd hH hHs a ha w hw h p
  set s := (h.oldPoint p).1.2
  set y := (h.oldPoint p).1.1
  set ν := frameMap (value x (h.oldPoint p)).1 with hνdef
  have e₀ : oldTimes H (w s) (c 0) = y.2 := by
    rw [hc.apply_zero, ← hq]
    rfl
  have hdA : HasFDerivAt
      (fun ξ ↦ a s • spare (N := N) (spread (oldTimes H (w s) (c ξ))))
      (a s • spare.comp ((spreadForm (projLinear (n + 1) (N + n) y)).comp
        ((projLinear (n + 1) (N + n)).comp ν))) 0 := by
    refine HasFDerivAt.const_smul ((spare (N := N)).hasFDerivAt.comp 0 ?_) (a s)
    have hcomp : HasFDerivAt (fun ξ ↦ ((0 : Fin (N + n) → ℝ), oldTimes H (w s) (c ξ)))
        ((0 : Coord (n + 1) →L[ℝ] Fin (N + n) → ℝ).prod
          ((ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin (n + 1) → ℝ)).comp ν)) 0 :=
      (hasFDerivAt_const _ _).prodMk hdT
    refine ((hasFDerivAt_spread _).comp 0 hcomp).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ funext fun j ↦ ?_)
    simp [spreadForm, projLinear, e₀]
  refine {
    apply_zero := (congrArg (backPoint H (a s) (w s)) hc.apply_zero).trans hq
    eventually_mem := ?_
    contDiffAt_fst := fun j ↦ ?_
    contDiffAt_snd := hTs
    fderiv_fst := fun j v ↦ ?_
    fderiv_snd := fun v ↦ ?_ }
  · refine hc.eventually_mem.mono fun ξ hξ ↦ ?_
    have e := (move hH hHs a ha w hw).homeo.symm_apply_eq.2
      ((Prod.ext rfl hs.symm : ((c ξ, p.1.2) : Point (n + 1) b.len) = (c ξ, s)).trans
        (apply_backPoint hH hHs a ha w hw (c ξ) s).symm)
    have := (h.mem_total_moveFamily (c ξ, p.1.2)).1 hξ
    rwa [e] at this
  · by_cases hj : j < N + n
    · simpa [backPoint, inclLinear, hj] using (hc.contDiffAt_fst j).sub
        (contDiffAt_const.mul (contDiffAt_pi.1 ((spare (N := N)).contDiff.contDiffAt.comp 0
          (contDiff_spread.contDiffAt.comp 0 hTs)) ⟨j, hj⟩))
    · simpa [backPoint, inclLinear, hj] using hc.contDiffAt_fst j
  · rw [show ∑ i, v i * ((value x (h.oldPoint p)).1 i).1 j = (ν v).1 j by
      simp [hνdef, frameMap_apply, Prod.fst_sum, Finset.sum_apply]]
    by_cases hj : j < N + n
    · rw [show (fun ξ ↦ (backPoint H (a s) (w s) (c ξ)).1 j) = fun ξ ↦ (c ξ).1 j -
        (a s • spare (N := N) (spread (oldTimes H (w s) (c ξ)))) ⟨j, hj⟩ from funext fun ξ ↦ by
          simp [backPoint, inclLinear, hj]]
      rw [((hd₁ j).fun_sub (hasFDerivAt_pi'.1 hdA ⟨j, hj⟩)).fderiv]
      simp [hν, inclLinear, projLinear, hj]
    · rw [show (fun ξ ↦ (backPoint H (a s) (w s) (c ξ)).1 j) = fun ξ ↦ (c ξ).1 j from
        funext fun ξ ↦ by simp [backPoint, inclLinear, hj]]
      rw [(hd₁ j).fderiv]
      simp [hν, inclLinear, hj]
  · rw [show (fun ξ ↦ (backPoint H (a s) (w s) (c ξ)).2) =
      fun ξ ↦ oldTimes H (w s) (c ξ) from rfl, hdT.fderiv]
    simp [hνdef, frameMap_apply]

end Moved

/-- **The data at the critical points of a moved member.** A frame chart at a critical point of a
moved family comes from one at the point under it, with the same Hessian, cubic term and label,
and the differential of the times less the shift. -/
theorem exists_isFrameChart_of_moveField {H : ι → Slot n N → Fin n → ℝ} {m : ℕ}
    {k : Fin (n + 1) → ℕ} {b : SimplexCategory} (hH : ∀ i, ContDiff ℝ ∞ (H i))
    (hHs : ∀ i, HasCompactSupport (H i)) (a : C(TopologicalSimplex b.len, ℝ))
    (ha : ∀ p, |a p| ≤ 1) (w : C(TopologicalSimplex b.len, ι → ℝ)) (hw : ∀ p i, |w p i| ≤ 1)
    (x : StructuredFamily (fieldStructure (labelType (n + 1))) m k b)
    (h : (move hH hHs a ha w hw).Fits x.family)
    (p : (Generic.Move.moveField x h).family.total) {c : Coord (n + 1) → Ambient (n + 1)}
    (hc : IsFrameChart (fibre (Generic.Move.moveField x h).family.total p.1.2) p.1.1
      (value (Generic.Move.moveField x h) p).1 c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0) :
    ∃ (q : x.family.total) (d : Coord (n + 1) → Ambient (n + 1)), q.1.2 = p.1.2 ∧
      IsFrameChart (fibre x.family.total q.1.2) q.1.1 (value x q).1 d ∧
      fderiv ℝ (fun ξ ↦ (d ξ).2 (Fin.last n)) 0 = 0 ∧
      criticalData c (value (Generic.Move.moveField x h) p).2 =
        { criticalData d (value x q).2 with
          slope := fun v ↦ (criticalData d (value x q).2).slope v +
            slopeShift H (a q.1.2) (w q.1.2) q.1.1 (value x q).1 v } := by
  have hlast : ∀ (s : TopologicalSimplex b.len) (ξ : Coord (n + 1)),
      (backPoint H (a s) (w s) (c ξ)).2 (Fin.last n) = (c ξ).2 (Fin.last n) := fun s ξ ↦ by
    simp [backPoint, oldTimes]
  refine ⟨h.oldPoint p, _, oldPoint_snd hH hHs a ha w hw h p,
    isFrameChart_backPoint hH hHs a ha w hw h p hc, by simpa [hlast] using hcrit, ?_⟩
  have hl : (value (Generic.Move.moveField x h) p).2 = (value x (h.oldPoint p)).2 := rfl
  simp only [criticalData, hl, hlast, CriticalData.mk.injEq, and_true, true_and]
  refine funext fun v ↦ ?_
  rw [(hasFDerivAt_chart hH hHs a ha w hw h p hc).2.fderiv]
  refine Eq.trans ?_ (congrArg (· + slopeShift H _ _ _ _ v) (DFunLike.congr_fun
    (hasFDerivAt_oldTimes hH hHs a ha w hw h p hc).2.fderiv v).symm)
  simp [tangentMap_frameMap hH hHs a ha w hw h p, inclLinear, slopeShift]

end CobordismGeneral.Shear
