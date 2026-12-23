import Canon.CobordismGeneral.Generation.Proofs.Data.AxisJet
import Canon.CobordismGeneral.Generation.Proofs.Data.AxisRows
import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisBirth

/-!
# What the conditions read of the data of a model along its axis

The allowed data with the condition along the axis read of a model at a point of its axis only the
form, up to a factor taken with the number along the axis, the frame and the label.  So models
which take their data at one point from another keep these conditions.

## Main results

* `CobordismGeneral.Generation.IsAxisModel.axisStep_axisDataAt_congr`: along the axis.
-/

open Set Filter Function Canon Canon.Bordism CobordismLow
open CobordismGeneral.Shear (lowerTimes)
open scoped ContDiff Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

namespace IsAxisModel

variable {j m m' : ℕ} {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']
  {k k' : Fin (j + 2) → ℕ} {p : Fin (j + 2)} {A : AxisModel P k m} {A' : AxisModel P' k' m'}

/-- A model in the coordinates of its chart, with nothing asked of its data. -/
theorem isAxisBirth_true (h : IsAxisModel p A)
    (he : ∀ s, A.coords s = ContinuousLinearMap.id ℝ (Coord (j + 2))) (hc : ∀ s, A.centre s = 0) :
    IsAxisBirth p (fun _ ↦ True) A :=
  ⟨h, he, hc, fun _ _ _ _ _ _ _ ↦ trivial⟩

variable (h : IsAxisModel p A)
  (he : ∀ s, A.coords s = ContinuousLinearMap.id ℝ (Coord (j + 2))) (hc : ∀ s, A.centre s = 0)
include h he

/-- The time before the last is the coordinate of the axis. -/
theorem axisDataAt_time (z : ℝ × P) (y : Coord (j + 2)) :
    fibreDeriv (fun q ↦ A.axisTimes p q) (Pi.single p z.1, z.2) y (rowDir (Fin.last (p : ℕ))) =
      y p := by
  rw [show (rowDir (Fin.last (p : ℕ)) : Fin (j + 1 + 1)) = (Fin.last j).castSucc from
    Fin.ext (by simp [val_rowDir_last])]
  exact (h.fibreDeriv_axisTimes_penult _ y).trans (by rw [he]; rfl)

/-- Across the axis the rows of the data are those of the coordinates. -/
theorem lowerRows_axisDataAt_across (z : ℝ × P) (c : ℝ) {u : Coord (j + 2)}
    (hu : frameMap (A.frame z) u p = 0) :
    lowerRows (A.axisDataAt p z c) u = axisRows p (frameMap (A.frame z) u) := funext fun r ↦ by
  change fibreDeriv (fun q ↦ A.axisTimes p q) (Pi.single p z.1, z.2) (frameMap (A.frame z) u)
    r.castSucc = _
  rw [h.fibreDeriv_axisTimes_across _ (by simp [he, hu]), Fin.snoc_castSucc, he]
  rfl

variable (h' : IsAxisModel p A')
  (he' : ∀ s, A'.coords s = ContinuousLinearMap.id ℝ (Coord (j + 2))) (hc' : ∀ s, A'.centre s = 0)
  {z : ℝ × P} {z' : ℝ × P'}
include hc h' he' hc'

/-- **Along the axis** the conditions read only the form, with the number taken in proportion, the
frame and the label. -/
theorem axisStep_axisDataAt_congr {r c : ℝ} (hr : 0 < r) (hform : A'.form z' = r • A.form z)
    (hframe : A'.frame z' = A.frame z) (hlabel : A'.label z' = A.label z)
    (hQ : (ofJet (A.axisDataAt p z c)).IsAllowed ((p : ℕ) + 1) ∧
      (ofJet (A.axisDataAt p z c)).IsAxisSlope (p : ℕ)) :
    (ofJet (A'.axisDataAt p z' (r * c))).IsAllowed ((p : ℕ) + 1) ∧
      (ofJet (A'.axisDataAt p z' (r * c))).IsAxisSlope (p : ℕ) := by
  have hA := h.isAxisBirth_true he hc
  have hA' := h'.isAxisBirth_true he' hc'
  refine (axisJet_axisStep_iff (j := (p : ℕ)) j.succ_pos (h'.axisDataAt_time he' z')).2 ?_
  have hJ := (axisJet_axisStep_iff (j := (p : ℕ)) j.succ_pos (h.axisDataAt_time he z)).1 hQ
  have hH : (A'.axisDataAt p z' 0).1 = r • (A.axisDataAt p z 0).1 :=
    ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun w ↦ by
      simp only [_root_.smul_apply, smul_eq_mul, hA.hessian_axisDataAt, hA'.hessian_axisDataAt,
        hform, hframe, zero_mul, add_zero]
      ring
  have hax : ∀ u, birthAxis (lowerRows (A.axisDataAt p z 0)) u = frameMap (A.frame z) u p :=
    fun u ↦ by
      rw [birthAxis_eq_rowDir _ (p : ℕ), lowerTimes_lowerRows j.succ_pos]
      exact h.axisDataAt_time he z _
  have hax' : ∀ u, birthAxis (lowerRows (A'.axisDataAt p z' 0)) u = frameMap (A.frame z) u p :=
    fun u ↦ by
      rw [← hframe, birthAxis_eq_rowDir _ (p : ℕ), lowerTimes_lowerRows j.succ_pos]
      exact h'.axisDataAt_time he' z' _
  have hJ' := axisStep_birthJet_congr (T' := lowerRows (A'.axisDataAt p z' 0))
    (ContinuousLinearMap.ext fun u ↦ (hax' u).trans (hax u).symm) (fun u hu ↦ by
      rw [h'.lowerRows_axisDataAt_across he' z' 0 (by rw [hframe, ← hax, hu]),
        h.lowerRows_axisDataAt_across he z 0 ((hax u).symm.trans hu), hframe])
    ((hA.isAxisFunction z.2).third z.1) ((hA'.isAxisFunction z'.2).third z'.1) hJ
  change (ofJet (birthJet (A'.axisDataAt p z' 0).1 _ _ _ _)).IsAllowed _ ∧
    (ofJet (birthJet (A'.axisDataAt p z' 0).1 _ _ _ _)).IsAxisSlope _
  rw [hH]
  refine axisStep_birthJet_smul hr ?_
  rw [mul_div_cancel_left₀ _ hr.ne', hlabel]
  exact hJ'

end IsAxisModel

end CobordismGeneral.Generation
