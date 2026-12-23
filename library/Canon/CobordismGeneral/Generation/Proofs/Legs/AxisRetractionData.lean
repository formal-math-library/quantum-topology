import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisBirthData
import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisRetraction

/-!
# The data along the retraction of a model

Data allowed at the end of the step with the slope along the axis read only the form, the frame and
the label, the rows across the axis, the number for the second derivative and the sign of the third.
So along the retraction of a model they stay in that condition.  A birth is at the birth time, where
the retraction moves nothing and keeps the derivatives of the timed rows, so it keeps its slope.

## Main results

* `CobordismGeneral.Generation.IsAxisBirth.isAxisBirth_retraction`: the retraction keeps the
  condition.
* `CobordismGeneral.Generation.IsAxisBirth.isBirthSlope_retraction`: births keep their slope.
-/

open Set Filter Function Canon Canon.Bordism CobordismLow CobordismLow.Sites
open scoped ContDiff Topology unitInterval Matrix

noncomputable section

namespace CobordismGeneral.Generation

variable {j m : ℕ} {P : Type} [TopologicalSpace P] {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)}

namespace IsAxisBirth

variable {Q : CriticalData (j + 2) → Prop} {A : AxisModel P k m}

/-- The derivative of a lower time below the last row. -/
theorem fibreDeriv_axisTimes_row (h : IsAxisBirth p Q A) (q : Coord (j + 2) × P) {r : Fin (j + 1)}
    (hr : (r : ℕ) < j) (v : Coord (j + 2)) :
    fibreDeriv (fun q ↦ A.axisTimes p q) q v r.castSucc =
      v p * fibreDeriv A.shift (q.1 p, q.2) 1 r + axisRows p v r := by
  obtain ⟨u, s⟩ := q
  have hne : r ≠ Fin.last j := Fin.ne_of_val_ne hr.ne
  have hd := hasFDerivAt_pi'.1 (h.isSmoothAlongFibres_axisTimes.hasFDerivAt (q := (u, s)) trivial)
    r.castSucc
  have hline : HasDerivAt (fun t : ℝ ↦ u + t • v) v 0 := Sites.hasDerivAt_add_smul _ _ _
  refine (hd.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).unique ?_
  have e : ((fun x ↦ A.axisTimes p (x, s) r.castSucc) ∘ fun t : ℝ ↦ u + t • v) =
      fun t ↦ A.shift (u p + t * v p, s) r + (axisRows p u r + t * axisRows p v r) :=
    funext fun t ↦ by
      simp [AxisModel.axisTimes_castSucc, AxisModel.axisBase, hne, h.axisTime_eq, h.coords_eq]
  rw [e]
  have hs : HasDerivAt (fun X ↦ A.shift (X, s) r) (fibreDeriv A.shift (u p, s) 1 r) (u p) :=
    (hasFDerivAt_pi'.1 (h.smooth_shift.hasFDerivAt (q := (u p, s)) trivial) r).hasDerivAt
  simpa [mul_comm] using (hs.comp_of_eq 0 (((hasDerivAt_id (0 : ℝ)).mul_const (v p)).const_add
    (u p))
    (by simp)).fun_add (((hasDerivAt_id (0 : ℝ)).mul_const (axisRows p v r)).const_add
      (axisRows p u r))

/-- The cubic term of the jet. -/
theorem cubic_axisDataAt (h : IsAxisBirth p Q A) (z : ℝ × P) (c : ℝ) (u : Coord (j + 2)) :
    (ofJet (A.axisDataAt p z c)).cubic u =
      iteratedDeriv 3 (fun X ↦ A.profile (X, z.2)) z.1 * frameMap (A.frame z) u p ^ 3 := by
  rw [← h.axisRestriction_axisFunc z.2]
  exact axisJet_cubic u

/-- The differential of the times of the jet. -/
theorem slope_axisDataAt (z : ℝ × P) (c : ℝ) (u : Coord (j + 2)) :
    (ofJet (A.axisDataAt p z c)).slope u =
      fibreDeriv (fun q ↦ A.axisTimes p q) (Pi.single p z.1, z.2) (frameMap (A.frame z) u) :=
  rfl

variable (h : IsAxisBirth p Q A)
include h

/-- **The retraction keeps the data in the condition along the axis.** -/
theorem isAxisBirth_retraction
    (hQ : ∀ J : CriticalData (j + 1 + 1),
      Q J ↔ J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) :
    IsAxisBirth p Q h.retraction :=
  { h.isAxisModel_retraction with
    coords_eq := fun _ ↦ rfl
    centre_eq := fun _ ↦ rfl
    data := fun z X hX Y hY c hc ↦ (hQ _).2 <| by
      rw [← one_mul c]
      exact h.toIsAxisModel.axisStep_axisDataAt_congr h.coords_eq h.centre_eq
        h.isAxisModel_retraction (fun _ ↦ rfl) (fun _ ↦ rfl)
        (z := (h.movedTime (Y, z), z.1)) (z' := (Y, z)) one_pos (one_smul _ _).symm rfl rfl
        ((hQ _).1 (h.data z.1 X (h.span_retraction.1 hX) _
          (h.movedTime_mem (h.span_retraction.1 hY)) c hc)) }

omit h in
/-- Retracted data have the profile of the model. -/
theorem profileSecond_retraction (h : IsAxisBirth p Q A) (z : ℝ × P × I) :
    h.retraction.profileSecond z = A.profileSecond (z.1, z.2.1) :=
  rfl

/-- **Births keep their slope along the retraction.** -/
theorem isBirthSlope_retraction {z : P × I} {X : ℝ}
    (hX : X ∈ spanFold (lastTwoGrid h.retraction.grid) h.retraction.profile z)
    (h₂ : h.retraction.profileSecond (X, z) = 0)
    (hslope : (ofJet (A.axisDataAt p (h.birthTime z.1, z.1) 0)).IsBirthSlope (p : ℕ)) :
    (ofJet (h.retraction.axisDataAt p (X, z) 0)).IsBirthSlope (p : ℕ) := by
  have hX' : X ∈ spanFold (lastTwoGrid A.grid) A.profile z.1 := fun l ↦ by
    have hn : ¬ (((lastDirections j l : Fin (j + 2)) : ℕ) < j ∧
        j ≤ ((lastDirections j l : Fin (j + 2)) : ℕ) + p) := fun hl ↦ by
      fin_cases l <;> simp [lastDirections] at hl
    have := hX l
    simp only [lastTwoGrid, retraction, (h.widenedGrid_of_not hn _ z).1,
      (h.widenedGrid_of_not hn _ z).2] at this
    exact this
  obtain rfl := h.eq_birthTime hX' ((h.profileSecond_retraction (X, z)).symm.trans h₂)
  set h' := h.isAxisModel_retraction.isAxisBirth_true (fun _ ↦ rfl) (fun _ ↦ rfl)
  set J := ofJet (A.axisDataAt p (h.birthTime z.1, z.1) 0)
  set J' := ofJet (h.retraction.axisDataAt p (h.birthTime z.1, z) 0)
  have hmoved : h.movedTime (h.birthTime z.1, z) = h.birthTime z.1 := by
    simp only [movedTime]
    ring
  have hform : h.retraction.form (h.birthTime z.1, z) = A.form (h.birthTime z.1, z.1) :=
    congrArg (fun Y ↦ A.form (Y, z.1)) hmoved
  have hframe : h.retraction.frame (h.birthTime z.1, z) = A.frame (h.birthTime z.1, z.1) :=
    congrArg (fun Y ↦ A.frame (Y, z.1)) hmoved
  have hlabel : J'.label = J.label := congrArg (fun Y ↦ A.label (Y, z.1)) hmoved
  have hhess : J'.hessian = J.hessian := funext fun u ↦ funext fun w ↦ by
    change (h.retraction.axisDataAt p _ 0).1 u w = (A.axisDataAt p _ 0).1 u w
    rw [h.hessian_axisDataAt, h'.hessian_axisDataAt, hform, hframe]
  have hcub : J'.cubic = J.cubic := funext fun u ↦ by
    rw [h.cubic_axisDataAt, h'.cubic_axisDataAt, hframe]
    rfl
  have hrow : ∀ u (i : Fin ((p : ℕ) + 1)),
      J'.slope u (rowDir (n := j + 1) i) = J.slope u (rowDir (n := j + 1) i) := fun u i ↦ by
    have hi := i.isLt
    obtain ⟨r, hr⟩ := Fin.exists_castSucc_eq.2 (rowDir_ne_last_of_pos (n := j + 1) j.succ_pos i)
    have hrv : (r : ℕ) = j + 1 + i - (p + 1) :=
      (congrArg (fun l : Fin (j + 1 + 1) ↦ (l : ℕ)) hr)
    rw [← hr, slope_axisDataAt, slope_axisDataAt, hframe]
    rcases eq_or_lt_of_le (Fin.le_last r) with rfl | hlt
    · rw [h.fibreDeriv_axisTimes_penult, h'.fibreDeriv_axisTimes_penult, h.coords_eq, h'.coords_eq]
    · have hrj : (r : ℕ) < j := hlt
      rw [h.fibreDeriv_axisTimes_row _ hrj, h'.fibreDeriv_axisTimes_row _ hrj]
      simp only [Pi.single_eq_same]
      congr 2
      have hd : HasDerivAt (fun Y ↦ h.movedShift (Y, z) r) (h.birthRate r z.1)
          (h.birthTime z.1) := by
        have hm : HasDerivAt (fun Y ↦ h.movedTime (Y, z)) (1 - z.2 : ℝ) (h.birthTime z.1) := by
          simpa [movedTime] using
            ((hasDerivAt_id (h.birthTime z.1)).const_mul (1 - z.2 : ℝ)).add_const
              ((z.2 : ℝ) * h.birthTime z.1)
        have hs := (hasFDerivAt_pi'.1 (h.smooth_shift.hasFDerivAt
          (q := (h.birthTime z.1, z.1)) trivial) r).hasDerivAt.comp_of_eq
            (h.birthTime z.1) hm hmoved.symm
        have he : fibreDeriv A.shift (h.birthTime z.1, z.1) 1 r = h.birthRate r z.1 := rfl
        simp only [movedShift, if_pos (show (r : ℕ) < j ∧ j ≤ (r : ℕ) + p from ⟨hrj, by omega⟩)]
        refine (hs.fun_add (((hasDerivAt_id (h.birthTime z.1)).sub_const
          (h.birthTime z.1)).const_mul ((z.2 : ℝ) * h.birthRate r z.1))).congr_deriv ?_
        simp [← he]
        ring
      exact ((hasFDerivAt_pi'.1 (h'.smooth_shift.hasFDerivAt
        (q := (h.birthTime z.1, z)) trivial) r).hasDerivAt.unique hd)
  intro hp hn P' v hP hPv hv hker
  rw [hhess] at hker
  obtain ⟨h₁, h₂'⟩ := hslope hp hn P' v (by
    rwa [CriticalData.hessianMatrix, ← hhess, ← CriticalData.hessianMatrix]) hPv hv hker
  refine ⟨fun u hu hneg ht ↦ ?_, by rw [hrow, hcub]; exact h₂'⟩
  refine (h₁ u hu (by rwa [← hhess]) (fun i hi ↦ by rw [← hlabel]; exact ht i hi)).trans_eq ?_
  simp only [CriticalData.birthPairing, hrow, hcub, hlabel]

end IsAxisBirth

end CobordismGeneral.Generation
