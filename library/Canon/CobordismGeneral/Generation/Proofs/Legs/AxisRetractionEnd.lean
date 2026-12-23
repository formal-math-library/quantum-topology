import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisRetractionNatural
import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisSweep
import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightStandard

/-!
# The end of the retraction of a model

At the end of the retraction the form, the frame and the label are those at the birth time, the
frames have no shear and the lower times are linear along the axis: the values at the birth time
and, in the rows, the derivatives there.

All along the fold over the box is that of the model.

## Main results

* `CobordismGeneral.Generation.IsLinearChange.comap`: linear changes pull back.
* `CobordismGeneral.Generation.IsAxisBirth.spanFold_retraction`: the fold.
* `CobordismGeneral.Generation.IsAxisBirth.form_retraction_one`, `frame_retraction_one`,
  `label_retraction_one`, `tilt_retraction_one`: the data at the end.
* `CobordismGeneral.Generation.IsAxisBirth.shift_retraction_one`: the lower times at the end.
-/

open Set Filter Function Canon Canon.Bordism CobordismLow CobordismLow.Sites
open scoped ContDiff Topology unitInterval

noncomputable section

namespace CobordismGeneral.Generation

variable {j m : ℕ} {P P' : Type} [TopologicalSpace P] [TopologicalSpace P'] {k : Fin (j + 2) → ℕ}
  {p : Fin (j + 2)}

/-- Linear changes pull back. -/
theorem IsLinearChange.comap {A A' : AxisModel P k m} {Ψ : Coord (j + 2) × P → Coord (j + 2)}
    (hΨ : IsLinearChange p A A' Ψ) (φ : C(P', P)) :
    IsLinearChange p (A.comap φ) (A'.comap φ) fun q ↦ Ψ (q.1, φ q.2) where
  toIsAxisChange := hΨ.toIsAxisChange.comap φ
  left_eq := congrArg (fun f : C(P, ℝ) ↦ f.comp φ) hΨ.left_eq
  right_eq := congrArg (fun f : C(P, ℝ) ↦ f.comp φ) hΨ.right_eq
  axis X s := hΨ.axis X (φ s)
  linear q v hv := hΨ.linear (q.1, φ q.2) v hv

namespace IsAxisBirth

variable {Q : CriticalData (j + 2) → Prop} {A : AxisModel P k m} (h : IsAxisBirth p Q A)
include h

/-- The moved time at the end is the birth time. -/
theorem movedTime_one (X : ℝ) (s : P) : h.movedTime (X, s, 1) = h.birthTime s := by
  simp [movedTime]

/-- The form at the end is that at the birth time. -/
theorem form_retraction_one (z : ℝ × P) :
    (h.retraction.comap (atTime 1)).form z = A.form (h.birthTime z.2, z.2) :=
  congrArg (fun X ↦ A.form (X, z.2)) (h.movedTime_one z.1 z.2)

/-- The frame at the end is that at the birth time. -/
theorem frame_retraction_one (z : ℝ × P) :
    (h.retraction.comap (atTime 1)).frame z = A.frame (h.birthTime z.2, z.2) :=
  congrArg (fun X ↦ A.frame (X, z.2)) (h.movedTime_one z.1 z.2)

/-- The label at the end is that at the birth time. -/
theorem label_retraction_one (z : ℝ × P) :
    (h.retraction.comap (atTime 1)).label z = A.label (h.birthTime z.2, z.2) :=
  congrArg (fun X ↦ A.label (X, z.2)) (h.movedTime_one z.1 z.2)

/-- At the end the frames have no shear. -/
theorem tilt_retraction_one (q : Coord (j + 2) × P) :
    (h.retraction.comap (atTime 1)).tilt q = 0 := by
  simp [retraction, AxisModel.comap, atTime]

/-- At the end the lower times are linear: the value at the birth time and, in a row, the
derivative there. -/
theorem shift_retraction_one (z : ℝ × P) (r : Fin (j + 1)) :
    (h.retraction.comap (atTime 1)).shift z r = A.shift (h.birthTime z.2, z.2) r +
      (if (r : ℕ) < j ∧ j ≤ (r : ℕ) + p then h.birthRate r z.2 else 0) *
        (z.1 - h.birthTime z.2) := by
  change h.movedShift (z.1, z.2, 1) r = _
  rw [movedShift, h.movedTime_one]
  simp

/-- The retraction keeps the fold over the box. -/
theorem spanFold_retraction (z : P × I) :
    spanFold (lastTwoGrid h.retraction.grid) h.retraction.profile z =
      spanFold (lastTwoGrid A.grid) A.profile z.1 := by
  change spanFold (lastTwoGrid h.widenedGrid) (fun y ↦ A.profile (y.1, y.2.1)) z = _
  rw [h.lastTwoGrid_widenedGrid]
  rfl

end IsAxisBirth

end CobordismGeneral.Generation
