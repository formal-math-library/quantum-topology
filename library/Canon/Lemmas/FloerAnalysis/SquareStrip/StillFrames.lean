/-
Changes of frame along the strip that do not depend on the time.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.FramePotentials
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.LimitPaths

/-!
# Changes of frame that do not depend on the time

The limits at the ends of the strip of paths of changes of frame are themselves such paths. They do
not depend on the time, and they carry a constant potential to the potential at an end.

## Main result

* `FloerAnalysis.Orientation.IsFramePath.intertwines_frameEnd`: **the potential at an end.**
-/

open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {k : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- Frames that do not depend on the time carry a constant potential to the potential at an end. -/
theorem IsFramePath.intertwines_frameEnd (h : IsFramePath (fun z p => k z p.1) k k) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) (a : Fin d → ℝ) :
    Intertwines (fun p => frameEnd (k z) a p.1) (fun _ => diagI a) fun p => k z p.1 where
  contDiffOn := h.contDiffOn z hz
  commute p hp := h.commute z hz p hp
  eq p hp := by
    have h1 := (h.right z hz).contDiffOn_limit
    have h2 : dbarField (fun p : ℝ × ℝ => k z p.1) p = derivWithin (k z) (Icc 0 1) p.1 := by
      rw [dbarField, fderivWithin_comp_fst h1 hp, fderivWithin_comp_fst h1 hp]
      refine (congrArg₂ (· + ·) (one_smul ℝ _) ((congrArg (Gauge.mulI d * ·)
        (zero_smul ℝ _)).trans (mul_zero _))).trans (add_zero _)
    rw [frameEnd, Ring.mul_inverse_cancel_left _ _ (h.isUnit z hz p hp), h2]

end FloerAnalysis.Orientation
