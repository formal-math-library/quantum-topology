import Canon.CobordismSingularities.Collar.Proofs.SliceLink
import Canon.CobordismSingularities.Collar.Proofs.StandardEndThicken
import Canon.CobordismSingularities.Proofs.Looping.ConeEnd

/-!
# The end of the cone is a standard end

The end of the unlooped cone is the standard end with no looped direction over the box of the
intervals of a link.

## Main results

* `CobordismSingularities.Collar.coneEnd_graph`: the end of the cone is the standard end.
-/

open Bundle HigherBord HigherCat
open CobordismSingularities.Looping

noncomputable section

namespace CobordismSingularities.Collar

variable {n m c d : ℕ}

/-- The intervals of the end of the cone are those of a link of codimension one. -/
theorem coneEndIntervals_eq (n : ℕ) :
    ∀ i : Fin (n + 1), (coneEndIntervals n 0 i).a 0 = (linkIntervals (n + 1) 0 i).a 0 ∧
      (coneEndIntervals n 0 i).b (Fin.last _) = (linkIntervals (n + 1) 0 i).b (Fin.last _) := by
  intro i
  induction i using Fin.cases with
  | zero => exact ⟨rfl, rfl⟩
  | succ j => exact ⟨rfl, rfl⟩

/-- The box of the intervals of the end of the cone. -/
theorem boxFamily_coneEndIntervals (n : ℕ) :
    boxFamily (coneEndIntervals n 0) = boxFamily (linkIntervals (n + 1) 0) := by
  ext q
  refine forall_congr' fun i => ?_
  rw [(coneEndIntervals_eq n i).1, (coneEndIntervals_eq n i).2]

/-- **The end of the unlooped cone is the standard end.** -/
theorem coneEnd_graph (n : ℕ) :
    (coneEnd n).1.2 0 = standardEnd (boxFamily (linkIntervals (n + 1) 0)) 0 n := by
  ext z
  have hz := StrSimplex.mem_graphInf_box (F := EuclideanSpace ℝ (Fin (n + 1)))
    (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (coneEndIntervals n 0)
    PUnit.unit (coneEndFrame n) z
  refine hz.trans ?_
  rw [boxFamily_coneEndIntervals]
  have hframe : ∀ w : Fin (n + 1) → ℝ, coneEndFrame n w = unslots (c := 0) (by omega) w := by
    intro w
    refine PiLp.ext (Fin.lastCases ?_ fun j => ?_)
    · refine (coneEndTurn_last w).trans ?_
      simp [unslots]
    · refine (coneEndTurn_castSucc w j).trans ?_
      simp only [unslots, Fin.snoc_castSucc]
      exact congrArg w (Fin.ext (show (j : ℕ) + 1 = 0 + 1 + j by omega))
  constructor
  · rintro ⟨hx, hbox, hvx, he⟩
    refine ⟨hx, fun i hi => absurd hi (Nat.not_lt_zero _), hbox, hvx, ?_⟩
    rw [he]
    refine ((congrArg _ (hframe z.1.2.2)).trans (slots_unslots (c := 0) (by omega) z.1.2.2
      fun i hi => absurd hi (Nat.not_lt_zero _))).symm
  · rintro ⟨hx, -, hbox, hvx, hvt⟩
    refine ⟨hx, hbox, hvx, ?_⟩
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    refine Eq.trans ?_ (hframe z.1.2.2).symm
    rw [hvt, unslots_slots]

end CobordismSingularities.Collar
