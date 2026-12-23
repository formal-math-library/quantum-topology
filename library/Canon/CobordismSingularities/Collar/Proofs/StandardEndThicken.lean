import Canon.CobordismSingularities.Collar.Proofs.StandardEnd
import Canon.CobordismSingularities.Collar.Proofs.Thicken

/-!
# Thickening the standard end

The thickening of a standard end by a looped direction is the standard end with one more looped
direction, so the iterated thickenings of the end of the unlooped cone are standard ends.

## Main results

* `CobordismSingularities.Collar.image_thickenGraph_standardEnd`: the equation.
-/

open Bundle HigherBord

noncomputable section

namespace CobordismSingularities.Collar

variable {m c d : ℕ}

/-- With a new first direction the times filled by a frame move one direction up. -/
theorem cons_zero_slots (u : EuclideanSpace ℝ (Fin (m + 1))) :
    (Fin.cons 0 (slots c u) : Fin (d + 1) → ℝ) = slots (c + 1) u := by
  funext i
  induction i using Fin.cases with
  | zero => exact (slots_apply_lt u (Nat.succ_pos c)).symm
  | succ i =>
    have e : (i : ℕ) + 1 - (c + 1 + 1) = (i : ℕ) - (c + 1) := by omega
    simp only [Fin.cons_succ, slots, Fin.val_succ, add_left_inj, e]
    split_ifs <;> first | rfl | omega

/-- A standard end thickened by a looped direction is the standard end with one more looped
direction. -/
theorem image_thickenGraph_standardEnd {k : Fin (d + 1) → ℕ} (hk : 0 < k 0)
    (I : ∀ i : Fin d, IntSimplex (k i.succ) 0) :
    thickenGraph '' standardEnd (boxFamily I) c m =
      standardEnd (boxFamily (thickenIntervals k I)) (c + 1) m := by
  ext z
  constructor
  · rintro ⟨w, ⟨hx, ht, hbox, hvx, hvt⟩, rfl⟩
    refine ⟨hx, fun i hi => ?_, (cons_half_mem_boxFamily hk I).2 hbox, hvx, ?_⟩
    · induction i using Fin.cases with
      | zero => rfl
      | succ i => exact ht i (by simpa using hi)
    · show (Fin.cons 0 w.1.2.2 : Fin (d + 1) → ℝ) = slots (c + 1) w.2.snd
      rw [hvt, cons_zero_slots]
  · rintro ⟨hx, ht, hbox, hvx, hvt⟩
    have h0 : z.1.1.2.1 = Fin.cons (1 / 2) fun i : Fin d => z.1.1.2.1 i.succ := by
      funext i
      induction i using Fin.cases with
      | zero => simpa using ht 0 (Nat.succ_pos c)
      | succ i => simp
    have h1 : z.1.2.2 = Fin.cons 0 (slots c z.2.snd) := by rw [hvt, cons_zero_slots]
    refine ⟨(((z.1.1.1, (fun i : Fin d => z.1.1.2.1 i.succ, z.1.1.2.2)),
        (z.1.2.1, slots c z.2.snd)), z.2), ⟨hx, fun i hi => ht i.succ (by simpa using hi), ?_, hvx,
        rfl⟩, ?_⟩
    · have hb : ((Fin.cons (1 / 2) fun i : Fin d => z.1.1.2.1 i.succ, z.1.1.2.2) :
          (Fin (d + 1) → ℝ) × ExtSimplex 0) ∈ boxFamily (thickenIntervals k I) := by
        rw [← h0]
        exact hbox
      exact (cons_half_mem_boxFamily hk I).1 hb
    · exact Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext h0.symm rfl)) (Prod.ext rfl h1.symm)) rfl

end CobordismSingularities.Collar
