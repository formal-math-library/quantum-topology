import Canon.Bridge.Proofs.ShadowStateSum.Pattern.ShiftPicture
import Canon.Bridge.Proofs.ShadowStateSum.Traced.BlockMeets

/-!
# The moving end of a shift

Among the four arcs of a shift only the end of the lowest at the finger `1` lies between those of
the others.

## Main results

* `Canon.ShadowRow.hasOneMovingEnd_shift`: a shift has one moving end.
-/

noncomputable section

namespace Canon.ShadowRow

open Geometry.SimplicialComplex.ShadowPicture

private theorem between_shift (i j : Fin 10) (e : Bool) (hi : i < 4) (hj : j < 4) (hij : i ≠ j)
    (h : shiftPattern.rank i ≤ shiftPattern.rank j)
    (hb : IsEndBetween shiftPattern.endAt i j e) : j = 3 ∧ e = true := by
  revert hb h hij hj hi i j e; decide

/-- The first four arcs of a turned shift have one moving end. -/
theorem hasOneMovingEnd_shift {J : Set (Fin 10)} {b : Fin 10 → Bool} (hJ : ∀ j ∈ J, j < 4) :
    HasOneMovingEnd (shiftPattern.turn b) J := by
  intro i j e i' j' e' h h'
  obtain ⟨q, r⟩ := between_shift i j _ (hJ _ h.over_mem) (hJ _ h.under_mem) h.ne h.rank_le
    ((shiftPattern.turn_isEndBetween_iff b i j e).1 h.between)
  obtain ⟨q', r'⟩ := between_shift i' j' _ (hJ _ h'.over_mem) (hJ _ h'.under_mem) h'.ne h'.rank_le
    ((shiftPattern.turn_isEndBetween_iff b i' j' e').1 h'.between)
  subst q q'
  refine ⟨rfl, ?_⟩
  have := r.trans r'.symm
  revert this
  cases e <;> cases e' <;> cases b 3 <;> simp

end Canon.ShadowRow

end
