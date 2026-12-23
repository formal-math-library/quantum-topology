/-
The darts of a knot diagram in the order of the strand.
-/
import Canon.Lemmas.Diagram.MarkedWord

/-!
# The traversal of a knot diagram

The outgoing darts of a code of a knot diagram form one cycle along the strand.

## Main results

* `LowDimensionalTopology.exists_traversal`: the cycle, as a map from `Fin (2 n)`.
-/

open Diagram Diagram.PD LinkPoly.Descent

namespace LowDimensionalTopology

variable {P : PD} {o : P.Orientation} {D : PlaneDiagram 1} {comp : P.Dart → Fin 1}
  {par : P.Dart → ℝ}

/-- **The traversal of a knot diagram.**  The outgoing darts of its code, each followed by the
dart opposite to the end of its arc. -/
theorem exists_traversal (h : P.IsMarking o D comp par) (hc : 0 < P.numCrossings) :
    ∃ (m : ℕ) (_ : NeZero m) (d : Fin m → P.Dart), m = 2 * P.numCrossings ∧
      (∀ t, o.out (d t) = true) ∧ (∀ t, P.edge (d t) = P.opp (d (t + 1))) ∧
      Function.Bijective fun x : Fin m × Bool => if x.2 then d x.1 else P.edge (d x.1) := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, o.out a = false := by
    cases hb : o.out (⟨0, hc⟩, 0)
    · exact ⟨_, hb⟩
    · exact ⟨P.opp (⟨0, hc⟩, 0), by rw [o.out_opp, hb]; rfl⟩
  obtain ⟨-, -, -, -, hsurj⟩ := h.exists_walk_lift ha
  set m := 2 * P.numCrossings
  have : NeZero m := ⟨by omega⟩
  set w : ℕ → P.Dart := fun i => (nextPass P)^[i] a with hw
  have hwout : ∀ i, o.out (w i) = false := fun i => out_iterate_nextPass o ha i
  have hinj : Function.Injective fun t : Fin m => w t := by
    have hs : Function.Surjective
        (fun t : Fin m => (⟨w t, hwout t⟩ : {d : P.Dart // o.out d = false})) := fun d => by
      obtain ⟨i, hi, e⟩ := hsurj d.1 d.2
      exact ⟨⟨i, hi⟩, Subtype.ext e⟩
    have hcard : Fintype.card (Fin m) = Fintype.card {d : P.Dart // o.out d = false} := by
      rw [Fintype.card_fin, Fintype.card_subtype, card_filter_out_eq_false]
    intro t t' e
    exact ((Fintype.bijective_iff_surjective_and_card _).2 ⟨hs, hcard⟩).1 (Subtype.ext e)
  have hstep : ∀ i, w (i + 1) = nextPass P (w i) := fun i =>
    Function.iterate_succ_apply' _ _ _
  have hwm : w m = w 0 := by
    obtain ⟨i, hi, e⟩ := hsurj _ (hwout m)
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact e.symm
    · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have e' : w i = w (m - 1) := by
        apply (nextPass P).injective
        rw [← hstep, ← hstep, show m - 1 + 1 = m by omega]
        exact e
      have := congrArg Fin.val (@hinj ⟨i, by omega⟩ ⟨m - 1, by omega⟩ e')
      simp only at this
      omega
  have hsucc : ∀ t : Fin m, w (t.val + 1) = w (t + 1 : Fin m).val := by
    intro t
    rcases lt_or_eq_of_le (show t.val + 1 ≤ m from t.isLt) with g | g
    · rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt g]
    · rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, g, Nat.mod_self, hwm]
  have hopp : ∀ x, P.opp (P.opp x) = x := fun x => by
    simp [PD.opp, show (2 : ZMod 4) + 2 = 0 from rfl, add_assoc]
  have hedge : ∀ t : Fin m, P.edge (P.opp (w t)) = P.opp (P.opp (w (t + 1 : Fin m).val)) := by
    intro t
    rw [hopp, ← hsucc]
    exact (Function.iterate_succ_apply' (nextPass P) t.val a).symm
  refine ⟨m, inferInstance, fun t => P.opp (w t), rfl, fun t => by rw [o.out_opp, hwout]; rfl,
    hedge, ?_, fun x => ?_⟩
  · rintro ⟨t, b⟩ ⟨t', b'⟩ e
    cases b <;> cases b' <;> simp only [Bool.false_eq_true, if_false, if_true] at e
    · rw [hedge, hedge, hopp, hopp] at e
      rw [add_right_cancel (hinj e)]
    · exact absurd (congrArg o.out e) (by simp [o.out_edge, o.out_opp, hwout])
    · exact absurd (congrArg o.out e) (by simp [o.out_edge, o.out_opp, hwout])
    · rw [hinj (P.oppPerm.injective e)]
  · cases hb : o.out x
    · obtain ⟨i, hi, rfl⟩ := hsurj x hb
      refine ⟨(⟨i, hi⟩ - 1, false), ?_⟩
      show P.edge (P.opp (w (⟨i, hi⟩ - 1 : Fin m).val)) = w i
      rw [hedge, hopp, sub_add_cancel]
    · obtain ⟨i, hi, e⟩ := hsurj (P.opp x) (by rw [o.out_opp, hb]; rfl)
      refine ⟨(⟨i, hi⟩, true), ?_⟩
      simp only [if_true, hw]
      rw [e, hopp]

end LowDimensionalTopology
