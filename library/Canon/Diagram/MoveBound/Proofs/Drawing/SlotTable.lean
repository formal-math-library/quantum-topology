/-
The table of passages of a traversal.
-/
import Canon.Diagram.Basic
import Mathlib.Logic.Equiv.Basic

/-!
# Slots of a traversal

A traversal of a code numbers the passages through its crossings; every dart lies on one passage.

## Main results

* `LowDimensionalTopology.exists_slot`: the number of the passage of a dart.
-/

open Diagram

noncomputable section

namespace LowDimensionalTopology

/-- **The passage of a dart.** -/
theorem exists_slot {P : PD} {o : P.Orientation} {m : ℕ} [NeZero m] {d : Fin m → P.Dart}
    (hout : ∀ t, o.out (d t) = true) (hedge : ∀ t, P.edge (d t) = P.opp (d (t + 1)))
    (hbij : Function.Bijective fun x : Fin m × Bool => if x.2 then d x.1 else P.edge (d x.1)) :
    ∃ slot : P.Dart → Fin m,
      (∀ x, x = d (slot x) ∧ o.out x = true ∨ x = P.opp (d (slot x)) ∧ o.out x = false) ∧
      (∀ t, slot (d t) = t ∧ slot (P.opp (d t)) = t) ∧ (∀ x, slot (P.opp x) = slot x) ∧
      ∀ x, (d (slot x)).1 = x.1 := by
  obtain ⟨E, hE⟩ : ∃ E : Fin m × Bool ≃ P.Dart, ∀ x, E x = if x.2 then d x.1 else P.edge (d x.1) :=
    ⟨Equiv.ofBijective _ hbij, fun _ => rfl⟩
  let slot : P.Dart → Fin m := fun x => if (E.symm x).2 then (E.symm x).1 else (E.symm x).1 + 1
  have hoppopp : ∀ x, P.opp (P.opp x) = x := fun x => by
    simp [PD.opp, show (2 : ZMod 4) + 2 = 0 from rfl, add_assoc]
  have hx : ∀ x, x = d (slot x) ∧ o.out x = true ∨ x = P.opp (d (slot x)) ∧ o.out x = false := by
    intro x
    obtain ⟨⟨t, b⟩, rfl⟩ := E.surjective x
    simp only [slot, E.symm_apply_apply]
    cases b <;> simp only [hE, if_true, Bool.false_eq_true, if_false]
    · exact Or.inr ⟨hedge t, by rw [o.out_edge, hout]; rfl⟩
    · exact Or.inl ⟨trivial, hout t⟩
  have hd_inj : Function.Injective d := fun t t' h => by
    simpa using congrArg Prod.fst (hbij.1 (a₁ := (t, true)) (a₂ := (t', true)) (by simpa using h))
  have hslot : ∀ t, slot (d t) = t ∧ slot (P.opp (d t)) = t := by
    intro t
    refine ⟨?_, ?_⟩
    · rcases hx (d t) with ⟨e, -⟩ | ⟨-, e⟩
      · exact (hd_inj e).symm
      · rw [hout] at e; simp at e
    · rcases hx (P.opp (d t)) with ⟨-, e⟩ | ⟨e, -⟩
      · rw [o.out_opp, hout] at e; simp at e
      · exact (hd_inj (P.oppPerm.injective e)).symm
  have hslot_opp : ∀ x, slot (P.opp x) = slot x := fun x => by
    rcases hx x with ⟨e, -⟩ | ⟨e, -⟩
    · conv_lhs => rw [e]
      exact (hslot _).2
    · conv_lhs => rw [e, hoppopp]
      exact (hslot _).1
  have hfst : ∀ x, (d (slot x)).1 = x.1 := fun x => by
    rcases hx x with ⟨e, -⟩ | ⟨e, -⟩
    · conv_rhs => rw [e]
    · conv_rhs => rw [e]
      rfl
  exact ⟨slot, hx, hslot, hslot_opp, hfst⟩

end LowDimensionalTopology
