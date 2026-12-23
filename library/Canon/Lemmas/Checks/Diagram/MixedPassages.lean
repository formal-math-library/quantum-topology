/-
Mixed crossings along the circles of a resolution.
-/
import Canon.Diagram.Circle
import Canon.Diagram.MixedCrossing

/-!
# Mixed crossings along the circles of a resolution

A circle of a resolved diagram passes a crossing along an arc that joins an end of the overcrossing
strand to an end of the undercrossing strand.  At a mixed crossing it changes from one component of
the link to another one, at the other crossings it stays on its component.  For a link with two
components a circle therefore passes mixed crossings an even number of times, which is why the
deformed differential of Batson and Seed has square zero modulo `2`.

## Main results

* `Checks.MixedPassages.sum_overComponent_add_underComponent`: a label of the components adds up to
  zero modulo `2` along every circle.
* `Checks.MixedPassages.even_card_isMixedCrossing`: the parity for links with two components.
-/

open Finset Diagram Diagram.PD

namespace Checks.MixedPassages

variable (D : PD) (s : D.State)

/-- A resolution arc joins the two strands of its crossing. -/
theorem isOver_smooth_eq_not (d : D.Dart) : D.isOver (D.smooth s d) = !D.isOver d := by
  unfold smooth
  split_ifs
  · exact D.isOver_rot d.1 d.2
  · exact D.isOver_sub_one d.1 d.2

/-- The component through an end of the overcrossing strand. -/
theorem componentOf_of_isOver {d : D.Dart} (h : D.isOver d = true) :
    D.componentOf d = D.overComponent d.1 := by
  obtain ⟨c, i⟩ := d
  have h1 : ∀ i : ZMod 4, D.componentOf (c, i + 2) = D.componentOf (c, i) := fun i =>
    congrArg Sum.inl (Quotient.sound (Relation.EqvGen.symm _ _ (.rel _ _ (Or.inr rfl))))
  rw [D.isOver_eq] at h
  unfold overComponent
  obtain rfl | rfl | rfl | rfl :=
    (by decide : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) i
  all_goals cases ho : D.oddOver c <;> rw [ho] at h
  all_goals first | rfl | exact h1 0 | exact h1 1 | exact absurd h (by decide)

/-- The component through an end of the undercrossing strand. -/
theorem componentOf_of_isOver_eq_false {d : D.Dart} (h : D.isOver d = false) :
    D.componentOf d = D.underComponent d.1 := by
  obtain ⟨c, i⟩ := d
  have h1 : ∀ i : ZMod 4, D.componentOf (c, i + 2) = D.componentOf (c, i) := fun i =>
    congrArg Sum.inl (Quotient.sound (Relation.EqvGen.symm _ _ (.rel _ _ (Or.inr rfl))))
  rw [D.isOver_eq] at h
  unfold underComponent
  obtain rfl | rfl | rfl | rfl :=
    (by decide : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) i
  all_goals cases ho : D.oddOver c <;> rw [ho] at h
  all_goals first | rfl | exact h1 0 | exact h1 1 | exact absurd h (by decide)

variable {D s}

/-- **Labels along a circle.** Each resolution arc is named by its end on the overcrossing strand.
For every labelling of the components by residues modulo `2`, the labels of the two strands, added
up over the resolution arcs of one circle, give zero. -/
theorem sum_overComponent_add_underComponent (f : D.Component → ZMod 2) (C : D.Circle s) :
    ∑ d : D.Dart with D.isOver d = true ∧ D.dartCircle s d = C,
      (f (D.overComponent d.1) + f (D.underComponent d.1)) = 0 := by
  have h2 : ∀ a : ZMod 2, a + a = 0 := CharTwo.add_self_eq_zero
  have hsm : ∀ d : D.Dart, (D.smooth s d).1 = d.1 := fun d => by
    unfold smooth
    split_ifs <;> rfl
  -- the arcs of the diagram join ends of one component
  have h1 : ∑ d : D.Dart with D.dartCircle s d = C, f (D.componentOf d) = 0 := by
    refine sum_involution (fun d _ => D.edge d) (fun d _ => ?_) (fun d _ _ => D.edge_ne d)
      (fun d hd => ?_) fun d _ => D.edge_edge d
    · have h3 : D.componentOf (D.edge d) = D.componentOf d :=
        congrArg Sum.inl (Quotient.sound (Relation.EqvGen.symm _ _ (.rel _ _ (Or.inl rfl))))
      rw [h3, h2]
    · rw [mem_filter] at hd ⊢
      exact ⟨mem_univ _, (D.dartCircle_edge s d).trans hd.2⟩
  rw [← sum_filter_add_sum_filter_not _ (fun d : D.Dart => D.isOver d = true), filter_filter,
    filter_filter] at h1
  rw [sum_add_distrib, ← h1]
  refine congrArg₂ (fun a b : ZMod 2 => a + b) ?_ ?_
  · refine sum_congr (by simp only [and_comm]) fun d hd => ?_
    rw [componentOf_of_isOver D (mem_filter.1 hd).2.2]
  · refine sum_nbij' (D.smooth s) (D.smooth s) (fun d hd => ?_) (fun d hd => ?_)
      (fun d _ => D.smooth_involutive s d) (fun d _ => D.smooth_involutive s d) fun d hd => ?_
    · obtain ⟨-, hd, hC⟩ := mem_filter.1 hd
      exact mem_filter.2 ⟨mem_univ _, (D.dartCircle_smooth s d).trans hC, by
        rw [isOver_smooth_eq_not, hd]; decide⟩
    · obtain ⟨-, hC, hd⟩ := mem_filter.1 hd
      exact mem_filter.2 ⟨mem_univ _, by rw [isOver_smooth_eq_not]; simpa using hd,
        (D.dartCircle_smooth s d).trans hC⟩
    · rw [componentOf_of_isOver_eq_false D (by
        rw [isOver_smooth_eq_not, (mem_filter.1 hd).2.1]; rfl), hsm]

/-- **Mixed crossings come in pairs.** In a diagram of a link with two components every circle of
every resolution passes mixed crossings an even number of times. -/
theorem even_card_isMixedCrossing (hD : Fintype.card D.Component = 2) (C : D.Circle s) :
    Even #{d : D.Dart | (D.isOver d = true ∧ D.dartCircle s d = C) ∧ D.IsMixedCrossing d.1} := by
  obtain ⟨e⟩ : Nonempty (D.Component ≃ ZMod 2) :=
    Fintype.card_eq.1 (hD.trans (ZMod.card 2).symm)
  have h1 := sum_overComponent_add_underComponent e C
  have h2 : ∀ a b : ZMod 2, a + b = if a ≠ b then 1 else 0 := by decide
  simp_rw [h2, e.injective.ne_iff] at h1
  rw [← sum_filter, filter_filter, sum_const, nsmul_one] at h1
  exact (ZMod.natCast_eq_zero_iff_even).1 h1

end Checks.MixedPassages
