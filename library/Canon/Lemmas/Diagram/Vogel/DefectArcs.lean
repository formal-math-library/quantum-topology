/-
The two arcs of a defect do not separate the code.
-/
import Canon.Lemmas.Diagram.Vogel.PushedCode

/-!
# The arcs of a defect do not separate

The Seifert circle through one of two arcs that run the same way on different circles leads from
one end of this arc to the other and does not use the other arc.  So the ends of each of the two
arcs of a defect are joined through other arcs.

## Main results

* `Diagram.PD.joined_of_not_sameCycle`: the ends of an arc are joined avoiding a parallel arc
  of another Seifert circle.
* `Diagram.PD.IsDefectPair.joined_left`, `Diagram.PD.IsDefectPair.joined_right`: the crossings at
  the two ends of either arc are joined through the arcs other than these two.
-/

namespace Diagram

namespace PD

/-- The crossings at the ends of an arc are joined through the other arcs of its Seifert circle,
which avoid every arc that runs the same way on another circle. -/
theorem joined_of_not_sameCycle {D : PD} {o : D.Orientation} {x e : D.Dart}
    (hout : o.out x = o.out e) (hne : ¬ (D.seifertPerm o).SameCycle x e) :
    Relation.EqvGen (fun c c' : D.Crossing => ∃ d : D.Dart, d.1 = c ∧ (D.edge d).1 = c' ∧
        d ≠ x ∧ d ≠ D.edge x ∧ d ≠ e ∧ d ≠ D.edge e) x.1 (D.edge x).1 := by
  classical
  set S := D.seifertPerm o
  have hfst : ∀ w, (S w).1 = (D.edge w).1 := fun w => by
    rw [seifertPerm_apply]
    unfold smooth
    split_ifs <;> rfl
  have hperiod : x ∈ Function.periodicPts S := S.injective.mem_periodicPts x
  have hm := Function.minimalPeriod_pos_of_mem_periodicPts hperiod
  set m := Function.minimalPeriod (⇑S) x
  have hwm : S^[m] x = x := Function.iterate_minimalPeriod
  have hout' : ∀ n, o.out (S^[n] x) = o.out x := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', out_seifertPerm, ih]
  have key : ∀ n, n + 1 ≤ m → Relation.EqvGen (fun c c' : D.Crossing => ∃ d : D.Dart,
      d.1 = c ∧ (D.edge d).1 = c' ∧ d ≠ x ∧ d ≠ D.edge x ∧ d ≠ e ∧ d ≠ D.edge e)
      (D.edge x).1 (S^[n + 1] x).1 := by
    intro n hn
    induction n with
    | zero => rw [Function.iterate_one, hfst]; exact Relation.EqvGen.refl _
    | succ n ih =>
      refine Relation.EqvGen.trans _ _ _ (ih (by omega)) ?_
      rw [Function.iterate_succ_apply' _ (n + 1), hfst]
      refine Relation.EqvGen.rel _ _ ⟨_, rfl, rfl, fun hx => ?_, fun hx => ?_, fun he => ?_,
        fun he => ?_⟩
      · exact absurd (Function.IsPeriodicPt.minimalPeriod_le (n := n + 1) (by omega) hx)
          (by omega)
      · have := hout' (n + 1)
        rw [hx, o.out_edge] at this
        exact Bool.not_ne_self _ this
      · exact hne ⟨(n + 1 : ℕ), by rw [zpow_natCast, Equiv.Perm.coe_pow]; exact he⟩
      · have := hout' (n + 1)
        rw [he, o.out_edge, ← hout] at this
        exact Bool.not_ne_self _ this
  have h1 := key (m - 1) (by omega)
  rw [Nat.sub_add_cancel hm, hwm] at h1
  exact Relation.EqvGen.symm _ _ h1

namespace IsDefectPair

variable {D : PD} {o : D.Orientation} {x e : D.Dart}

/-- The two arcs of a defect play the same part. -/
theorem symm (h : D.IsDefectPair o x e) : D.IsDefectPair o e x :=
  ⟨h.1.symm, h.2.1.symm, fun hs => h.2.2 hs.symm⟩

/-- The crossings at the ends of the first arc of a defect are joined through other arcs. -/
theorem joined_left (h : D.IsDefectPair o x e) :
    Relation.EqvGen (fun c c' : D.Crossing => ∃ d : D.Dart, d.1 = c ∧ (D.edge d).1 = c' ∧
        d ≠ x ∧ d ≠ D.edge x ∧ d ≠ e ∧ d ≠ D.edge e) x.1 (D.edge x).1 :=
  joined_of_not_sameCycle h.2.1 h.2.2

/-- The crossings at the ends of the second arc of a defect are joined through other arcs. -/
theorem joined_right (h : D.IsDefectPair o x e) :
    Relation.EqvGen (fun c c' : D.Crossing => ∃ d : D.Dart, d.1 = c ∧ (D.edge d).1 = c' ∧
        d ≠ x ∧ d ≠ D.edge x ∧ d ≠ e ∧ d ≠ D.edge e) e.1 (D.edge e).1 :=
  h.symm.joined_left.mono fun _ _ ⟨d, h1, h2, a, b, c, k⟩ => ⟨d, h1, h2, c, k, a, b⟩

end IsDefectPair

end PD

end Diagram
