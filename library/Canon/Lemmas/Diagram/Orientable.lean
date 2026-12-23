import Canon.Lemmas.Diagram.CircleCount

/-!
# Every diagram code can be oriented

Following a component of a diagram code in one direction never leads back to the same arc in the
opposite direction, so the two directions of each component are different cycles of the
permutation that passes along an arc and then across a crossing.  Choosing one cycle out of each
such pair gives an orientation.
-/

namespace Diagram

namespace PD

/-- Every diagram code has an orientation. -/
theorem nonempty_orientation (D : PD) : Nonempty D.Orientation := by
  classical
  let f : Equiv.Perm D.Dart := D.oppPerm * D.edgePerm
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient (Equiv.Perm.SameCycle.setoid f))
  let c : D.Dart → Fin m := fun d => e (Quotient.mk _ d)
  have hc : ∀ d d', c d = c d' ↔ f.SameCycle d d' := fun d d' =>
    e.apply_eq_iff_eq.trans Quotient.eq
  have hne : ∀ d, c (D.edge d) ≠ c d := fun d h =>
    StateCircles.not_sameCycle_alpha (α := D.edgePerm) (τ := D.oppPerm) D.edge_edge D.edge_ne
      D.opp_opp D.opp_ne d ((hc _ _).1 h).symm
  have hopp : ∀ d, c (D.opp d) = c (D.edge d) := fun d =>
    (hc _ _).2 ⟨-1, by
      rw [zpow_neg_one, Equiv.Perm.inv_eq_iff_eq]
      show D.opp d = D.opp (D.edge (D.edge d))
      rw [D.edge_edge]⟩
  have hedge : ∀ d, c (D.edge (D.opp d)) = c d := fun d =>
    (hc _ _).2 ⟨1, by
      rw [zpow_one]
      show D.opp (D.edge (D.edge (D.opp d))) = d
      rw [D.edge_edge, D.opp_opp]⟩
  refine ⟨{ out := fun d => decide (c d < c (D.edge d))
            out_edge := fun d => ?_
            out_opp := fun d => ?_
            loopDir := fun _ => false }⟩
  · rw [D.edge_edge]
    by_cases h : c d < c (D.edge d)
    · simp [h, not_lt.2 h.le]
    · simp [h, lt_of_le_of_ne (not_lt.1 h) (hne d)]
  · rw [hopp, hedge]
    by_cases h : c d < c (D.edge d)
    · simp [h, not_lt.2 h.le]
    · simp [h, lt_of_le_of_ne (not_lt.1 h) (hne d)]

end PD

end Diagram
