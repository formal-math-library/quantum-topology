/-
A curl of an alternating code splits off as a connected summand with one crossing.
-/
import Canon.Lemmas.Diagram.ConnectSumSplit
import Canon.Lemmas.Diagram.PrimeAlternating

/-!
# Splitting off a curl

An arc from a crossing back to it joins, in an alternating code, neighbouring ends.  The other two
ends of the crossing then lie between the same two regions, and cutting their arcs leaves the
crossing on one side.

* `Diagram.PD.exists_iso_connectSum_of_curl`: the splitting.
-/

namespace Diagram

namespace PD

variable {D : PD}

/-- In an alternating code an arc from a crossing back to it runs between neighbouring ends. -/
theorem IsAlternating.edge_eq_rot_of_fst_eq (h : D.IsAlternating) {d : D.Dart}
    (hd : (D.edge d).1 = d.1) : D.edge d = D.rot d ∨ D.edge (D.edge d) = D.rot (D.edge d) := by
  obtain ⟨c, i⟩ := d
  obtain ⟨j, hj⟩ : ∃ j, D.edge (c, i) = (c, j) := ⟨(D.edge (c, i)).2, Prod.ext hd rfl⟩
  have hov := h (c, i)
  rw [hj, D.isOver_eq, D.isOver_eq] at hov
  rcases (by decide : ∀ (b : Bool) (x y : ZMod 4),
      (decide (y = 1 ∨ y = 3) == b) = !((decide (x = 1 ∨ x = 3)) == b) →
        y = x + 1 ∨ x = y + 1) _ i j hov with e | e
  · exact Or.inl (by rw [hj, e]; rfl)
  · refine Or.inr ?_
    rw [D.edge_edge, hj, e]
    rfl

/-- **A curl is a summand.**  A connected alternating code with at least two crossings and an arc
from a crossing back to it is, up to a relabelling, the connected sum of a connected code with one
crossing less and a connected code with one crossing. -/
theorem exists_iso_connectSum_of_curl (hc : D.IsConnected) (ha : D.IsAlternating)
    (h2 : 2 ≤ D.numCrossings) (d : D.Dart) (h : (D.edge d).1 = d.1) :
    ∃ (A B : PD) (a : A.Dart) (b : B.Dart), A.IsConnected ∧ B.IsConnected ∧
      A.numCrossings + 1 = D.numCrossings ∧ B.numCrossings = 1 ∧
      (A.connectSum a B b).Iso D := by
  have hpieces : D.numPieces ≤ 1 := by
    have := D.isConnected_iff_numPieces_add_loops.1 hc
    omega
  obtain ⟨c, i, hi⟩ : ∃ (c : D.Crossing) (i : ZMod 4), D.edge (c, i) = (c, i + 1) := by
    rcases ha.edge_eq_rot_of_fst_eq h with e | e
    exacts [⟨d.1, d.2, e⟩, ⟨_, _, e⟩]
  have hi' : D.edge (c, i + 1) = (c, i) := by rw [← hi, D.edge_edge]
  have hthird : D.edge (c, i + 2) ≠ (c, i + 3) := fun e => by
    have e' : D.edge (c, i + 3) = (c, i + 2) := by rw [← e, D.edge_edge]
    have := numCrossings_le_one_of_forall_edge hpieces (c := c) fun l => by
      obtain rfl | rfl | rfl | rfl :=
        (by decide : ∀ a b : ZMod 4, b = a ∨ b = a + 1 ∨ b = a + 2 ∨ b = a + 3) i l
      all_goals simp [hi, hi', e, e']
    omega
  have hx : D.nextCorner (c, i) = (c, i + 2) := by
    rw [nextCorner_apply, hi]
    simp [rot, add_assoc]
    rfl
  have hy : D.nextCorner (D.edge (c, i + 3)) = (c, i) := by
    rw [nextCorner_edge]
    refine Prod.ext rfl ?_
    exact (by decide : ∀ a : ZMod 4, a + 3 + 1 = a) i
  have hpair : D.IsArcPair (D.edge (c, i + 3)) (c, i + 2) := by
    refine ⟨fun e => hthird (by rw [← e, D.edge_edge]), ?_, ?_⟩
    · have h1 := Equiv.Perm.sameCycle_apply_right.2
        (Equiv.Perm.SameCycle.refl D.nextCorner (D.edge (c, i + 3)))
      rw [hy] at h1
      have h2 := Equiv.Perm.sameCycle_apply_right.2 h1
      rwa [hx] at h2
    · rw [D.edge_edge]
      have h1 : D.nextCorner (D.edge (c, i + 2)) = (c, i + 3) := by
        rw [nextCorner_edge]
        exact Prod.ext rfl (by simp [rot, add_assoc]; rfl)
      exact h1 ▸ Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _)
  obtain ⟨A, B, a, b, hA, hB, -, -, e, r, hv, hva, hvb⟩ := hpair.exists_isIsoVia_connectSum hc
  have hBn : B.numCrossings = 1 := by
    -- all arcs at the crossing of `b` return to it
    have hval : ∀ x, hv.dartEquiv (sumInr a b x) = ((hv.dartEquiv (sumInr a b x)).1,
        x.2 + r (Fin.natAdd A.numCrossings x.1)) := fun x => rfl
    have hcb : e (Fin.natAdd A.numCrossings b.1) = c := congrArg Prod.fst hvb
    have hbb : B.edge b = B.rot b := by
      have h1 : hv.dartEquiv (sumInr a b (B.edge b)) = (c, i + 3) := by
        rw [← connectSum_edge_sumInl_self (a := a) (b := b), ← hv.edge_dartEquiv, hva, D.edge_edge]
      have h2 : hv.dartEquiv (sumInr a b (B.rot b)) = (c, i + 3) := by
        rw [← rot_sumInr, ← hv.rot_dartEquiv, hvb]
        simp [rot, add_assoc]
        rfl
      exact sumInr_injective (hv.dartEquiv.injective (h1.trans h2.symm))
    have hsurj : ∀ l : ZMod 4, ∃ j, hv.dartEquiv (sumInr a b (b.1, j)) = (c, l) := fun l =>
      ⟨l - r (Fin.natAdd A.numCrossings b.1), Prod.ext hcb (sub_add_cancel _ _)⟩
    have hle := numCrossings_le_one_of_forall_edge (D := B) (c := b.1) (by
      have := B.isConnected_iff_numPieces_add_loops.1 hB
      omega) fun j => by
      obtain ⟨l, hl⟩ : ∃ l, hv.dartEquiv (sumInr a b (b.1, j)) = (c, l) :=
        ⟨_, (hval _).trans (Prod.ext hcb rfl)⟩
      by_cases j1 : ((b.1, j) : B.Dart) = b
      · rw [j1, hbb]; rfl
      by_cases j2 : ((b.1, j) : B.Dart) = B.edge b
      · rw [j2, B.edge_edge]
      obtain ⟨l', hll'⟩ : ∃ l', D.edge (c, l) = (c, l') := by
        obtain rfl | rfl | rfl | rfl :=
          (by decide : ∀ a b : ZMod 4, b = a ∨ b = a + 1 ∨ b = a + 2 ∨ b = a + 3) i l
        · exact ⟨_, hi⟩
        · exact ⟨_, hi'⟩
        · exact absurd (sumInr_injective (hv.dartEquiv.injective (hl.trans hvb.symm))) j1
        · refine absurd (sumInr_injective (hv.dartEquiv.injective (hl.trans ?_))) j2
          rw [hbb, ← rot_sumInr, ← hv.rot_dartEquiv, hvb]
          simp [rot, add_assoc]
          rfl
      obtain ⟨j', hj'⟩ := hsurj l'
      have h1 : hv.dartEquiv (sumInr a b (B.edge (b.1, j))) = (c, l') := by
        rw [← connectSum_edge_sumInr_of_ne j1 j2, ← hv.edge_dartEquiv, hl, hll']
      have h3 : B.edge (b.1, j) = (b.1, j') :=
        sumInr_injective (hv.dartEquiv.injective (h1.trans hj'.symm))
      exact (congrArg Prod.fst h3 :)
    have := b.1.pos
    omega
  have hn := hv.numCrossings_eq
  rw [connectSum_numCrossings] at hn
  exact ⟨A, B, a, b, hA, hB, by omega, hBn, (iso_iff _ _).2 ⟨e, r, hv⟩⟩

end PD

end Diagram
