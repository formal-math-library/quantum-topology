/-
Pulling the strands of a diagram straight through one crossing.
-/
import Canon.Diagram.Reidemeister
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Diagram.DetachSmooth

/-!
# Pulling the strands of a diagram straight through one crossing

The arcs that `Diagram.PD.straightened` gives for a single crossing `c` are found by following the
strands: an arc that ends at a dart of `c` goes on along the arc that leaves `c` at the opposite
dart.  A strand through `c` closes up into a circle without crossings exactly when all arcs from
`c` lead back to `c`.

## Main results

* `Diagram.PD.straightened_singleton`: the arcs away from `c`.
* `Diagram.PD.closedStrands_singleton_eq_ite`: the number of strands that close up.
-/

namespace Diagram

namespace PD

/-- On a diagram on the sphere no arc joins two opposite darts of a crossing: the two darts lie
on faces of different colours of a checkerboard colouring. -/
theorem edge_ne_opp (D : PD) (d : D.Dart) : D.edge d ≠ D.opp d := by
  obtain ⟨χ, h1, h2⟩ := D.isPlanar.exists_checkerboard
  intro he
  have h3 := D.checkerboard_opp h1 h2 d
  rw [← he, h2] at h3
  cases hχ : χ d <;> simp [hχ] at h3

/-- A path that arrives at a dart of the crossing `c` goes straight across `c` and on along the arc
that leaves there; any other dart is left as it is. -/
def goStraight (D : PD) (c : D.Crossing) (d : D.Dart) : D.Dart :=
  if d.1 = c then D.edge (D.opp d) else d

/-- A path that starts off the crossing `c` passes `c` at most twice. -/
theorem fst_goStraight_goStraight_edge_ne (D : PD) {c : D.Crossing} {d : D.Dart} (hd : d.1 ≠ c) :
    (D.goStraight c (D.goStraight c (D.edge d))).1 ≠ c := by
  have hn : ∀ x : D.Dart, x.1 ≠ c → D.goStraight c x = x := fun x hx => if_neg hx
  have hp : ∀ a, D.goStraight c (c, a) = D.edge (c, a + 2) := fun a => if_pos rfl
  by_cases h1 : (D.edge d).1 = c
  · obtain ⟨a, ha⟩ : ∃ a, D.edge d = (c, a) := ⟨(D.edge d).2, Prod.ext h1 rfl⟩
    rw [ha, hp]
    by_cases h2 : (D.edge (c, a + 2)).1 = c
    · obtain ⟨b, hb⟩ : ∃ b, D.edge (c, a + 2) = (c, b) := ⟨(D.edge (c, a + 2)).2, Prod.ext h2 rfl⟩
      rw [hb, hp]
      intro h3
      obtain ⟨k, hk⟩ : ∃ k, D.edge (c, b + 2) = (c, k) := ⟨(D.edge (c, b + 2)).2, Prod.ext h3 rfl⟩
      have ea : D.edge (c, a) = d := by rw [← ha, D.edge_edge]
      have eb : D.edge (c, b) = (c, a + 2) := by rw [← hb, D.edge_edge]
      have ek : D.edge (c, k) = (c, b + 2) := by rw [← hk, D.edge_edge]
      have hA : ∀ i, D.edge (c, a) ≠ (c, i) := fun i h => hd (by rw [← ea, h])
      have n1 : b ≠ a := fun h => hA _ (h ▸ eb)
      have n2 : b ≠ a + 2 := fun h => D.edge_ne _ (h ▸ eb)
      have n3 : k ≠ a := fun h => hA _ (h ▸ ek)
      have n4 : k ≠ b + 2 := fun h => D.edge_ne _ (h ▸ ek)
      have key : ∀ a b k : ZMod 4, b ≠ a → b ≠ a + 2 → k ≠ a → k ≠ b + 2 → k = a + 2 ∨ k = b := by
        decide
      have h22 : ∀ a : ZMod 4, a ≠ a + 2 := by decide
      rcases key a b k n1 n2 n3 n4 with rfl | rfl
      · exact h22 b (congrArg Prod.snd (hb.symm.trans ek))
      · exact n1 (add_right_cancel (congrArg Prod.snd (eb.symm.trans ek))).symm
    · rw [hn _ h2]
      exact h2
  · rw [hn _ h1, hn _ h1]
    exact h1

/-- Away from `c`, the arcs after the strands through `c` have been pulled straight are found by
following an arc and going straight across `c`, at most twice. -/
theorem straightened_singleton (D : PD) (c : D.Crossing) {d : D.Dart} (hd : d.1 ≠ c) :
    D.straightened [c] d = D.goStraight c (D.goStraight c (D.edge d)) := by
  have hp : ∀ a, D.goStraight c (c, a) = D.edge (c, a + 2) := fun a => if_pos rfl
  have hn : ∀ x : D.Dart, x.1 ≠ c → D.goStraight c x = x := fun x hx => if_neg hx
  have hoff : ∀ x : D.Dart, x.1 ≠ c → ∀ i, x ≠ (c, i) := fun x hx i h => hx (by rw [h])
  have hc : ∀ i i' : ZMod 4, i ≠ i' → ((c, i) : D.Dart) ≠ (c, i') := fun i i' h h' =>
    h (congrArg Prod.snd h')
  have he₁ : ∀ x, detach D.edge (c, 0) (c, 2) (detach D.edge (c, 0) (c, 2) x) = x :=
    fun x => detach_involutive D.edge_edge _ _ x
  have hne₁ : ∀ x, detach D.edge (c, 0) (c, 2) x ≠ x := fun x => detach_ne D.edge_ne _ _ x
  -- the strand through the darts `0` and `2`
  have r0 : ∀ x i, D.edge x = (c, i) → (i = 0 ∨ i = 2) →
      detach D.edge (c, 0) (c, 2) x = D.edge (c, i + 2) := fun x i h hi => by
    rw [detach_of_apply_eq D.edge_edge D.edge_ne D.opp_opp (hc 0 2 (by decide)) rfl
      (by rw [h]; exact hi.imp (fun h => by rw [h]) fun h => by rw [h]), h]
    rfl
  have r0' : ∀ x, x ≠ (c, 0) → x ≠ (c, 2) → D.edge x ≠ (c, 0) → D.edge x ≠ (c, 2) →
      detach D.edge (c, 0) (c, 2) x = D.edge x := fun x => detach_of_apply_ne D.edge_edge
  -- the strand through the darts `1` and `3`
  have r1 : ∀ i, detach D.edge (c, 0) (c, 2) d = (c, i) → (i = 1 ∨ i = 3) →
      D.straightened [c] d = detach D.edge (c, 0) (c, 2) (c, i + 2) := fun i h hi => by
    refine (detach_of_apply_eq he₁ hne₁ D.opp_opp (hc 1 3 (by decide)) rfl
      (by rw [h]; exact hi.imp (fun h => by rw [h]) fun h => by rw [h])).trans ?_
    rw [h]
    rfl
  have r1' : detach D.edge (c, 0) (c, 2) d ≠ (c, 1) → detach D.edge (c, 0) (c, 2) d ≠ (c, 3) →
      D.straightened [c] d = detach D.edge (c, 0) (c, 2) d :=
    detach_of_apply_ne he₁ (hoff d hd 1) (hoff d hd 3)
  by_cases hx : (D.edge d).1 = c
  · obtain ⟨a, ha⟩ : ∃ a, D.edge d = (c, a) := ⟨(D.edge d).2, Prod.ext hx rfl⟩
    have ea : D.edge (c, a) = d := by rw [← ha, D.edge_edge]
    have na : ∀ i, D.edge (c, i) ≠ (c, a) := fun i h => hd (by rw [← ea, ← h, D.edge_edge])
    rw [ha, hp]
    have k : ∀ a : ZMod 4, (a = 0 ∨ a = 2) ∨ ((a = 1 ∨ a = 3) ∧ a ≠ 0 ∧ a ≠ 2 ∧ a + 2 ≠ 0 ∧
      a + 2 ≠ 2) := by decide
    by_cases hy : (D.edge (c, a + 2)).1 = c
    · obtain ⟨b, hb⟩ : ∃ b, D.edge (c, a + 2) = (c, b) := ⟨(D.edge (c, a + 2)).2, Prod.ext hy rfl⟩
      have n1 : b ≠ a := fun h => na _ (h ▸ hb)
      have n2 : b ≠ a + 2 := fun h => D.edge_ne _ (hb.trans (by rw [h]))
      have n3 : ∀ i, i = a ∨ i = a + 2 → D.edge (c, b + 2) ≠ (c, i) := by
        rintro i (rfl | rfl) h
        · exact na _ h
        · have := congrArg D.edge h
          rw [D.edge_edge, hb] at this
          have k2 : ∀ b : ZMod 4, b + 2 ≠ b := by decide
          exact k2 b (congrArg Prod.snd this)
      rw [hb, hp]
      have k' : ∀ a b : ZMod 4, b ≠ a → b ≠ a + 2 → (a = 0 ∨ a = 2) → (b = 1 ∨ b = 3) ∧
          b + 2 ≠ 0 ∧ b + 2 ≠ 2 ∧ (0 = a ∨ 0 = a + 2) ∧ (2 = a ∨ 2 = a + 2) := by decide
      have k'' : ∀ a b : ZMod 4, b ≠ a → b ≠ a + 2 → (a = 1 ∨ a = 3) → b = 0 ∨ b = 2 := by decide
      rcases k a with h | ⟨h, h0, h2, -, -⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := k' a b n1 n2 h
        rw [r1 b ((r0 d a ha h).trans hb) h1, r0' _ (hc _ _ h2) (hc _ _ h3) (n3 _ h4) (n3 _ h5)]
      · rw [r1 a ((r0' d (hoff d hd 0) (hoff d hd 2) (by rw [ha]; exact hc _ _ h0)
          (by rw [ha]; exact hc _ _ h2)).trans ha) h, r0 _ b hb (k'' a b n1 n2 h)]
    · have hy' := hoff _ hy
      rw [hn _ hy]
      rcases k a with h | ⟨h, h0, h2, h3, h4⟩
      · have := r0 d a ha h
        rw [r1' (by rw [this]; exact hy' 1) (by rw [this]; exact hy' 3), this]
      · rw [r1 a ((r0' d (hoff d hd 0) (hoff d hd 2) (by rw [ha]; exact hc _ _ h0)
          (by rw [ha]; exact hc _ _ h2)).trans ha) h, r0' _ (hc _ _ h3) (hc _ _ h4) (hy' 0) (hy' 2)]
  · have hx' := hoff _ hx
    have := r0' d (hoff d hd 0) (hoff d hd 2) (hx' 0) (hx' 2)
    rw [hn _ hx, hn _ hx, r1' (by rw [this]; exact hx' 1) (by rw [this]; exact hx' 3), this]

/-- A strand through `c` closes up when the strands through `c` are pulled straight exactly when all
arcs from `c` lead back to `c`, and then only one does. -/
theorem closedStrands_singleton_eq_ite (D : PD) (c : D.Crossing) :
    D.closedStrands [c] = if ∀ i, (D.edge (c, i)).1 = c then 1 else 0 := by
  have hc : ∀ i i' : ZMod 4, i ≠ i' → ((c, i) : D.Dart) ≠ (c, i') := fun i i' h h' =>
    h (congrArg Prod.snd h')
  have hopp : ∀ i, D.edge (c, i) ≠ (c, i + 2) := fun i => D.edge_ne_opp (c, i)
  have hdef : D.closedStrands [c] = 0 + (if D.edge (c, 0) = (c, 2) then 1 else 0) +
      (if detach D.edge (c, 0) (c, 2) (c, 1) = (c, 3) then 1 else 0) := rfl
  have h13 : detach D.edge (c, 0) (c, 2) (c, 1) = (c, 3) ↔ ∀ i, (D.edge (c, i)).1 = c := by
    have r0 : ∀ i, D.edge (c, 1) = (c, i) → (i = 0 ∨ i = 2) →
        detach D.edge (c, 0) (c, 2) (c, 1) = D.edge (c, i + 2) := fun i h hi => by
      rw [detach_of_apply_eq D.edge_edge D.edge_ne D.opp_opp (hc 0 2 (by decide)) rfl
        (by rw [h]; exact hi.imp (fun h => by rw [h]) fun h => by rw [h]), h]
      rfl
    have hall : ∀ i, D.edge (c, 1) = (c, i) → (i = 0 ∨ i = 2) →
        (D.edge (c, i + 2) = (c, 3) ↔ ∀ i, (D.edge (c, i)).1 = c) := by
      intro i h hi
      have h' : D.edge (c, i) = (c, 1) := by rw [← h, D.edge_edge]
      constructor
      · intro h3 a
        have h3' : D.edge (c, 3) = (c, i + 2) := by rw [← h3, D.edge_edge]
        have k : ∀ i a : ZMod 4, (i = 0 ∨ i = 2) → a = 1 ∨ a = i ∨ a = i + 2 ∨ a = 3 := by decide
        rcases k i a hi with rfl | rfl | rfl | rfl
        · rw [h]
        · rw [h']
        · rw [h3]
        · rw [h3']
      · intro ha
        obtain ⟨b, hb⟩ : ∃ b, D.edge (c, i + 2) = (c, b) :=
          ⟨(D.edge (c, i + 2)).2, Prod.ext (ha _) rfl⟩
        have hb' : D.edge (c, b) = (c, i + 2) := by rw [← hb, D.edge_edge]
        have k : ∀ i b : ZMod 4, (i = 0 ∨ i = 2) → b ≠ i + 2 → b ≠ i + 2 + 2 → b ≠ 1 → b = 3 := by
          decide
        have k2 : ∀ i : ZMod 4, i + 2 ≠ i := by decide
        rw [hb, k i b hi (fun h => D.edge_ne _ (hb.trans (by rw [h])))
          (fun h => hopp _ (hb.trans (by rw [h])))
          (fun h1 => k2 i (congrArg Prod.snd (hb'.symm.trans (by rw [h1, h]))))]
    by_cases h0 : D.edge (c, 1) = (c, 0)
    · rw [r0 0 h0 (Or.inl rfl)]
      exact hall 0 h0 (Or.inl rfl)
    by_cases h2 : D.edge (c, 1) = (c, 2)
    · rw [r0 2 h2 (Or.inr rfl)]
      exact hall 2 h2 (Or.inr rfl)
    · rw [detach_of_apply_ne D.edge_edge (hc 1 0 (by decide)) (hc 1 2 (by decide)) h0 h2]
      refine iff_of_false (hopp 1) fun ha => ?_
      have k : ∀ b : ZMod 4, b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 1 + 2 := by decide
      have hb : D.edge (c, 1) = (c, (D.edge (c, 1)).2) := Prod.ext (ha 1) rfl
      rcases k (D.edge (c, 1)).2 with h | h | h | h
      · exact h0 (hb.trans (by rw [h]))
      · exact D.edge_ne _ (hb.trans (by rw [h]))
      · exact h2 (hb.trans (by rw [h]))
      · exact hopp 1 (hb.trans (by rw [h]))
  rw [hdef, if_neg (show D.edge (c, 0) ≠ (c, 2) from hopp 0)]
  simp only [h13, zero_add]

end PD

end Diagram
