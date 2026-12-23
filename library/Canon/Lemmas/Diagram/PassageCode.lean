/-
A raw code built from the passages of a knot through its crossings.
-/
import Canon.Lemmas.Diagram.Raw.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# The raw code of a knot diagram given by its passages

A knot diagram is determined by the cyclic order in which the knot passes through its crossings:
the passages are numbered `0, …, m - 1` along the knot, an involution `τ` exchanges the two
passages through each crossing, a table `ov` tells which of the two is the upper one, and a table
`sgn` gives the sign of the crossing. This file builds from such tables a raw code
`Diagram.RawPD` with an orientation and a table that sends every dart of the raw code to its
passage, with the properties that `Diagram.RawPD.isPlanar_of_slots` and
`Diagram.PD.isDiagramOf_of_slots` ask for.  The tables need not come from a knot diagram: they
are those of a Gauss code, so the raw code need not be planar.

## Main results

* `Diagram.RawPD.exists_of_passages`: the raw code, its orientation and the table of its darts.
-/

namespace Diagram

namespace RawPD

namespace Passages

variable {m N : ℕ}

/-- The passage after a passage, in the cyclic order. -/
def next (hm : 0 < m) (i : Fin m) : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩

/-- The passage before a passage, in the cyclic order. -/
def prev (hm : 0 < m) (i : Fin m) : Fin m := ⟨(i.val + (m - 1)) % m, Nat.mod_lt _ hm⟩

/-- The passage after the passage before a passage is that passage. -/
theorem next_prev (hm : 0 < m) (i : Fin m) : next hm (prev hm i) = i := by
  apply Fin.ext
  show ((i.val + (m - 1)) % m + 1) % m = i.val
  rw [Nat.mod_add_mod, show i.val + (m - 1) + 1 = i.val + m by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt i.isLt]

/-- The passage before the passage after a passage is that passage. -/
theorem prev_next (hm : 0 < m) (i : Fin m) : prev hm (next hm i) = i := by
  apply Fin.ext
  show ((i.val + 1) % m + (m - 1)) % m = i.val
  rw [Nat.mod_add_mod, show i.val + 1 + (m - 1) = i.val + m by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt i.isLt]

/-- The number of the passage after a passage is one more, or `0` after the last passage. -/
theorem next_val (hm : 0 < m) (i : Fin m) :
    (next hm i).val = i.val + 1 ∨ (i.val + 1 = m ∧ (next hm i).val = 0) := by
  rcases Nat.lt_or_ge (i.val + 1) m with h | h
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · have e : i.val + 1 = m := le_antisymm i.isLt h
    exact Or.inr ⟨e, by show (i.val + 1) % m = 0; rw [e, Nat.mod_self]⟩

variable {ov : Fin m → Bool} (τ : Fin m → Fin m) (sgn : Fin m → Bool)
  (e : Fin N ≃ {i : Fin m // ov i = false})

/-- The passage of a dart: the darts `0` and `2` of a crossing lie on its lower passage, the darts
`1` and `3` on its upper passage. -/
def slot (d : Fin N × ZMod 4) : Fin m :=
  if d.2 = 0 ∨ d.2 = 2 then (e d.1).1 else τ (e d.1).1

/-- Whether the knot leaves the crossing at a dart: the lower passage leaves at the dart `0`, and
the upper passage at the dart `1` if the crossing is negative and at the dart `3` if it is
positive. -/
def out (d : Fin N × ZMod 4) : Bool :=
  if d.2 = 0 then true else if d.2 = 2 then false
  else if d.2 = 1 then !sgn (e d.1).1 else sgn (e d.1).1

variable {τ}

/-- The crossing of a passage. -/
def crossing (hov' : ∀ i, ov (τ i) = !ov i) (i : Fin m) : Fin N :=
  e.symm ⟨if ov i = false then i else τ i, by
    split_ifs with h
    · exact h
    · rw [hov']
      cases hb : ov i
      · exact absurd hb h
      · rfl⟩

/-- The dart at which a passage leaves its crossing. -/
def outDart (hov' : ∀ i, ov (τ i) = !ov i) (i : Fin m) : Fin N × ZMod 4 :=
  (crossing e hov' i, if ov i = false then 0 else if sgn i = true then 3 else 1)

/-- The dart at which a passage arrives at its crossing. -/
def inDart (hov' : ∀ i, ov (τ i) = !ov i) (i : Fin m) : Fin N × ZMod 4 :=
  (crossing e hov' i, if ov i = false then 2 else if sgn i = true then 1 else 3)

/-- The arcs: the knot runs from the dart at which a passage leaves its crossing to the dart at
which the next passage arrives. -/
def edge (hm : 0 < m) (hov' : ∀ i, ov (τ i) = !ov i) (d : Fin N × ZMod 4) : Fin N × ZMod 4 :=
  if out sgn e d = true then inDart sgn e hov' (next hm (slot τ e d))
  else outDart sgn e hov' (prev hm (slot τ e d))

variable {sgn} {e}

/-- The dart `0` of a crossing lies on its lower passage. -/
theorem slot_zero (c : Fin N) : slot τ e (c, 0) = (e c).1 := if_pos (Or.inl rfl)

/-- The dart `2` of a crossing lies on its lower passage. -/
theorem slot_two (c : Fin N) : slot τ e (c, 2) = (e c).1 := if_pos (Or.inr rfl)

/-- The dart `1` of a crossing lies on its upper passage. -/
theorem slot_one (c : Fin N) : slot τ e (c, 1) = τ (e c).1 :=
  if_neg (show ¬((1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 2) by decide)

/-- The dart `3` of a crossing lies on its upper passage. -/
theorem slot_three (c : Fin N) : slot τ e (c, 3) = τ (e c).1 :=
  if_neg (show ¬((3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 2) by decide)

/-- The lower passage leaves its crossing at the dart `0`. -/
theorem out_zero (c : Fin N) : out sgn e (c, 0) = true := if_pos rfl

/-- The lower passage arrives at its crossing at the dart `2`. -/
theorem out_two (c : Fin N) : out sgn e (c, 2) = false := by
  unfold out
  rw [if_neg (show ¬(2 : ZMod 4) = 0 by decide), if_pos rfl]

/-- The upper passage leaves its crossing at the dart `1` exactly at a negative crossing. -/
theorem out_one (c : Fin N) : out sgn e (c, 1) = !sgn (e c).1 := by
  unfold out
  rw [if_neg (show ¬(1 : ZMod 4) = 0 by decide), if_neg (show ¬(1 : ZMod 4) = 2 by decide),
    if_pos rfl]

/-- The upper passage leaves its crossing at the dart `3` exactly at a positive crossing. -/
theorem out_three (c : Fin N) : out sgn e (c, 3) = sgn (e c).1 := by
  unfold out
  rw [if_neg (show ¬(3 : ZMod 4) = 0 by decide), if_neg (show ¬(3 : ZMod 4) = 2 by decide),
    if_neg (show ¬(3 : ZMod 4) = 1 by decide)]

/-- The crossing of the lower passage of a crossing is that crossing. -/
theorem crossing_lower (hov' : ∀ i, ov (τ i) = !ov i) (c : Fin N) :
    crossing e hov' (e c).1 = c := by
  unfold crossing
  simp only [(e c).2, if_true]
  exact e.symm_apply_apply c

/-- The crossing of the upper passage of a crossing is that crossing. -/
theorem crossing_upper (hτ : ∀ i, τ (τ i) = i) (hov' : ∀ i, ov (τ i) = !ov i) (c : Fin N) :
    crossing e hov' (τ (e c).1) = c := by
  unfold crossing
  have h : ov (τ (e c).1) = true := by rw [hov', (e c).2]; rfl
  simp only [h, hτ, Bool.true_eq_false, if_false]
  exact e.symm_apply_apply c

/-- The lower passage of the crossing of a passage: the passage or its partner. -/
theorem apply_crossing (hov' : ∀ i, ov (τ i) = !ov i) (i : Fin m) :
    (e (crossing e hov' i)).1 = if ov i = false then i else τ i := by
  unfold crossing
  rw [e.apply_symm_apply]

/-- The four residues modulo `4`. -/
theorem zmod_four_cases (r : ZMod 4) : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by
  revert r
  decide

/-- The dart at which a passage leaves its crossing is a dart of this passage at which the knot
leaves. -/
theorem slot_outDart (hτ : ∀ i, τ (τ i) = i) (hov' : ∀ i, ov (τ i) = !ov i)
    (hsgn' : ∀ i, sgn (τ i) = sgn i) (i : Fin m) :
    slot τ e (outDart sgn e hov' i) = i ∧ out sgn e (outDart sgn e hov' i) = true := by
  unfold outDart
  cases h : ov i
  · rw [if_pos rfl, slot_zero, out_zero, apply_crossing, if_pos h]
    exact ⟨rfl, rfl⟩
  · rw [if_neg (by decide)]
    cases hs : sgn i
    · rw [if_neg (by decide), slot_one, out_one, apply_crossing, if_neg (by rw [h]; decide), hτ,
        hsgn', hs]
      exact ⟨rfl, rfl⟩
    · rw [if_pos rfl, slot_three, out_three, apply_crossing, if_neg (by rw [h]; decide), hτ,
        hsgn', hs]
      exact ⟨rfl, rfl⟩

/-- The dart at which a passage arrives at its crossing is a dart of this passage at which the
knot arrives. -/
theorem slot_inDart (hτ : ∀ i, τ (τ i) = i) (hov' : ∀ i, ov (τ i) = !ov i)
    (hsgn' : ∀ i, sgn (τ i) = sgn i) (i : Fin m) :
    slot τ e (inDart sgn e hov' i) = i ∧ out sgn e (inDart sgn e hov' i) = false := by
  unfold inDart
  cases h : ov i
  · rw [if_pos rfl, slot_two, out_two, apply_crossing, if_pos h]
    exact ⟨rfl, rfl⟩
  · rw [if_neg (by decide)]
    cases hs : sgn i
    · rw [if_neg (by decide), slot_three, out_three, apply_crossing, if_neg (by rw [h]; decide),
        hτ, hsgn', hs]
      exact ⟨rfl, rfl⟩
    · rw [if_pos rfl, slot_one, out_one, apply_crossing, if_neg (by rw [h]; decide), hτ,
        hsgn', hs]
      exact ⟨rfl, rfl⟩

/-- A dart at which the knot leaves is the dart at which its passage leaves. -/
theorem outDart_slot (hτ : ∀ i, τ (τ i) = i) (hov' : ∀ i, ov (τ i) = !ov i)
    (hsgn' : ∀ i, sgn (τ i) = sgn i) (d : Fin N × ZMod 4) (hd : out sgn e d = true) :
    outDart sgn e hov' (slot τ e d) = d := by
  obtain ⟨c, r⟩ := d
  have hup : ov (τ (e c).1) = true := by rw [hov', (e c).2]; rfl
  unfold outDart
  rcases zmod_four_cases r with rfl | rfl | rfl | rfl
  · rw [slot_zero, crossing_lower, if_pos (e c).2]
  · rw [out_one] at hd
    rw [slot_one, crossing_upper hτ, if_neg (by rw [hup]; decide), hsgn',
      if_neg (by cases hs : sgn (e c).1 <;> simp [hs] at hd ⊢)]
  · rw [out_two] at hd
    exact absurd hd (by decide)
  · rw [out_three] at hd
    rw [slot_three, crossing_upper hτ, if_neg (by rw [hup]; decide), hsgn', if_pos hd]

/-- A dart at which the knot arrives is the dart at which its passage arrives. -/
theorem inDart_slot (hτ : ∀ i, τ (τ i) = i) (hov' : ∀ i, ov (τ i) = !ov i)
    (hsgn' : ∀ i, sgn (τ i) = sgn i) (d : Fin N × ZMod 4) (hd : out sgn e d = false) :
    inDart sgn e hov' (slot τ e d) = d := by
  obtain ⟨c, r⟩ := d
  have hup : ov (τ (e c).1) = true := by rw [hov', (e c).2]; rfl
  unfold inDart
  rcases zmod_four_cases r with rfl | rfl | rfl | rfl
  · rw [out_zero] at hd
    exact absurd hd (by decide)
  · rw [out_one] at hd
    rw [slot_one, crossing_upper hτ, if_neg (by rw [hup]; decide), hsgn',
      if_pos (by cases hs : sgn (e c).1 <;> simp [hs] at hd ⊢)]
  · rw [slot_two, crossing_lower, if_pos (e c).2]
  · rw [out_three] at hd
    rw [slot_three, crossing_upper hτ, if_neg (by rw [hup]; decide), hsgn',
      if_neg (by rw [hd]; decide)]

/-- The arc from a dart at which the knot leaves runs to the next passage. -/
theorem edge_of_out (hm : 0 < m) (hov' : ∀ i, ov (τ i) = !ov i) {d : Fin N × ZMod 4}
    (hd : out sgn e d = true) :
    edge sgn e hm hov' d = inDart sgn e hov' (next hm (slot τ e d)) :=
  if_pos hd

/-- The arc from a dart at which the knot arrives comes from the passage before. -/
theorem edge_of_in (hm : 0 < m) (hov' : ∀ i, ov (τ i) = !ov i) {d : Fin N × ZMod 4}
    (hd : out sgn e d = false) :
    edge sgn e hm hov' d = outDart sgn e hov' (prev hm (slot τ e d)) :=
  if_neg (by rw [hd]; decide)

/-- The knot leaves at exactly one of the two ends of an arc. -/
theorem out_edge (hm : 0 < m) (hτ : ∀ i, τ (τ i) = i) (hov' : ∀ i, ov (τ i) = !ov i)
    (hsgn' : ∀ i, sgn (τ i) = sgn i) (d : Fin N × ZMod 4) :
    out sgn e (edge sgn e hm hov' d) = !out sgn e d := by
  cases hd : out sgn e d
  · rw [edge_of_in hm hov' hd, (slot_outDart hτ hov' hsgn' _).2]
    rfl
  · rw [edge_of_out hm hov' hd, (slot_inDart hτ hov' hsgn' _).2]
    rfl

/-- The arcs pair the darts. -/
theorem edge_edge (hm : 0 < m) (hτ : ∀ i, τ (τ i) = i) (hov' : ∀ i, ov (τ i) = !ov i)
    (hsgn' : ∀ i, sgn (τ i) = sgn i) (d : Fin N × ZMod 4) :
    edge sgn e hm hov' (edge sgn e hm hov' d) = d := by
  have h1 := out_edge (sgn := sgn) (e := e) hm hτ hov' hsgn' d
  cases hd : out sgn e d
  · rw [hd] at h1
    rw [edge_of_out hm hov' h1, edge_of_in hm hov' hd, (slot_outDart hτ hov' hsgn' _).1,
      next_prev]
    exact inDart_slot hτ hov' hsgn' d hd
  · rw [hd] at h1
    rw [edge_of_in hm hov' h1, edge_of_out hm hov' hd, (slot_inDart hτ hov' hsgn' _).1,
      prev_next]
    exact outDart_slot hτ hov' hsgn' d hd

end Passages

open Passages

/-- **The raw code of a knot diagram given by its passages.** Let the passages of a knot through
the crossings of a diagram be numbered `0, …, m - 1` along the knot, let the involution `τ`
exchange the two passages through each crossing, let `ov` tell which of the two is the upper one,
and let `sgn` be constant on the two passages of a crossing. Then there are a raw code, an
orientation of it, and a table that sends each dart of the raw code to a passage, such that: the
two darts of a strand through a crossing have the same passage; the darts `0` and `1` of a
crossing have the two passages of one crossing; the strand of the darts `1` and `3` is the upper
one exactly when the passage of the dart `1` is; the darts `0` and `1` are directed alike exactly
when `ov` and `sgn` agree at the passage of the dart `0`; different crossings of the raw code have
different passages and every passage belongs to a crossing; the arc that leaves a crossing at a
dart ends at a dart of the next passage, in the cyclic order; and the raw code has no loops and
at least one crossing. -/
theorem exists_of_passages {m : ℕ} (hm : 0 < m) {τ : Fin m → Fin m} (hτ : ∀ i, τ (τ i) = i)
    {ov sgn : Fin m → Bool} (hov' : ∀ i, ov (τ i) = !ov i) (hsgn' : ∀ i, sgn (τ i) = sgn i) :
    ∃ (P : RawPD) (o : P.Orientation) (slot : P.Dart → Fin m),
      (∀ d, slot (P.opp d) = slot d) ∧
      (∀ c, slot (c, 1) = τ (slot (c, 0))) ∧
      (∀ c, P.oddOver c = ov (slot (c, 1))) ∧
      (∀ c, (o.out (c, 0) == o.out (c, 1)) = (ov (slot (c, 0)) == sgn (slot (c, 0)))) ∧
      (∀ c c', slot (c, 0) = slot (c', 0) ∨ slot (c, 0) = slot (c', 1) → c = c') ∧
      (∀ i, ∃ c, slot (c, 0) = i ∨ slot (c, 1) = i) ∧
      (∀ d, o.out d = true → (slot (P.edge d)).val = (slot d).val + 1 ∨
        ((slot d).val + 1 = m ∧ (slot (P.edge d)).val = 0)) ∧
      P.loops = 0 ∧ 0 < P.numCrossings := by
  classical
  obtain ⟨N, ⟨e⟩⟩ : ∃ N, Nonempty (Fin N ≃ {i : Fin m // ov i = false}) :=
    ⟨_, ⟨(Fintype.equivFin _).symm⟩⟩
  have hup : ∀ c, ov (τ (e c).1) = true := fun c => by rw [hov', (e c).2]; rfl
  have hne : ∀ d, Passages.edge sgn e hm hov' d ≠ d := fun d h => by
    have h1 := out_edge (sgn := sgn) (e := e) hm hτ hov' hsgn' d
    rw [h] at h1
    cases hd : out sgn e d <;> simp [hd] at h1
  have hopp : ∀ d : Fin N × ZMod 4, out sgn e (d.1, d.2 + 2) = !out sgn e d := by
    rintro ⟨c, r⟩
    rcases zmod_four_cases r with rfl | rfl | rfl | rfl
    · rw [show ((0 : ZMod 4) + 2) = 2 by decide, out_zero, out_two]
      rfl
    · rw [show ((1 : ZMod 4) + 2) = 3 by decide, out_one, out_three, Bool.not_not]
    · rw [show ((2 : ZMod 4) + 2) = 0 by decide, out_zero, out_two]
      rfl
    · rw [show ((3 : ZMod 4) + 2) = 1 by decide, out_one, out_three]
  refine ⟨⟨N, Passages.edge sgn e hm hov', Passages.edge_edge hm hτ hov' hsgn', hne,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩,
    ⟨out sgn e, out_edge hm hτ hov' hsgn', hopp, fun i => i.elim0⟩,
    slot τ e, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · rintro ⟨c, r⟩
    show slot τ e (c, r + 2) = slot τ e (c, r)
    rcases zmod_four_cases r with rfl | rfl | rfl | rfl
    · rw [show ((0 : ZMod 4) + 2) = 2 by decide, slot_zero, slot_two]
    · rw [show ((1 : ZMod 4) + 2) = 3 by decide, slot_one, slot_three]
    · rw [show ((2 : ZMod 4) + 2) = 0 by decide, slot_zero, slot_two]
    · rw [show ((3 : ZMod 4) + 2) = 1 by decide, slot_one, slot_three]
  · intro c
    rw [slot_one, slot_zero]
  · intro c
    rw [slot_one, hup]
    rfl
  · intro c
    show (out sgn e (c, 0) == out sgn e (c, 1)) = _
    rw [out_zero, out_one, slot_zero, (e c).2]
    cases sgn (e c).1 <;> rfl
  · rintro c c' (h | h)
    · rw [slot_zero, slot_zero] at h
      exact e.injective (Subtype.ext h)
    · rw [slot_zero, slot_one] at h
      have h1 := (e c).2
      rw [h, hup] at h1
      exact absurd h1 (by decide)
  · intro i
    refine ⟨crossing e hov' i, ?_⟩
    rw [slot_zero, slot_one, apply_crossing]
    cases h : ov i
    · exact Or.inl (if_pos rfl)
    · right
      rw [if_neg (by decide), hτ]
  · intro d hd
    have hd' : out sgn e d = true := hd
    show (slot τ e (Passages.edge sgn e hm hov' d)).val = _ ∨
      _ ∧ (slot τ e (Passages.edge sgn e hm hov' d)).val = 0
    rw [edge_of_out hm hov' hd', (slot_inDart hτ hov' hsgn' _).1]
    exact next_val hm _
  · show 0 < N
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      exact (e.symm (⟨if ov ⟨0, hm⟩ = false then ⟨0, hm⟩ else τ ⟨0, hm⟩, by
        split_ifs with h
        · exact h
        · rw [hov']
          cases hb : ov ⟨0, hm⟩
          · exact absurd hb h
          · rfl⟩)).elim0
    · exact h0

end RawPD

end Diagram
