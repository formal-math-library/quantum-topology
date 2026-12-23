import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Canon.Lemmas.Diagram.Pieces
import Canon.Lemmas.Perm.CycleCount

section

/-
Breadth-first search in a finite type computes reachability.
-/

/-!
# Breadth-first search

Let `B : ℕ → Finset α` be the sequence of sets produced by a breadth-first search from a point `a`
along a relation `R`: `B 0 = {a}`, and `B (k + 1)` consists of `B k` and the points that some point
of `B k` is related to.  Then every point of every `B k` is reachable from `a`, and as soon as `k`
is at least the number of elements of the type, `B k` is exactly the set of points reachable from
`a`.

The sequence is given by its two characteristic properties rather than by a fixed definition, so
that the lemmas apply to every search written out by recursion.
-/

namespace Finset

variable {α : Type*} {R : α → α → Prop} {a : α} {B : ℕ → Finset α}

/-- Every point found by a breadth-first search is reachable from the starting point. -/
theorem reflTransGen_of_mem_search (h0 : B 0 = {a})
    (hs : ∀ k x, x ∈ B (k + 1) → x ∈ B k ∨ ∃ y ∈ B k, R y x) (k : ℕ) {x : α} (hx : x ∈ B k) :
    Relation.ReflTransGen R a x := by
  induction k generalizing x with
  | zero =>
    rw [h0, mem_singleton] at hx
    rw [hx]
  | succ k ih =>
    rcases hs k x hx with h | ⟨y, hy, hyx⟩
    · exact ih h
    · exact (ih hy).tail hyx

/-- The starting point of a breadth-first search lies in each of its sets. -/
theorem self_mem_search (h0 : B 0 = {a}) (hs : ∀ k x, x ∈ B k → x ∈ B (k + 1)) (k : ℕ) :
    a ∈ B k := by
  induction k with
  | zero => rw [h0]; exact mem_singleton_self a
  | succ k ih => exact hs k a ih

/-- After as many steps as the type has elements, a breadth-first search has found exactly the
points reachable from the starting point. -/
theorem mem_search_iff [Fintype α] (h0 : B 0 = {a})
    (hs : ∀ k x, x ∈ B (k + 1) ↔ x ∈ B k ∨ ∃ y ∈ B k, R y x) {k : ℕ}
    (hk : Fintype.card α ≤ k) (x : α) : x ∈ B k ↔ Relation.ReflTransGen R a x := by
  classical
  refine ⟨fun hx => reflTransGen_of_mem_search h0 (fun k x => (hs k x).1) k hx, fun hx => ?_⟩
  have hmono : ∀ k, B k ⊆ B (k + 1) := fun k x hx => (hs k x).2 (Or.inl hx)
  have hstable : ∀ j, B (j + 1) = B j → ∀ m, B (j + m) = B j := by
    intro j hj m
    induction m with
    | zero => rfl
    | succ m ih =>
      ext y
      rw [← Nat.add_assoc, hs, ih, ← hs, hj]
  have hgrow : ∀ j, (∀ i < j, B (i + 1) ≠ B i) → j + 1 ≤ (B j).card := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [h0, card_singleton]
    | succ j ih =>
      intro hj
      have h1 := ih fun i hi => hj i (Nat.lt_succ_of_lt hi)
      have h2 : B j ⊂ B (j + 1) :=
        (hmono j).ssubset_of_ne fun e => hj j (Nat.lt_succ_self j) e.symm
      have h3 := card_lt_card h2
      omega
  obtain ⟨j, hjk, hj⟩ : ∃ j < Fintype.card α, B (j + 1) = B j := by
    by_contra hcon
    push Not at hcon
    have h1 := hgrow (Fintype.card α) hcon
    have h2 := card_le_univ (B (Fintype.card α))
    omega
  have hclosed : ∀ y ∈ B k, ∀ z, R y z → z ∈ B k := by
    intro y hy z hyz
    obtain ⟨m, rfl⟩ : ∃ m, k = j + m := Nat.exists_eq_add_of_le (by omega)
    have e1 := hstable j hj m
    have e2 := hstable j hj (m + 1)
    rw [e1, ← e2, ← Nat.add_assoc, hs]
    exact Or.inr ⟨y, hy, hyz⟩
  induction hx with
  | refl => exact self_mem_search h0 (fun k x hx => (hs k x).2 (Or.inl hx)) k
  | tail _ hbc ih => exact hclosed _ ih _ hbc

end Finset


end

section

/-
Crossings that separate a planar diagram code.
-/

/-!
# Cut crossings of planar diagram codes

For a code `D : Diagram.PD`, two darts at a crossing `c` that lie on one cycle of the face
permutation `D.rotPerm * D.edgePerm` stand for two corners of `c` in the same face.  On a planar
code this forces `c` to be a cut vertex of the underlying graph:

* `Diagram.PD.exists_not_reflTransGen_of_sameCycle`: if no arc leaves `c` and comes back to `c`,
  then two other crossings are not joined by a chain of arcs that avoids `c`;
* `Diagram.PD.one_lt_card_search_of_sameCycle`: the same in counting form: a breadth-first search
  that avoids `c` finds at least two pieces, where an arc from `c` to `c` counts as a piece
  (`Diagram.PD.one_lt_card_search_iff` translates between the two forms).

Conversely, on a code in one piece, planar or not, a cut vertex has two corners in one face:

* `Diagram.PD.reflTransGen_of_not_sameCycle`: if no two darts at `c` lie on one cycle of the face
  permutation, then no arc joins `c` to itself and all other crossings are joined by chains of
  arcs avoiding `c`;
* `Diagram.PD.exists_sameCycle_of_one_lt_card_search`: the same in counting form.

The proof splits the crossing `c` into two vertices along the two corners; planarity and the genus
inequality for pairs of permutations show that the split map is disconnected.
-/

namespace Diagram

namespace PD

open Equiv Equiv.Perm

variable (D : PD)

/-- The rotation has one cycle for each crossing. -/
theorem card_cycles_rotPerm :
    Nat.card (Quotient (SameCycle.setoid D.rotPerm)) = D.numCrossings := by
  rw [← CombinatorialMapB.numOrbits_singleton]
  exact D.numOrbits_rotPerm

/-- The arcs form two cycles for each crossing. -/
theorem card_cycles_edgePerm :
    Nat.card (Quotient (SameCycle.setoid D.edgePerm)) = 2 * D.numCrossings := by
  rw [← CombinatorialMapB.numOrbits_singleton]
  exact D.numOrbits_edgePerm

/-- The number of darts is four times the number of crossings. -/
theorem card_dart : Nat.card D.Dart = 4 * D.numCrossings := by
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, ZMod.card, mul_comm]

/-- Two darts at the same crossing lie on one cycle of the rotation. -/
theorem sameCycle_rotPerm_of_fst_eq (c : D.Crossing) (i j : ZMod 4) :
    D.rotPerm.SameCycle (c, i) (c, j) :=
  (D.sameCycle_rotPerm c i).symm.trans (D.sameCycle_rotPerm c j)

/-! ### The graph on the crossings -/

/-- Two crossings are joined by a chain of arcs exactly when one can be reached from the other in
the graph on the crossings in which two different crossings are adjacent when an arc joins
them. -/
theorem reachable_fromRel_adj_iff (c c' : D.Crossing) :
    (SimpleGraph.fromRel D.Adj).Reachable c c' ↔ Relation.ReflTransGen D.Adj c c' := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · intro h
    refine Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ h
    rcases ((SimpleGraph.fromRel_adj D.Adj a b).1 hab).2 with h1 | h1
    · exact h1
    · exact D.adj_symm h1
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b x _ hbx ih =>
      by_cases hne : b = x
      · rw [← hne]; exact ih
      · exact ih.tail ((SimpleGraph.fromRel_adj D.Adj b x).2 ⟨hne, Or.inl hbx⟩)

/-- The graph on the crossings, two of them adjacent when an arc joins them, is connected exactly
when the code has exactly one connected piece with crossings. -/
theorem connected_fromRel_adj_iff : (SimpleGraph.fromRel D.Adj).Connected ↔ D.numPieces = 1 := by
  rw [SimpleGraph.connected_iff]
  constructor
  · rintro ⟨h, ⟨c⟩⟩
    exact D.numPieces_eq_one_of_reachable c.pos fun a b =>
      (D.reachable_fromRel_adj_iff a b).1 (h a b)
  · intro h
    have h0 : 0 < D.numCrossings := D.numPieces_pos_iff.1 (by omega)
    exact ⟨fun a b => (D.reachable_fromRel_adj_iff a b).2 (D.reachable_of_numPieces_eq_one h a b),
      ⟨⟨0, h0⟩⟩⟩

/-! ### Counting the pieces left when a crossing is cut out -/

/-- Cutting out a crossing leaves at least one piece: another crossing, or an arc from the
crossing to itself. -/
theorem card_search_pos (c : D.Crossing) (B : D.Crossing → ℕ → Finset D.Crossing) :
    0 < ((Finset.univ.erase c).image fun c' => B c' D.numCrossings).card +
      (Finset.univ.filter fun k : ZMod 4 => (D.edge (c, k)).1 = c).card / 2 := by
  by_cases hother : ∃ c', c' ≠ c
  · obtain ⟨c', hc'⟩ := hother
    have h3 : 0 < ((Finset.univ.erase c).image fun c' => B c' D.numCrossings).card :=
      Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hc', Finset.mem_univ _⟩)⟩
    omega
  · push Not at hother
    have h4 : (Finset.univ.filter fun k : ZMod 4 => (D.edge (c, k)).1 = c) = Finset.univ :=
      Finset.filter_true_of_mem fun k _ => hother _
    rw [h4, Finset.card_univ, ZMod.card]
    omega

/-- **The count of the pieces left when a crossing is cut out.**  Let `B c'` be the sets of a
breadth-first search from the crossing `c'` along the arcs that never enters the crossing `c`.
The number of different sets found from the crossings other than `c`, plus the number of arcs
from `c` to `c`, is at least two exactly when some arc joins `c` to itself or two crossings other
than `c` are not joined by any chain of arcs avoiding `c`. -/
theorem one_lt_card_search_iff {c : D.Crossing} {B : D.Crossing → ℕ → Finset D.Crossing}
    (h0 : ∀ c', B c' 0 = {c'})
    (hs : ∀ c' k x, x ∈ B c' (k + 1) ↔ x ∈ B c' k ∨ x ≠ c ∧ ∃ y ∈ B c' k, D.Adj y x) :
    1 < ((Finset.univ.erase c).image fun c' => B c' D.numCrossings).card +
        (Finset.univ.filter fun k : ZMod 4 => (D.edge (c, k)).1 = c).card / 2 ↔
      (∃ k, (D.edge (c, k)).1 = c) ∨ ∃ c' c'', c' ≠ c ∧ c'' ≠ c ∧
        ¬ Relation.ReflTransGen (fun x y => y ≠ c ∧ D.Adj x y) c' c'' := by
  have hs' : ∀ c' k x, x ∈ B c' (k + 1) ↔ x ∈ B c' k ∨ ∃ y ∈ B c' k, x ≠ c ∧ D.Adj y x := by
    intro c' k x
    rw [hs]
    exact or_congr Iff.rfl ⟨fun ⟨hxc, y, hy, hyx⟩ => ⟨y, hy, hxc, hyx⟩,
      fun ⟨y, hy, hxc, hyx⟩ => ⟨hxc, y, hy, hyx⟩⟩
  have hmem : ∀ c' x, x ∈ B c' D.numCrossings ↔
      Relation.ReflTransGen (fun x y => y ≠ c ∧ D.Adj x y) c' x := fun c' x =>
    Finset.mem_search_iff (h0 c') (hs' c') (by rw [Fintype.card_fin]) x
  have hpos := D.card_search_pos c B
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨hself, hreach⟩ := hcon
    have e1 : (Finset.univ.filter fun k : ZMod 4 => (D.edge (c, k)).1 = c) = ∅ :=
      Finset.filter_false_of_mem fun k _ => hself k
    have e2 : ((Finset.univ.erase c).image fun c' => B c' D.numCrossings).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro s hs t ht
      rw [Finset.mem_image] at hs ht
      obtain ⟨c', hc', rfl⟩ := hs
      obtain ⟨c'', hc'', rfl⟩ := ht
      have hc' := (Finset.mem_erase.1 hc').1
      have hc'' := (Finset.mem_erase.1 hc'').1
      ext x
      rw [hmem, hmem]
      exact ⟨fun hx => (hreach c'' c' hc'' hc').trans hx,
        fun hx => (hreach c' c'' hc' hc'').trans hx⟩
    rw [e1, Finset.card_empty] at h
    omega
  · rintro (⟨k, hk⟩ | ⟨c', c'', hc', hc'', hn⟩)
    · have e : D.edge (c, k) = (c, (D.edge (c, k)).2) := Prod.ext hk rfl
      have hne : k ≠ (D.edge (c, k)).2 := by
        intro hh
        apply D.edge_ne (c, k)
        rw [e, ← hh]
      have hk' : (D.edge (c, (D.edge (c, k)).2)).1 = c := by
        rw [← e, D.edge_edge]
      have h2 : 2 ≤ (Finset.univ.filter fun k : ZMod 4 => (D.edge (c, k)).1 = c).card := by
        rw [← Finset.card_pair hne]
        refine Finset.card_le_card fun x hx => ?_
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_filter]
        rcases hx with rfl | rfl
        · exact ⟨Finset.mem_univ _, hk⟩
        · exact ⟨Finset.mem_univ _, hk'⟩
      by_cases hother : ∃ c', c' ≠ c
      · obtain ⟨c', hc'⟩ := hother
        have h3 : 0 < ((Finset.univ.erase c).image fun c' => B c' D.numCrossings).card :=
          Finset.card_pos.2
            ⟨_, Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hc', Finset.mem_univ _⟩)⟩
        omega
      · push Not at hother
        have h4 : (Finset.univ.filter fun k : ZMod 4 => (D.edge (c, k)).1 = c) = Finset.univ :=
          Finset.filter_true_of_mem fun k _ => hother _
        rw [h4, Finset.card_univ, ZMod.card]
        omega
    · have h2 : 1 < ((Finset.univ.erase c).image fun c' => B c' D.numCrossings).card := by
        rw [Finset.one_lt_card]
        refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hc', Finset.mem_univ _⟩),
          _, Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hc'', Finset.mem_univ _⟩),
          fun e => hn ?_⟩
        rw [← hmem, e, hmem]
      omega

/-! ### Face cycles and cut crossings -/

/-- An arc from a crossing to itself puts two different darts of the crossing on one cycle of the
face permutation. -/
theorem exists_sameCycle_of_edge_fst_eq {c : D.Crossing} {k : ZMod 4}
    (hk : (D.edge (c, k)).1 = c) :
    ∃ i j : ZMod 4, i ≠ j ∧ (D.rotPerm * D.edgePerm).SameCycle (c, i) (c, j) := by
  have e : D.edge (c, k) = (c, (D.edge (c, k)).2) := Prod.ext hk rfl
  have hne : (D.edge (c, k)).2 ≠ k := by
    intro hh
    apply D.edge_ne (c, k)
    rw [e, hh]
  have e' : D.edge (c, (D.edge (c, k)).2) = (c, k) := by rw [← e, D.edge_edge]
  have s1 : (D.rotPerm * D.edgePerm).SameCycle (c, k) (c, (D.edge (c, k)).2 + 1) :=
    ⟨1, by rw [zpow_one, Perm.mul_apply, edgePerm_apply, rotPerm_apply, e]; rfl⟩
  have s2 : (D.rotPerm * D.edgePerm).SameCycle (c, (D.edge (c, k)).2) (c, k + 1) :=
    ⟨1, by rw [zpow_one, Perm.mul_apply, edgePerm_apply, rotPerm_apply, e']; rfl⟩
  have key : ∀ a b : ZMod 4, b ≠ a → a ≠ b + 1 ∨ b ≠ a + 1 := by decide
  rcases key k _ hne with h3 | h3
  · exact ⟨_, _, h3, s1⟩
  · exact ⟨_, _, h3, s2⟩

/-- **A crossing with two corners in one face is a cut vertex.**  Let `D` be a planar code and `c`
a crossing such that two different darts at `c` lie on one cycle of the face permutation, and
suppose that no arc joins `c` to itself.  Then there are two crossings other than `c` that are not
joined by any chain of arcs avoiding `c`. -/
theorem exists_not_reflTransGen_of_sameCycle (hP : D.IsPlanar) {c : D.Crossing} {i j : ZMod 4}
    (hij : i ≠ j) (h : (D.rotPerm * D.edgePerm).SameCycle (c, i) (c, j))
    (hself : ∀ k, (D.edge (c, k)).1 ≠ c) :
    ∃ c' c'', c' ≠ c ∧ c'' ≠ c ∧
      ¬ Relation.ReflTransGen (fun x y => y ≠ c ∧ D.Adj x y) c' c'' := by
  by_contra hall
  push Not at hall
  have hpq : ((c, i) : D.Dart) ≠ (c, j) := fun e => hij (congrArg Prod.snd e)
  set σ : Perm D.Dart := swap ((c, i) : D.Dart) (c, j) * D.rotPerm with hσ
  -- cycle counts of the split map
  have c1 : Nat.card (Quotient (SameCycle.setoid σ)) = D.numCrossings + 1 := by
    rw [hσ, card_cycles_swap_mul_of_sameCycle _ (D.sameCycle_rotPerm_of_fst_eq c i j) hpq,
      card_cycles_rotPerm]
  have c2 : Nat.card (Quotient (SameCycle.setoid (σ * D.edgePerm))) = D.numFaces + 1 := by
    rw [hσ, mul_assoc, card_cycles_swap_mul_of_sameCycle _ h hpq, numFaces, numCycles_eq_natCard]
  have c3 := card_cycles_add_le σ D.edgePerm
  rw [c1, c2, card_cycles_edgePerm, card_dart] at c3
  have hpos : 0 < D.numPieces := D.numPieces_pos_iff.2 c.pos
  have hP' : D.numFaces = D.numCrossings + 2 * D.numPieces := hP
  -- the split map is connected
  set r : Setoid D.Dart := SameCycle.setoid σ ⊔ SameCycle.setoid D.edgePerm with hr
  have hedge : ∀ d : D.Dart, r d (D.edge d) := fun d =>
    (le_sup_right : SameCycle.setoid D.edgePerm ≤ r) ⟨1, by simp [edgePerm_apply]⟩
  have hσrot : ∀ d : D.Dart, d.1 ≠ c → σ d = D.rot d := by
    intro d hd
    rw [hσ, Perm.mul_apply, rotPerm_apply]
    exact swap_apply_of_ne_of_ne (fun e => hd (congrArg Prod.fst e))
      (fun e => hd (congrArg Prod.fst e))
  have hrot : ∀ x : D.Crossing, x ≠ c → ∀ k : ZMod 4, r (x, 0) (x, k) := by
    intro x hx k
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, ((m : ℕ) : ZMod 4) = k := ⟨k.val, ZMod.natCast_zmod_val k⟩
    refine (le_sup_left : SameCycle.setoid σ ≤ r) ⟨m, ?_⟩
    rw [zpow_natCast]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Perm.mul_apply, ih, hσrot _ hx]
      change (x, (m : ZMod 4) + 1) = (x, ((m + 1 : ℕ) : ZMod 4))
      rw [Nat.cast_succ]
  have hadj : ∀ x y : D.Crossing, x ≠ c → y ≠ c → D.Adj x y → r (x, 0) (y, 0) := by
    rintro x y hx hy ⟨k, hk⟩
    have e : D.edge (x, k) = (y, (D.edge (x, k)).2) := Prod.ext hk rfl
    refine r.trans (hrot x hx k) (r.trans (hedge (x, k)) ?_)
    rw [e]
    exact r.symm (hrot y hy _)
  have hreach : ∀ x y : D.Crossing, x ≠ c →
      Relation.ReflTransGen (fun x y => y ≠ c ∧ D.Adj x y) x y → y ≠ c ∧ r (x, 0) (y, 0) := by
    intro x y hx hxy
    induction hxy with
    | refl => exact ⟨hx, r.refl _⟩
    | tail _ hbc ih => exact ⟨hbc.1, r.trans ih.2 (hadj _ _ ih.1 hbc.1 hbc.2)⟩
  have hbase : ∀ d : D.Dart, ∃ x : D.Crossing, x ≠ c ∧ r d (x, 0) := by
    rintro ⟨x, k⟩
    by_cases hx : x = c
    · subst hx
      refine ⟨(D.edge (x, k)).1, hself k, r.trans (hedge (x, k)) ?_⟩
      exact r.symm (hrot _ (hself k) _)
    · exact ⟨x, hx, r.symm (hrot x hx k)⟩
  have hone : ∀ d d' : D.Dart, r d d' := by
    intro d d'
    obtain ⟨x, hx, hdx⟩ := hbase d
    obtain ⟨y, hy, hdy⟩ := hbase d'
    exact r.trans hdx (r.trans (hreach x y hx (hall x y hx hy)).2 (r.symm hdy))
  have hsub : Subsingleton (Quotient r) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun d d' => Quotient.sound (hone d d')⟩
  have hle : Nat.card (Quotient r) ≤ 1 := Finite.card_le_one_iff_subsingleton.2 hsub
  omega

/-- The face permutation carries a dart to a dart at an adjacent crossing. -/
theorem adj_face_step (d : D.Dart) : D.Adj d.1 ((D.rotPerm * D.edgePerm) d).1 :=
  ⟨d.2, rfl⟩

/-- **A crossing whose four corners lie in four different faces is not a cut vertex.**  Let `D` be
a code in one piece and `c` a crossing such that no two different darts at `c` lie on one cycle of
the face permutation.  Then no arc joins `c` to itself, and any two crossings other than `c` are
joined by a chain of arcs avoiding `c`. -/
theorem reflTransGen_of_not_sameCycle (h1 : D.numPieces = 1) {c : D.Crossing}
    (h : ∀ i j : ZMod 4, i ≠ j → ¬ (D.rotPerm * D.edgePerm).SameCycle (c, i) (c, j)) :
    (∀ k, (D.edge (c, k)).1 ≠ c) ∧ ∀ c' c'', c' ≠ c → c'' ≠ c →
      Relation.ReflTransGen (fun x y => y ≠ c ∧ D.Adj x y) c' c'' := by
  have hself : ∀ k, (D.edge (c, k)).1 ≠ c := by
    intro k hk
    obtain ⟨i, j, hij, hs⟩ := D.exists_sameCycle_of_edge_fst_eq hk
    exact h i j hij hs
  refine ⟨hself, ?_⟩
  set R : D.Crossing → D.Crossing → Prop := fun x y => y ≠ c ∧ D.Adj x y with hR
  -- chains that avoid `c` can be reversed
  have hsymm : ∀ x y : D.Crossing, x ≠ c → Relation.ReflTransGen R x y →
      y ≠ c ∧ Relation.ReflTransGen R y x := by
    intro x y hx hxy
    induction hxy with
    | refl => exact ⟨hx, Relation.ReflTransGen.refl⟩
    | tail _ hbc ih =>
      exact ⟨hbc.1, (Relation.ReflTransGen.single ⟨ih.1, D.adj_symm hbc.2⟩).trans ih.2⟩
  -- the face through the corner before the dart `(c, k)` joins two neighbours of `c`
  have hface : ∀ k : ZMod 4, Relation.ReflTransGen R (D.edge (c, k)).1 (D.edge (c, k - 1)).1 := by
    intro k
    have hQ : ∀ m : ℕ, ((D.rotPerm * D.edgePerm) ^ m) (c, k) = (c, k) ∨
        Relation.ReflTransGen R (D.edge (c, k)).1 (((D.rotPerm * D.edgePerm) ^ m) (c, k)).1 := by
      intro m
      induction m with
      | zero => exact Or.inl rfl
      | succ m ih =>
        rw [pow_succ', Perm.mul_apply]
        rcases ih with ih | ih
        · rw [ih]
          exact Or.inr Relation.ReflTransGen.refl
        · set d := ((D.rotPerm * D.edgePerm) ^ m) (c, k) with hd
          by_cases hc : ((D.rotPerm * D.edgePerm) d).1 = c
          · left
            have e : (D.rotPerm * D.edgePerm) d = (c, ((D.rotPerm * D.edgePerm) d).2) :=
              Prod.ext hc rfl
            have hs : (D.rotPerm * D.edgePerm).SameCycle (c, k)
                (c, ((D.rotPerm * D.edgePerm) d).2) := by
              rw [← e, hd, ← Perm.mul_apply, ← pow_succ']
              exact ⟨(m + 1 : ℕ), by rw [zpow_natCast]⟩
            by_contra hne
            refine h _ _ (fun hk => hne ?_) hs
            rw [e, ← hk]
          · exact Or.inr (ih.tail ⟨hc, D.adj_face_step d⟩)
    have hinv : (D.rotPerm * D.edgePerm)⁻¹ (c, k) = D.edge (c, k - 1) := by
      rw [Perm.inv_eq_iff_eq, Perm.mul_apply, edgePerm_apply, D.edge_edge, rotPerm_apply]
      change (c, k) = (c, k - 1 + 1)
      rw [sub_add_cancel]
    obtain ⟨m, hm⟩ := (Perm.SameCycle.exists_nat_pow_eq
      (f := D.rotPerm * D.edgePerm) (x := (c, k)) (y := (D.rotPerm * D.edgePerm)⁻¹ (c, k))
      ⟨-1, by rw [zpow_neg_one]⟩)
    rcases hQ m with hq | hq
    · exfalso
      rw [hm, hinv] at hq
      exact hself (k - 1) (congrArg Prod.fst hq)
    · rw [hm, hinv] at hq
      exact hq
  -- the four neighbours of `c` are joined to each other
  have hnb : ∀ k l : ZMod 4, Relation.ReflTransGen R (D.edge (c, k)).1 (D.edge (c, l)).1 := by
    intro k l
    have h3 : ∀ (m : ℕ) (k : ZMod 4),
        Relation.ReflTransGen R (D.edge (c, k)).1 (D.edge (c, k - m)).1 := by
      intro m
      induction m with
      | zero => intro k; rw [Nat.cast_zero, sub_zero]
      | succ m ih =>
        intro k
        have := hface (k - m)
        rw [sub_sub] at this
        rw [Nat.cast_succ]
        exact (ih k).trans this
    have := h3 (k - l).val k
    rwa [ZMod.natCast_zmod_val, sub_sub_cancel] at this
  -- every other crossing is joined to a neighbour of `c`
  have hfrom : ∀ x : D.Crossing, Relation.ReflTransGen D.Adj c x →
      x = c ∨ ∃ k, Relation.ReflTransGen R (D.edge (c, k)).1 x := by
    intro x hx
    induction hx with
    | refl => exact Or.inl rfl
    | @tail b y _ hby ih =>
      by_cases hy : y = c
      · exact Or.inl hy
      · right
        rcases ih with rfl | ⟨k, hk⟩
        · obtain ⟨k, rfl⟩ := hby
          exact ⟨k, Relation.ReflTransGen.refl⟩
        · exact ⟨k, hk.tail ⟨hy, hby⟩⟩
  intro c' c'' hc' hc''
  obtain ⟨k, hk⟩ := (hfrom c' (D.reachable_of_numPieces_eq_one h1 c c')).resolve_left hc'
  obtain ⟨l, hl⟩ := (hfrom c'' (D.reachable_of_numPieces_eq_one h1 c c'')).resolve_left hc''
  exact ((hsymm _ _ (hself k) hk).2.trans (hnb k l)).trans hl

/-- **Cutting out a crossing with two corners in one face disconnects a planar code**, in
counting form.  Let `D` be a planar code and `c` a crossing such that two different darts at `c`
lie on one cycle of the face permutation.  Let `B c'` be the sets of a breadth-first search from
the crossing `c'` along the arcs that never enters `c`.  Then the number of different sets found
from the crossings other than `c`, plus the number of arcs from `c` to `c`, is at least two. -/
theorem one_lt_card_search_of_sameCycle (hP : D.IsPlanar) {c : D.Crossing} {i j : ZMod 4}
    (hij : i ≠ j) (h : (D.rotPerm * D.edgePerm).SameCycle (c, i) (c, j))
    {B : D.Crossing → ℕ → Finset D.Crossing} (h0 : ∀ c', B c' 0 = {c'})
    (hs : ∀ c' k x, x ∈ B c' (k + 1) ↔ x ∈ B c' k ∨ x ≠ c ∧ ∃ y ∈ B c' k, D.Adj y x) :
    1 < ((Finset.univ.erase c).image fun c' => B c' D.numCrossings).card +
      (Finset.univ.filter fun k : ZMod 4 => (D.edge (c, k)).1 = c).card / 2 := by
  rw [D.one_lt_card_search_iff h0 hs]
  by_cases hself : ∀ k, (D.edge (c, k)).1 ≠ c
  · exact Or.inr (D.exists_not_reflTransGen_of_sameCycle hP hij h hself)
  · push Not at hself
    exact Or.inl hself

/-- **A cut vertex of a connected code has two corners in one face**, in counting form.  Let `D`
be a code in one piece, `c` a crossing, and `B c'` the sets of a breadth-first search from the
crossing `c'` along the arcs that never enters `c`.  If the number of different sets found from
the crossings other than `c`, plus the number of arcs from `c` to `c`, is at least two, then two
different darts at `c` lie on one cycle of the face permutation. -/
theorem exists_sameCycle_of_one_lt_card_search (h1 : D.numPieces = 1) {c : D.Crossing}
    {B : D.Crossing → ℕ → Finset D.Crossing} (h0 : ∀ c', B c' 0 = {c'})
    (hs : ∀ c' k x, x ∈ B c' (k + 1) ↔ x ∈ B c' k ∨ x ≠ c ∧ ∃ y ∈ B c' k, D.Adj y x)
    (h : 1 < ((Finset.univ.erase c).image fun c' => B c' D.numCrossings).card +
      (Finset.univ.filter fun k : ZMod 4 => (D.edge (c, k)).1 = c).card / 2) :
    ∃ i j : ZMod 4, i ≠ j ∧ (D.rotPerm * D.edgePerm).SameCycle (c, i) (c, j) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hself, hreach⟩ := D.reflTransGen_of_not_sameCycle h1 hcon
  rcases (D.one_lt_card_search_iff h0 hs).1 h with ⟨k, hk⟩ | ⟨c', c'', hc', hc'', hn⟩
  · exact hself k hk
  · exact hn (hreach c' c'' hc' hc'')

end PD

end Diagram


end
