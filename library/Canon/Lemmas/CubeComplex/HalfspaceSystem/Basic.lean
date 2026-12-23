/-
Median graphs seen through their halfspaces.
-/
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.List.Count
import Mathlib.Data.Set.Finite.Basic

/-!
# Halfspace systems

A halfspace system records, for a set `V` of vertices and a set `P` of hyperplanes, on which
side of each hyperplane every vertex lies. It obeys the axioms that hold in the one-skeleton of
a CAT(0) cube complex: a vertex is determined by its sides, two vertices are separated by
finitely many hyperplanes, one of which is next to the first vertex, and two consecutive edges
whose hyperplanes cross span a square.

`Step v p w` says that `v` and `w` differ exactly at `p`, so that they are the ends of an edge
dual to `p`. `IsPath v l w` says that the labels `l` lead from `v` to `w` by such steps.
-/

namespace CubeComplex

/-- The sides of the vertices with respect to the hyperplanes of a median graph. -/
structure HalfspaceSystem (V P : Type*) where
  /-- The side of a hyperplane on which a vertex lies. -/
  side : P → V → Bool
  /-- A vertex is determined by its sides. -/
  ext_side : ∀ v w, (∀ p, side p v = side p w) → v = w
  /-- Two vertices are separated by finitely many hyperplanes. -/
  finite_separating : ∀ v w, {p | side p v ≠ side p w}.Finite
  /-- Some hyperplane that separates two different vertices is next to the first one. -/
  exists_step : ∀ v w, v ≠ w →
    ∃ u p, side p v ≠ side p w ∧ ∀ q, side q v ≠ side q u ↔ q = p
  /-- Two consecutive edges whose hyperplanes cross span a square. -/
  exists_square : ∀ u v w p q, (∀ r, side r u ≠ side r v ↔ r = p) →
    (∀ r, side r v ≠ side r w ↔ r = q) →
    (∀ a b, ∃ x, side p x = a ∧ side q x = b) → ∃ x, ∀ r, side r u ≠ side r x ↔ r = q

namespace HalfspaceSystem

variable {V P : Type*} (X : HalfspaceSystem V P)

/-- The vertices `v` and `w` differ exactly at the hyperplane `p`. -/
def Step (v : V) (p : P) (w : V) : Prop :=
  ∀ q, X.side q v ≠ X.side q w ↔ q = p

/-- All four intersections of the halfspaces of `p` and `q` contain vertices. -/
def Crosses (p q : P) : Prop :=
  ∀ a b, ∃ v, X.side p v = a ∧ X.side q v = b

variable {X}

theorem Step.side_ne {v w : V} {p : P} (h : X.Step v p w) : X.side p v ≠ X.side p w :=
  (h p).2 rfl

theorem Step.side_eq {v w : V} {p q : P} (h : X.Step v p w) (hq : q ≠ p) :
    X.side q v = X.side q w :=
  by_contra fun hne => hq ((h q).1 hne)

theorem Step.symm {v w : V} {p : P} (h : X.Step v p w) : X.Step w p v :=
  fun q => ne_comm.trans (h q)

theorem Step.ne {v w : V} {p : P} (h : X.Step v p w) : v ≠ w :=
  fun hvw => h.side_ne (by rw [hvw])

theorem Step.right_unique {v w w' : V} {p : P} (h : X.Step v p w) (h' : X.Step v p w') :
    w = w' := by
  refine X.ext_side w w' fun q => ?_
  by_cases hq : q = p
  · subst hq
    exact (Bool.eq_not_of_ne (Ne.symm h.side_ne)).trans
      (Bool.eq_not_of_ne (Ne.symm h'.side_ne)).symm
  · exact (h.side_eq hq).symm.trans (h'.side_eq hq)

theorem Crosses.symm {p q : P} (h : X.Crosses p q) : X.Crosses q p :=
  fun a b => (h b a).imp fun _ hv => hv.symm

theorem Crosses.ne {p q : P} (h : X.Crosses p q) : p ≠ q := by
  rintro rfl
  obtain ⟨v, h₁, h₂⟩ := h true false
  exact Bool.noConfusion (h₁.symm.trans h₂)

/-- Four vertices realising the four quadrants of two hyperplanes show that they cross. -/
theorem crosses_of_quadrants {p q : P} {a b c d : V} (hab : X.side p a ≠ X.side p b)
    (hab' : X.side q a = X.side q b) (hac : X.side p a = X.side p c)
    (hac' : X.side q a ≠ X.side q c) (hbd : X.side p b = X.side p d)
    (hbd' : X.side q b ≠ X.side q d) : X.Crosses p q := by
  intro s t
  by_cases hs : X.side p a = s
  · by_cases ht : X.side q a = t
    · exact ⟨a, hs, ht⟩
    · exact ⟨c, hac.symm.trans hs, by
        cases t <;> cases hc : X.side q c <;> simp_all⟩
  · have hb : X.side p b = s := by
      cases s <;> cases hc : X.side p b <;> simp_all
    by_cases ht : X.side q a = t
    · exact ⟨b, hb, hab'.symm.trans ht⟩
    · exact ⟨d, hbd.symm.trans hb, by
        cases t <;> cases hd : X.side q d <;> simp_all⟩

/-- Consecutive edges with crossing hyperplanes are two sides of a square. -/
theorem exists_step_square {u v w : V} {p q : P} (hu : X.Step u p v) (hw : X.Step v q w)
    (hpq : X.Crosses p q) : ∃ x, X.Step u q x ∧ X.Step x p w := by
  obtain ⟨x, hx⟩ := X.exists_square u v w p q hu hw hpq
  have hx : X.Step u q x := hx
  refine ⟨x, hx, fun r => ?_⟩
  by_cases hrp : r = p
  · subst hrp
    simp only [iff_true]
    rw [← hx.side_eq hpq.ne, ← hw.side_eq hpq.ne]
    exact hu.side_ne
  · simp only [iff_false, ne_eq, not_not, hrp]
    by_cases hrq : r = q
    · subst hrq
      have := hu.side_eq hrp
      exact (Bool.eq_not_of_ne (Ne.symm hx.side_ne)).trans (by
        rw [this]; exact (Bool.eq_not_of_ne (Ne.symm hw.side_ne)).symm)
    · rw [← hx.side_eq hrq, hu.side_eq hrp, hw.side_eq hrq]

variable (X) in
/-- The labels `l` lead from the first vertex to the second. -/
inductive IsPath : V → List P → V → Prop
  | nil (v : V) : IsPath v [] v
  | cons {u v w : V} {p : P} {l : List P} :
      X.Step u p v → IsPath v l w → IsPath u (p :: l) w

theorem IsPath.append {u v w : V} {l l' : List P} (h : X.IsPath u l v) (h' : X.IsPath v l' w) :
    X.IsPath u (l ++ l') w := by
  induction h with
  | nil => exact h'
  | cons hs _ ih => exact IsPath.cons hs (ih h')

theorem IsPath.reverse {u v : V} {l : List P} (h : X.IsPath u l v) :
    X.IsPath v l.reverse u := by
  induction h with
  | nil => exact IsPath.nil _
  | cons hs _ ih => simpa using ih.append (IsPath.cons hs.symm (IsPath.nil _))

theorem IsPath.split {u w : V} {l l' : List P} (h : X.IsPath u (l ++ l') w) :
    ∃ v, X.IsPath u l v ∧ X.IsPath v l' w := by
  induction l generalizing u with
  | nil => exact ⟨u, IsPath.nil _, h⟩
  | cons p l ih =>
    cases h with
    | cons hs h =>
      obtain ⟨v, h₁, h₂⟩ := ih h
      exact ⟨v, IsPath.cons hs h₁, h₂⟩

/-- A hyperplane separates the ends of a path when it occurs an odd number of times. -/
theorem IsPath.side_ne_iff [DecidableEq P] {u v : V} {l : List P} (h : X.IsPath u l v) (q : P) :
    X.side q u ≠ X.side q v ↔ l.count q % 2 = 1 := by
  induction h with
  | nil => simp
  | @cons u v w p l hs _ ih =>
    by_cases hq : p = q
    · subst hq
      have := hs.side_ne
      rw [List.count_cons_self]
      cases hu : X.side p u <;> cases hv : X.side p v <;> cases hw : X.side p w <;>
        simp_all <;> omega
    · rw [List.count_cons_of_ne hq, hs.side_eq (Ne.symm hq)]
      exact ih

theorem IsPath.side_eq_of_notMem {u v : V} {l : List P} (h : X.IsPath u l v) {q : P}
    (hq : q ∉ l) : X.side q u = X.side q v := by
  classical
  exact by_contra fun hne =>
    absurd ((h.side_ne_iff q).1 hne) (by simp [List.count_eq_zero_of_not_mem hq])

theorem IsPath.side_ne_of_mem {u v : V} {l : List P} (h : X.IsPath u l v) (hl : l.Nodup) {q : P}
    (hq : q ∈ l) : X.side q u ≠ X.side q v := by
  classical
  exact (h.side_ne_iff q).2 (by simp [List.count_eq_one_of_mem hl hq])

/-- If one step and a path without repetitions that avoids its hyperplane are followed by a step
across the same hyperplane, the hyperplane crosses all those of the path. -/
theorem crosses_of_step_path_step {a b c d : V} {p q : P} {m : List P} (hab : X.Step a p b)
    (hm : X.IsPath b m c) (hcd : X.Step c p d) (hp : p ∉ m) (hnd : m.Nodup) (hq : q ∈ m) :
    X.Crosses p q := by
  have hqp : q ≠ p := fun h => hp (h ▸ hq)
  have hbc : X.side p b = X.side p c := hm.side_eq_of_notMem hp
  have hbc' : X.side q b ≠ X.side q c := hm.side_ne_of_mem hnd hq
  refine crosses_of_quadrants hab.side_ne (hab.side_eq hqp) (c := d) ?_ ?_ hbc hbc'
  · have h₁ := hab.side_ne
    have h₂ := hcd.side_ne
    revert h₁ h₂ hbc
    cases X.side p a <;> cases X.side p b <;> cases X.side p c <;> cases X.side p d <;> simp
  · rw [hab.side_eq hqp, ← hcd.side_eq hqp]
    exact hbc'

/-- A list with a repeated entry has one whose two copies enclose no repetition. -/
theorem exists_innermost_duplicate {l : List P} (h : ¬l.Nodup) :
    ∃ (l₁ : List P) (p : P) (m l₂ : List P),
      l = l₁ ++ p :: (m ++ p :: l₂) ∧ p ∉ m ∧ m.Nodup := by
  induction l with
  | nil => exact (h List.nodup_nil).elim
  | cons p l ih =>
    by_cases hl : l.Nodup
    · have hp : p ∈ l := by_contra fun hp => h (List.nodup_cons.2 ⟨hp, hl⟩)
      obtain ⟨m, l₂, rfl⟩ := List.append_of_mem hp
      have := List.nodup_append.1 hl
      exact ⟨[], p, m, l₂, rfl, fun hpm => this.2.2 p hpm p (by simp) rfl, this.1⟩
    · obtain ⟨l₁, q, m, l₂, rfl, hq⟩ := ih hl
      exact ⟨p :: l₁, q, m, l₂, rfl, hq⟩

/-- Two vertices are joined by a path that crosses each separating hyperplane once. -/
theorem exists_geodesic (v w : V) : ∃ l, X.IsPath v l w ∧ l.Nodup := by
  classical
  induction hn : (X.finite_separating v w).toFinset.card using Nat.strong_induction_on
    generalizing v with
  | _ n ih =>
    by_cases hvw : v = w
    · exact ⟨[], hvw ▸ IsPath.nil v, List.nodup_nil⟩
    obtain ⟨u, p, hp, hu⟩ := X.exists_step v w hvw
    have hu : X.Step v p u := hu
    have hpu : X.side p u = X.side p w := by
      have := hu.side_ne
      revert hp this
      cases X.side p v <;> cases X.side p u <;> cases X.side p w <;> simp
    have hsub : (X.finite_separating u w).toFinset ⊂ (X.finite_separating v w).toFinset := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨p, by simpa using hp, by simpa using hpu⟩
      · intro q
        by_cases hq : q = p
        · subst hq; simp [hpu]
        · simp [hu.side_eq hq]
    obtain ⟨l, hl, hnd⟩ := ih _ (hn ▸ Finset.card_lt_card hsub) u rfl
    refine ⟨p :: l, IsPath.cons hu hl, List.nodup_cons.2 ⟨fun hpl => ?_, hnd⟩⟩
    exact hl.side_ne_of_mem hnd hpl hpu

/-- Two vertices on one side of a hyperplane that are next to it are joined, within that side,
by hyperplanes that cross it. -/
theorem crosses_of_carrier {v v' w w' : V} {p : P} (hv : X.Step v p w) (hv' : X.Step v' p w')
    (hside : X.side p v = X.side p v') {l : List P} (hl : X.IsPath v l v') (hnd : l.Nodup) {q : P}
    (hq : q ∈ l) : X.Crosses p q :=
  crosses_of_step_path_step hv.symm hl hv' (fun hp => hl.side_ne_of_mem hnd hp hside) hnd hq

end HalfspaceSystem

end CubeComplex
