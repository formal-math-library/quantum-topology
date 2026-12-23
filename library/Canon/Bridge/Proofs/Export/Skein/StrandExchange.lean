import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exchange of signs along two parallel strands

A diagram in normal position on a triangulated surface meets the sides of the triangles in places.
An arc in a triangle joins two places, and each place is seen from both sides of its edge. A set of
negative places is *steady* if the two views of a place have one sign, the number of negative places
on each side is prescribed and certain sums of weights over the negative places are not negative.

Two arcs of one corner whose signs are unequal in opposite ways form a *defect*. The signs of the
two strands are exchanged where the strands leave the corner. Then the defect is gone or has moved
along the strands to the next triangle. It cannot move for ever, so there is a steady set without
defects.

## Main results

* `Export.StrandSystem.exists_isSteady_forall_not_isDefect`
-/

open Finset

namespace Export

/-- The places of a diagram on the sides of the triangles of a surface, with the arcs in the
triangles, the edges, and weights that get smaller along each side. -/
structure StrandSystem (P S ι : Type*) where
  /-- The other end of the arc at a place. -/
  turn : P → P
  /-- The place on the other side of the edge. -/
  cross : P → P
  /-- The side of a place. -/
  side : P → S
  /-- The number of a place on its side. -/
  place : P → ℕ
  /-- The weights. -/
  weight : ι → P → ℤ
  /-- A number that tells the two corners at a side apart. -/
  kind : P → ℤ
  turn_turn (p : P) : turn (turn p) = p
  cross_cross (p : P) : cross (cross p) = p
  side_turn_ne (p : P) : side (turn p) ≠ side p
  side_cross {p q : P} : side p = side q → side (cross p) = side (cross q)
  place_cross {p q : P} : side p = side q → place p < place q → place (cross q) < place (cross p)
  place_turn {p q : P} : side p = side q → side (turn p) = side (turn q) → place p < place q →
    place (turn q) < place (turn p)
  weight_turn (i : ι) (p : P) : weight i (turn p) = -weight i p
  weight_le {p q : P} (i : ι) : side p = side q → place p < place q → weight i q ≤ weight i p
  weight_le_add_one {p q : P} (i : ι) : side p = side q → weight i p ≤ weight i q + 1
  kind_le {p q : P} : side p = side q → place p < place q → kind q ≤ kind p
  kind_eq_iff {p q : P} : side p = side q → (kind p = kind q ↔ side (turn p) = side (turn q))

namespace StrandSystem

variable {P S ι : Type*} [DecidableEq P] (X : StrandSystem P S ι)

/-- The set `A` of negative places is steady, with `m` negative places on the sides. -/
structure IsSteady [DecidableEq S] (m : S → ℤ) (A : Finset P) : Prop where
  cross_mem_iff (p : P) : X.cross p ∈ A ↔ p ∈ A
  side_cross_ne {p : P} : p ∈ A → X.side (X.cross p) ≠ X.side p
  sum_weight (i : ι) : 0 ≤ ∑ p ∈ A, X.weight i p
  sum_side (σ : S) : ∑ p ∈ A, (if X.side p = σ then 1 else 0) = m σ

/-- The arcs at the places `x` and `y` of a side form a defect of `A`, which can be moved away from
their corner through this side. -/
structure IsDefect (A : Finset P) (x y : P) : Prop where
  side_eq : X.side x = X.side y
  side_turn_eq : X.side (X.turn x) = X.side (X.turn y)
  lt : X.place y < X.place x
  notMem : x ∉ A
  mem : y ∈ A
  turn_mem : X.turn x ∈ A
  turn_notMem : X.turn y ∉ A
  one_le (i : ι) : X.weight i x < X.weight i y → 1 ≤ ∑ p ∈ A, X.weight i p

/-- The number of ends of arcs with unequal signs. -/
def uneven [Fintype P] (A : Finset P) : ℤ :=
  ∑ p, if p ∈ A ↔ X.turn p ∈ A then 0 else 1

/-- The number of ends of arcs with unequal signs, less the sum of the kinds. -/
def energy [Fintype P] (A : Finset P) : ℤ :=
  X.uneven A - ∑ p ∈ A, X.kind p

/-- The signs are exchanged at the places `x` and `y` and on the other side of the edge. -/
def exchange (A : Finset P) (x y : P) : Finset P :=
  insert (X.cross x) ((insert x (A.erase y)).erase (X.cross y))

/-- A sum over a set in which one place is replaced by another. -/
theorem sum_insert_erase (g : P → ℤ) {A : Finset P} {p q : P} (hp : p ∉ A) (hq : q ∈ A) :
    ∑ r ∈ insert p (A.erase q), g r = ∑ r ∈ A, g r + g p - g q := by
  rw [sum_insert fun h => hp (mem_of_mem_erase h), ← add_sum_erase A g hq]
  ring

/-- A new negative place changes the number of ends of arcs with unequal signs by two. -/
theorem uneven_insert [Fintype P] {A : Finset P} {p : P} (hp : p ∉ A) :
    X.uneven (insert p A) = X.uneven A + if X.turn p ∈ A then -2 else 2 := by
  have hne : X.turn p ≠ p := fun h => X.side_turn_ne p (congrArg X.side h)
  have key : ∀ r, (if r ∈ insert p A ↔ X.turn r ∈ insert p A then (0 : ℤ) else 1) =
      (if r ∈ A ↔ X.turn r ∈ A then 0 else 1) +
        ((if r = p then (if X.turn p ∈ A then -1 else 1) else 0) +
          if r = X.turn p then (if X.turn p ∈ A then -1 else 1) else 0) := fun r => by
    by_cases h1 : r = p
    · subst h1
      by_cases h : X.turn r ∈ A <;> simp [hp, h, hne, hne.symm]
    by_cases h2 : r = X.turn p
    · subst h2
      by_cases h : X.turn p ∈ A <;> simp [hp, h, hne, X.turn_turn]
    · have h3 : X.turn r ≠ p := fun h => h2 (by rw [← h, X.turn_turn])
      simp [h1, h2, h3]
  rw [uneven, sum_congr rfl fun r _ => key r, sum_add_distrib, sum_add_distrib,
    sum_ite_eq' univ p, sum_ite_eq' univ (X.turn p), uneven]
  simp only [mem_univ, if_true]
  split_ifs <;> ring

/-- The number of ends of arcs with unequal signs after a negative place is made positive. -/
theorem uneven_erase [Fintype P] {A : Finset P} {p : P} (hp : p ∈ A) :
    X.uneven (A.erase p) = X.uneven A + if X.turn p ∈ A then 2 else -2 := by
  have h := X.uneven_insert (notMem_erase p A)
  have hne : X.turn p ≠ p := fun h => X.side_turn_ne p (congrArg X.side h)
  rw [insert_erase hp] at h
  by_cases ht : X.turn p ∈ A
  · rw [if_pos (mem_erase.mpr ⟨hne, ht⟩)] at h
    rw [if_pos ht, h]
    ring
  · rw [if_neg fun h => ht (mem_of_mem_erase h)] at h
    rw [if_neg ht, h]
    ring

variable {X} [DecidableEq S] {m : S → ℤ} {A : Finset P} {x y : P}

namespace IsDefect

variable (hA : X.IsSteady m A) (h : X.IsDefect A x y)

include h in
omit [DecidableEq P] [DecidableEq S] in
theorem side_cross_eq : X.side (X.cross x) = X.side (X.cross y) := X.side_cross h.side_eq

include h in
omit [DecidableEq P] [DecidableEq S] in
theorem place_cross_lt : X.place (X.cross x) < X.place (X.cross y) :=
  X.place_cross h.side_eq.symm h.lt

include hA h in
omit [DecidableEq P] in
theorem cross_notMem : X.cross x ∉ A := fun hx => h.notMem ((hA.cross_mem_iff x).mp hx)

include hA h in
omit [DecidableEq P] in
theorem cross_mem : X.cross y ∈ A := (hA.cross_mem_iff y).mpr h.mem

include hA h in
omit [DecidableEq P] in
theorem side_cross_ne : X.side (X.cross x) ≠ X.side x := by
  rw [h.side_cross_eq, h.side_eq]
  exact hA.side_cross_ne h.mem

include hA h in
/-- The place on the other side of the edge is positive until the signs are exchanged there. -/
theorem cross_notMem_insert : X.cross x ∉ insert x (A.erase y) := by
  simp only [mem_insert, mem_erase, not_or, not_and]
  exact ⟨fun hx => h.side_cross_ne hA (congrArg X.side hx), fun _ => h.cross_notMem hA⟩

include hA h in
/-- The place on the other side of the edge is negative until the signs are exchanged there. -/
theorem cross_mem_insert : X.cross y ∈ insert x (A.erase y) :=
  mem_insert_of_mem (mem_erase.mpr
    ⟨fun hy => hA.side_cross_ne h.mem (congrArg X.side hy), h.cross_mem hA⟩)

include hA h in
/-- A sum over the negative places after the exchange of signs. -/
theorem sum_exchange (g : P → ℤ) : ∑ p ∈ X.exchange A x y, g p =
    ∑ p ∈ A, g p + (g x - g y) + (g (X.cross x) - g (X.cross y)) := by
  rw [exchange, sum_insert_erase g (h.cross_notMem_insert hA) (h.cross_mem_insert hA),
    sum_insert_erase g h.notMem h.mem]
  ring

include hA h in
theorem mem_exchange {p : P} : p ∈ X.exchange A x y ↔
    p = x ∨ p = X.cross x ∨ p ∈ A ∧ p ≠ y ∧ p ≠ X.cross y := by
  have hx : x ≠ X.cross y := fun hx => h.notMem (hx ▸ h.cross_mem hA)
  simp only [exchange, mem_insert, mem_erase]
  constructor
  · rintro (h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩)
    exacts [Or.inr (Or.inl h1), Or.inl h2, Or.inr (Or.inr ⟨h3, h2, h1⟩)]
  · rintro (h1 | h1 | ⟨h1, h2, h3⟩)
    exacts [Or.inr ⟨h1 ▸ hx, Or.inl h1⟩, Or.inl h1, Or.inr ⟨h3, Or.inr ⟨h2, h1⟩⟩]

include hA h in
omit [DecidableEq P] in
/-- The sum of the weights near the first side after the exchange of signs. -/
theorem sum_weight_add_nonneg (i : ι) :
    0 ≤ ∑ p ∈ A, X.weight i p + (X.weight i x - X.weight i y) := by
  have h1 := hA.sum_weight i
  have h2 := X.weight_le_add_one i h.side_eq.symm
  by_cases h3 : X.weight i x < X.weight i y
  · linarith [h.one_le i h3]
  · linarith

include hA h in
/-- The exchange of signs keeps a set steady. -/
theorem isSteady_exchange : X.IsSteady m (X.exchange A x y) where
  cross_mem_iff p := by
    have key : ∀ p, p ∈ X.exchange A x y → X.cross p ∈ X.exchange A x y := fun p => by
      rw [h.mem_exchange hA, h.mem_exchange hA]
      rintro (rfl | rfl | ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (X.cross_cross x)
      · refine Or.inr (Or.inr ⟨(hA.cross_mem_iff p).mpr h1, fun h4 => h3 ?_, fun h4 => h2 ?_⟩)
        · rw [← h4, X.cross_cross]
        · rw [← X.cross_cross p, h4, X.cross_cross]
    exact ⟨fun hp => X.cross_cross p ▸ key _ hp, key p⟩
  side_cross_ne {p} := by
    rw [h.mem_exchange hA]
    rintro (rfl | rfl | ⟨h1, -, -⟩)
    · exact h.side_cross_ne hA
    · rw [X.cross_cross]
      exact (h.side_cross_ne hA).symm
    · exact hA.side_cross_ne h1
  sum_weight i := by
    rw [h.sum_exchange hA]
    linarith [h.sum_weight_add_nonneg hA i, X.weight_le i h.side_cross_eq h.place_cross_lt]
  sum_side σ := by
    rw [h.sum_exchange hA, hA.sum_side, h.side_eq, h.side_cross_eq]
    ring

include hA h in
/-- The exchange of signs does not raise the energy, and if it keeps the energy, the defect has
moved along the strands to the next triangle. -/
theorem energy_exchange [Fintype P] : X.energy (X.exchange A x y) ≤ X.energy A ∧
    (X.energy (X.exchange A x y) = X.energy A →
      X.IsDefect (X.exchange A x y) (X.turn (X.cross x)) (X.turn (X.cross y))) := by
  have hk : X.kind x = X.kind y := (X.kind_eq_iff h.side_eq).mpr h.side_turn_eq
  have hk' := X.kind_le h.side_cross_eq h.place_cross_lt
  have h1 : X.uneven (A.erase y) = X.uneven A - 2 := by
    rw [X.uneven_erase h.mem, if_neg h.turn_notMem]
    ring
  have h2 : X.uneven (insert x (A.erase y)) = X.uneven A - 4 := by
    rw [X.uneven_insert fun hx => h.notMem (mem_of_mem_erase hx), h1, if_pos]
    · ring
    · exact mem_erase.mpr
        ⟨fun hx => X.side_turn_ne x (by rw [hx, h.side_eq]), h.turn_mem⟩
  set B := insert x (A.erase y) with hB
  have hyB : X.cross y ∈ B := h.cross_mem_insert hA
  have hxB : X.cross x ∉ B.erase (X.cross y) := fun hx =>
    h.cross_notMem_insert hA (mem_of_mem_erase hx)
  have h3 := X.uneven_erase hyB
  have h4 := X.uneven_insert hxB
  have hE : X.energy (X.exchange A x y) = X.energy A - 4 +
      (if X.turn (X.cross y) ∈ B then 2 else -2) +
      (if X.turn (X.cross x) ∈ B.erase (X.cross y) then -2 else 2) -
      (X.kind (X.cross x) - X.kind (X.cross y)) := by
    rw [energy, h.sum_exchange hA, hk, exchange, ← hB, h4, h3, h2, energy]
    ring
  have hle : X.energy (X.exchange A x y) ≤ X.energy A := by
    rw [hE]
    split_ifs <;> linarith
  refine ⟨hle, fun heq => ?_⟩
  rw [hE] at heq
  have hy' : X.turn (X.cross y) ∈ B := by
    by_contra hn
    rw [if_neg hn] at heq
    split_ifs at heq <;> linarith
  have hx' : X.turn (X.cross x) ∉ B.erase (X.cross y) := by
    intro hn
    rw [if_pos hy', if_pos hn] at heq
    linarith
  rw [if_pos hy', if_neg hx'] at heq
  have hs : X.side (X.turn (X.cross x)) = X.side (X.turn (X.cross y)) :=
    (X.kind_eq_iff h.side_cross_eq).mp (by linarith)
  refine ⟨hs, ?_, X.place_turn h.side_cross_eq hs h.place_cross_lt, ?_, ?_, ?_, ?_, fun i hi => ?_⟩
  · rw [X.turn_turn, X.turn_turn]
    exact h.side_cross_eq
  · rw [exchange, mem_insert, not_or]
    exact ⟨fun hx => X.side_turn_ne _ (congrArg X.side hx), hx'⟩
  · exact mem_insert_of_mem (mem_erase.mpr
      ⟨fun hx => X.side_turn_ne _ (congrArg X.side hx), hy'⟩)
  · rw [X.turn_turn]
    exact mem_insert_self _ _
  · rw [X.turn_turn, exchange, mem_insert, not_or]
    exact ⟨fun hx => h.place_cross_lt.ne' (congrArg X.place hx), notMem_erase _ _⟩
  · rw [X.weight_turn, X.weight_turn] at hi
    rw [h.sum_exchange hA]
    linarith [h.sum_weight_add_nonneg hA i]

end IsDefect

/-- A defect cannot move along two strands for ever. -/
theorem false_of_periodic {A : ℕ → Finset P} {x y : ℕ → P} {M : ℕ} (hM : 0 < M)
    (hA : ∀ t, X.IsSteady m (A t)) (h : ∀ t, X.IsDefect (A t) (x t) (y t))
    (hx : ∀ t, x (t + 1) = X.turn (X.cross (x t))) (hy : ∀ t, y (t + 1) = X.turn (X.cross (y t)))
    (hs : ∀ t, A (t + 1) = X.exchange (A t) (x t) (y t)) (hAM : A M = A 0)
    (hyM : ∀ t, y (t + M) = y t) : False := by
  obtain ⟨k, hk, hk'⟩ : ∃ k, x 0 ∈ A k ∧ x 0 ∉ A (k + 1) := by
    by_contra! hn
    have key : ∀ k, x 0 ∈ A (k + 1) := fun k => by
      induction k with
      | zero =>
        rw [hs, (h 0).mem_exchange (hA 0)]
        exact Or.inl rfl
      | succ k ih => exact hn _ ih
    refine (h 0).notMem (hAM ▸ ?_)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
    exact key n
  have hxk : x 0 = y k ∨ x 0 = X.cross (y k) := by
    by_contra! hn
    refine hk' ?_
    rw [hs, (h k).mem_exchange (hA k)]
    exact Or.inr (Or.inr ⟨hk, hn⟩)
  obtain hxk | hxk := hxk
  · have key : ∀ t, x t = y (t + k) := fun t => by
      induction t with
      | zero => rw [hxk, Nat.zero_add]
      | succ t ih => rw [hx, ih, ← hy, Nat.add_right_comm]
    have hmono : StrictMono fun n => X.place (y (n * k)) := strictMono_nat_of_lt_succ fun n => by
      have := (h (n * k)).lt
      rwa [key, ← Nat.succ_mul] at this
    have hper : ∀ n, y (M * n) = y 0 := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [Nat.mul_succ, hyM, ih]
    have := hmono hM
    simp only [Nat.zero_mul, hper] at this
    exact lt_irrefl _ this
  · have key : ∀ t s, t + s = k → x t = X.cross (y s) := fun t => by
      induction t with
      | zero => exact fun s hs => by rw [hxk, ← hs, Nat.zero_add]
      | succ t ih =>
        exact fun s hs => by rw [hx, ih (s + 1) (by omega), X.cross_cross, hy, X.turn_turn]
    obtain ⟨c, hc | hc⟩ := Nat.even_or_odd' k
    · have h1 := (hA c).side_cross_ne (h c).mem
      rw [← key c c (by omega), (h c).side_eq] at h1
      exact h1 rfl
    · have h1 := X.side_turn_ne (X.cross (y c))
      rw [← hy, ← (h c).side_cross_eq, key c (c + 1) (by omega), X.cross_cross] at h1
      exact h1 rfl

/-- If there is a steady set, there is a steady set without defects. -/
theorem exists_isSteady_forall_not_isDefect [Finite P] (hA : X.IsSteady m A) :
    ∃ B, X.IsSteady m B ∧ ∀ x y, ¬ X.IsDefect B x y := by
  classical
  have := Fintype.ofFinite P
  obtain ⟨B, hB, hmin⟩ := exists_min_image (univ.filter (X.IsSteady m)) X.energy
    ⟨A, mem_filter.mpr ⟨mem_univ A, hA⟩⟩
  have hB := (mem_filter.mp hB).2
  have hmin : ∀ C, X.IsSteady m C → X.energy B ≤ X.energy C := fun C hC =>
    hmin C (mem_filter.mpr ⟨mem_univ C, hC⟩)
  refine ⟨B, hB, fun x y hxy => ?_⟩
  let T := {s : Finset P × P × P //
    X.IsSteady m s.1 ∧ X.energy s.1 = X.energy B ∧ X.IsDefect s.1 s.2.1 s.2.2}
  let step : T → T := fun s =>
    have h1 := s.2.2.2.isSteady_exchange s.2.1
    have h2 := s.2.2.2.energy_exchange s.2.1
    have h3 := le_antisymm h2.1 (s.2.2.1.trans_le (hmin _ h1))
    ⟨(X.exchange s.1.1 s.1.2.1 s.1.2.2, X.turn (X.cross s.1.2.1), X.turn (X.cross s.1.2.2)),
      h1, h3.trans s.2.2.1, h2.2 h3⟩
  obtain ⟨s, M, hM, hs⟩ : ∃ s M, 0 < M ∧ step^[M] s = s := by
    obtain ⟨i, j, hij, heq⟩ :=
      Finite.exists_ne_map_eq_of_infinite fun n => step^[n] ⟨(B, x, y), hB, rfl, hxy⟩
    obtain hij | hij := hij.lt_or_gt
    · refine ⟨_, j - i, Nat.sub_pos_of_lt hij, Eq.trans ?_ heq.symm⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
    · refine ⟨_, i - j, Nat.sub_pos_of_lt hij, Eq.trans ?_ heq⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
  have hstep : ∀ t, step^[t + 1] s = step (step^[t] s) := fun t =>
    Function.iterate_succ_apply' step t s
  exact false_of_periodic (A := fun t => (step^[t] s).1.1) (x := fun t => (step^[t] s).1.2.1)
    (y := fun t => (step^[t] s).1.2.2) hM (fun t => (step^[t] s).2.1) (fun t => (step^[t] s).2.2.2)
    (fun t => by rw [hstep]) (fun t => by rw [hstep]) (fun t => by rw [hstep])
    (by rw [hs]; rfl) fun t => by rw [Function.iterate_add_apply, hs]

end StrandSystem

end Export
