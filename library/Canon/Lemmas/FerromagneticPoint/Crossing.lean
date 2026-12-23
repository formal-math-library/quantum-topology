/-
Paths that cross in a rectangle.
-/
import Mathlib.Algebra.CharP.Two
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Paths that cross in a rectangle

Two paths of the square lattice which stay in a rectangle, and whose four ends alternate on its
boundary, have a common vertex.  The proof follows one path and counts how often, modulo two, the
other one crosses the half line to the right of the present point.

## Main results

* `ComparisonTheorems.RandomBond.exists_mem_support_of_rimIndex`: the statement for walks.
* `ComparisonTheorems.RandomBond.exists_reflTransGen_of_rimIndex`: the same for two relations between
  neighbours, for instance *joined by a bond on which a configuration is constant*.
-/

open SimpleGraph

namespace ComparisonTheorems.RandomBond

/-- The square lattice. -/
noncomputable abbrev squareLattice : SimpleGraph (ℤ × ℤ) := hasse ℤ □ hasse ℤ

/-- Neighbours in the square lattice differ by one in one coordinate. -/
theorem squareLattice_adj {p q : ℤ × ℤ} : squareLattice.Adj p q ↔
    (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1) ∧ p.2 = q.2 ∨ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2) ∧ p.1 = q.1 := by
  simp [squareLattice, boxProd_adj, Order.covBy_iff_add_one_eq]

/-- How often, modulo two, a path of the lattice crosses the half line to the right of the point
`v + (0, 1 / 2)`. -/
def rayCrossings (v : ℤ × ℤ) : ∀ {p q : ℤ × ℤ}, squareLattice.Walk p q → ZMod 2
  | _, _, .nil => 0
  | p, _, .cons (v := q) _ Q =>
    (if p.1 = q.1 ∧ v.1 < p.1 ∧ (p.2 = v.2 ∧ q.2 = v.2 + 1 ∨ q.2 = v.2 ∧ p.2 = v.2 + 1) then 1
      else 0) + rayCrossings v Q

variable {v p q : ℤ × ℤ} {Q : squareLattice.Walk p q}

/-- One step to the right, away from the path, does not change the number of crossings. -/
theorem rayCrossings_add_right (h : (v.1 + 1, v.2) ∉ Q.support) :
    rayCrossings (v.1 + 1, v.2) Q = rayCrossings v Q := by
  induction Q with
  | nil => rfl
  | @cons a b c hab Q ih =>
    rw [Walk.support_cons, List.mem_cons, not_or] at h
    have hb : (v.1 + 1, v.2) ≠ b := fun e => h.2 (e ▸ Q.start_mem_support)
    have ha := h.1
    simp only [ne_eq, Prod.ext_iff] at hb ha
    rw [rayCrossings, rayCrossings, ih h.2]
    exact congrArg (· + _) (if_congr (by omega) rfl rfl)

/-- One step upwards, away from the path, changes the number of crossings if just one end of the
path lies to the right of the new point. -/
theorem rayCrossings_add_up (h : (v.1, v.2 + 1) ∉ Q.support) :
    rayCrossings (v.1, v.2 + 1) Q + rayCrossings v Q =
      (if v.1 < p.1 ∧ p.2 = v.2 + 1 then 1 else 0) +
        if v.1 < q.1 ∧ q.2 = v.2 + 1 then 1 else 0 := by
  induction Q with
  | nil =>
    simp only [rayCrossings, add_zero]
    exact (CharTwo.add_self_eq_zero _).symm
  | @cons a b c hab Q ih =>
    rw [Walk.support_cons, List.mem_cons, not_or] at h
    have hb : (v.1, v.2 + 1) ≠ b := fun e => h.2 (e ▸ Q.start_mem_support)
    have ha := h.1
    rw [squareLattice_adj] at hab
    simp only [ne_eq, Prod.ext_iff] at hb ha
    rw [rayCrossings, rayCrossings]
    have key : (if a.1 = b.1 ∧ v.1 < a.1 ∧ (a.2 = v.2 + 1 ∧ b.2 = v.2 + 1 + 1 ∨
          b.2 = v.2 + 1 ∧ a.2 = v.2 + 1 + 1) then (1 : ZMod 2) else 0) +
        (if a.1 = b.1 ∧ v.1 < a.1 ∧ (a.2 = v.2 ∧ b.2 = v.2 + 1 ∨ b.2 = v.2 ∧ a.2 = v.2 + 1)
          then 1 else 0) = (if v.1 < a.1 ∧ a.2 = v.2 + 1 then 1 else 0) +
            if v.1 < b.1 ∧ b.2 = v.2 + 1 then 1 else 0 := by
      split_ifs <;> first | rfl | (exfalso; omega)
    linear_combination key + ih h.2 +
      CharTwo.add_self_eq_zero (if v.1 < b.1 ∧ b.2 = v.2 + 1 then (1 : ZMod 2) else 0)

/-- A half line that stays on one side of the path does not cross it. -/
theorem rayCrossings_eq_zero (h : (∀ u ∈ Q.support, u.1 ≤ v.1) ∨ (∀ u ∈ Q.support, u.2 ≤ v.2) ∨
    ∀ u ∈ Q.support, v.2 < u.2) : rayCrossings v Q = 0 := by
  induction Q with
  | nil => rfl
  | @cons a b c hab Q ih =>
    simp only [Walk.support_cons, List.forall_mem_cons] at h
    have hb := Q.start_mem_support
    rw [rayCrossings, ih (h.imp And.right (Or.imp And.right And.right)), add_zero, if_neg]
    rcases h with h | h | h <;> have := h.1 <;> have := h.2 b hb <;> omega

/-- A path to the right of `v` crosses the half line an odd number of times if it joins the two
sides of its height. -/
theorem rayCrossings_of_le (h : ∀ u ∈ Q.support, v.1 ≤ u.1) (hv : v ∉ Q.support) :
    rayCrossings v Q = (if p.2 ≤ v.2 then 1 else 0) + if q.2 ≤ v.2 then 1 else 0 := by
  induction Q with
  | nil => exact (CharTwo.add_self_eq_zero _).symm
  | @cons a b c hab Q ih =>
    rw [Walk.support_cons, List.forall_mem_cons] at h
    rw [Walk.support_cons, List.mem_cons, not_or] at hv
    have hb : v ≠ b := fun e => hv.2 (e ▸ Q.start_mem_support)
    have hb' := h.2 b Q.start_mem_support
    have ha := hv.1
    have ha' := h.1
    rw [squareLattice_adj] at hab
    simp only [ne_eq, Prod.ext_iff] at hb ha
    rw [rayCrossings, ih h.2 hv.2, ← add_assoc]
    congr 1
    split_ifs <;> first | rfl | (exfalso; omega)

/-- The number of a boundary point of the rectangle with the sides `x = l`, `x = r`, `y = d` and
`y = t`, counted against the clock from the left end of the upper side. -/
def rimIndex (l r d t : ℤ) (v : ℤ × ℤ) : ℤ :=
  if v.2 = t then 2 * (t - d) + (r - l) + (r - v.1)
  else if v.1 = l then t - v.2
  else if v.2 = d then t - d + (v.1 - l)
  else t - d + (r - l) + (v.2 - d)

/-- The correction that an end `e` of a path on the boundary of a rectangle makes to the number of
crossings at the point `v`: with it the number is constant off the path. -/
def endPotential (r t : ℤ) (e v : ℤ × ℤ) : ZMod 2 :=
  if e.1 = r then (if e.2 ≤ v.2 then 1 else 0)
  else if e.2 = t then (if v.1 < e.1 ∧ v.2 = t then 1 else 0) else 0

/-- The share of an end does not change by one step to the right. -/
theorem endPotential_add_right {r t : ℤ} {e v : ℤ × ℤ} (h : (v.1 + 1, v.2) ≠ e) :
    endPotential r t e (v.1 + 1, v.2) = endPotential r t e v := by
  rw [ne_eq, Prod.ext_iff] at h
  unfold endPotential
  split_ifs <;> first | rfl | (exfalso; omega)

/-- How the share of an end changes by one step upwards. -/
theorem endPotential_add_up {l r d t : ℤ} {e v : ℤ × ℤ} (h : (v.1, v.2 + 1) ≠ e)
    (hv : v ∈ Set.Icc (l, d) (r, t)) (hv' : v.2 < t) (he : e ∈ Set.Icc (l, d) (r, t))
    (he' : e.1 = l ∨ e.1 = r ∨ e.2 = d ∨ e.2 = t) :
    endPotential r t e (v.1, v.2 + 1) + endPotential r t e v =
      if v.1 < e.1 ∧ e.2 = v.2 + 1 then 1 else 0 := by
  simp only [ne_eq, Prod.ext_iff, Set.mem_Icc, Prod.le_def] at h hv he
  unfold endPotential
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The number of a boundary point on each of the four sides. -/
theorem rimIndex_cases (l r d t : ℤ) (v : ℤ × ℤ) :
    v.2 = t ∧ rimIndex l r d t v = 2 * (t - d) + (r - l) + (r - v.1) ∨
    v.2 ≠ t ∧ v.1 = l ∧ rimIndex l r d t v = t - v.2 ∨
    v.2 ≠ t ∧ v.1 ≠ l ∧ v.2 = d ∧ rimIndex l r d t v = t - d + (v.1 - l) ∨
    v.2 ≠ t ∧ v.1 ≠ l ∧ v.2 ≠ d ∧ rimIndex l r d t v = t - d + (r - l) + (v.2 - d) := by
  unfold rimIndex
  split_ifs <;> simp_all

/-- On the boundary the share of an end `e` and its share in the number of crossings tell, but for a
constant, whether a point comes before `e` or after it. -/
theorem endPotential_eq {l r d t : ℤ} (hlr : l < r) (hdt : d < t) {e v : ℤ × ℤ} (hev : v ≠ e)
    (hv : v ∈ Set.Icc (l, d) (r, t)) (he : e ∈ Set.Icc (l, d) (r, t))
    (hv' : v.1 = l ∨ v.1 = r ∨ v.2 = d ∨ v.2 = t) (he' : e.1 = l ∨ e.1 = r ∨ e.2 = d ∨ e.2 = t) :
    (if v.1 = r ∨ v.2 = t then 0 else if v.1 = l then (if e.2 ≤ v.2 then 1 else 0)
      else if v.1 < e.1 ∧ e.2 = d then 1 else 0) + endPotential r t e v =
    (if rimIndex l r d t e < rimIndex l r d t v then 1 else 0) +
      if e.1 = r ∨ e.2 = t then 0 else 1 := by
  simp only [ne_eq, Prod.ext_iff, Set.mem_Icc, Prod.le_def] at hv he hev
  have h := rimIndex_cases l r d t v
  have h' := rimIndex_cases l r d t e
  generalize rimIndex l r d t v = i at *
  generalize rimIndex l r d t e = j at *
  unfold endPotential
  rcases h with h | h | h | h
  · rw [if_pos (Or.inr h.1)]
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [if_neg (by omega), if_pos h.2.1]
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [if_neg h.2.1]
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [if_pos (by omega)]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- Two paths in a rectangle whose ends alternate on the boundary have a common vertex. -/
theorem exists_mem_support_of_rimIndex {l r d t : ℤ} (hlr : l < r) (hdt : d < t) {a b : ℤ × ℤ}
    (P : squareLattice.Walk a b) (Q : squareLattice.Walk p q)
    (hP : ∀ v ∈ P.support, v ∈ Set.Icc (l, d) (r, t))
    (hQ : ∀ v ∈ Q.support, v ∈ Set.Icc (l, d) (r, t))
    (hab : ∀ v ∈ [a, b, p, q], v.1 = l ∨ v.1 = r ∨ v.2 = d ∨ v.2 = t)
    (hap : rimIndex l r d t a < rimIndex l r d t p)
    (hpb : rimIndex l r d t p < rimIndex l r d t b)
    (hbq : rimIndex l r d t b < rimIndex l r d t q) : ∃ v ∈ P.support, v ∈ Q.support := by
  by_contra! hPQ
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hab
  obtain ⟨ha, hb, hp, hq⟩ := hab
  have hpQ := Q.start_mem_support
  have hqQ := Q.end_mem_support
  have right (v : ℤ × ℤ) (hv : (v.1 + 1, v.2) ∉ Q.support) :
      rayCrossings (v.1 + 1, v.2) Q + endPotential r t p (v.1 + 1, v.2) +
        endPotential r t q (v.1 + 1, v.2) =
      rayCrossings v Q + endPotential r t p v + endPotential r t q v := by
    rw [rayCrossings_add_right hv, endPotential_add_right fun e => hv (e ▸ hpQ),
      endPotential_add_right fun e => hv (e ▸ hqQ)]
  have up (v : ℤ × ℤ) (hv : (v.1, v.2 + 1) ∉ Q.support) (h : v ∈ Set.Icc (l, d) (r, t))
      (h' : v.2 < t) : rayCrossings (v.1, v.2 + 1) Q + endPotential r t p (v.1, v.2 + 1) +
        endPotential r t q (v.1, v.2 + 1) =
      rayCrossings v Q + endPotential r t p v + endPotential r t q v := by
    have h1 := rayCrossings_add_up hv
    rw [← endPotential_add_up (fun e => hv (e ▸ hpQ)) h h' (hQ p hpQ) hp,
      ← endPotential_add_up (fun e => hv (e ▸ hqQ)) h h' (hQ q hqQ) hq] at h1
    have e2 : ∀ x : ZMod 2, x + x = 0 := CharTwo.add_self_eq_zero
    linear_combination h1 + e2 (endPotential r t p (v.1, v.2 + 1)) +
      e2 (endPotential r t q (v.1, v.2 + 1)) - e2 (rayCrossings v Q)
  have step {v w : ℤ × ℤ} (h : squareLattice.Adj v w) (hv : v ∈ Set.Icc (l, d) (r, t))
      (hw : w ∈ Set.Icc (l, d) (r, t)) (hvQ : v ∉ Q.support) (hwQ : w ∉ Q.support) :
      rayCrossings v Q + endPotential r t p v + endPotential r t q v =
        rayCrossings w Q + endPotential r t p w + endPotential r t q w := by
    obtain ⟨v₁, v₂⟩ := v
    obtain ⟨w₁, w₂⟩ := w
    simp only [squareLattice_adj] at h
    rcases h with ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩
    · exact (right (v₁, v₂) hwQ).symm
    · exact right (w₁, v₂) hvQ
    · exact (up (v₁, v₂) hwQ hv (by have := hw.2.2; simp only at this ⊢; omega)).symm
    · exact up (v₁, w₂) hvQ hw (by have := hv.2.2; simp only at this ⊢; omega)
  have const : rayCrossings a Q + endPotential r t p a + endPotential r t q a =
      rayCrossings b Q + endPotential r t p b + endPotential r t q b := by
    clear hap hpb hbq ha hb
    induction P with
    | nil => rfl
    | @cons a b c hab P ih =>
      rw [Walk.support_cons, List.forall_mem_cons] at hP hPQ
      exact (step hab hP.1 (hP.2 b P.start_mem_support) hPQ.1 (hPQ.2 b P.start_mem_support)).trans
        (ih hP.2 hPQ.2)
  have value (v : ℤ × ℤ) (h : v ∈ Set.Icc (l, d) (r, t)) (hvQ : v ∉ Q.support)
      (hv : v.1 = l ∨ v.1 = r ∨ v.2 = d ∨ v.2 = t) :
      rayCrossings v Q + endPotential r t p v + endPotential r t q v =
        ((if rimIndex l r d t p < rimIndex l r d t v then 1 else 0) +
          if p.1 = r ∨ p.2 = t then 0 else 1) +
        ((if rimIndex l r d t q < rimIndex l r d t v then 1 else 0) +
          if q.1 = r ∨ q.2 = t then 0 else 1) := by
    rw [← endPotential_eq hlr hdt (ne_of_mem_of_not_mem hpQ hvQ).symm h (hQ p hpQ) hv hp,
      ← endPotential_eq hlr hdt (ne_of_mem_of_not_mem hqQ hvQ).symm h (hQ q hqQ) hv hq]
    have : rayCrossings v Q =
        (if v.1 = r ∨ v.2 = t then 0 else if v.1 = l then (if p.2 ≤ v.2 then 1 else 0)
          else if v.1 < p.1 ∧ p.2 = d then 1 else 0) +
        if v.1 = r ∨ v.2 = t then 0 else if v.1 = l then (if q.2 ≤ v.2 then 1 else 0)
          else if v.1 < q.1 ∧ q.2 = d then 1 else 0 := by
      by_cases h1 : v.1 = r ∨ v.2 = t
      · rw [if_pos h1, if_pos h1, add_zero]
        exact rayCrossings_eq_zero (h1.imp (fun h u hu => (hQ u hu).2.1.trans_eq h.symm)
          fun h => .inl fun u hu => (hQ u hu).2.2.trans_eq h.symm)
      rw [if_neg h1, if_neg h1]
      by_cases h2 : v.1 = l
      · rw [if_pos h2, if_pos h2]
        exact rayCrossings_of_le (fun u hu => h2 ▸ (hQ u hu).1.1) hvQ
      rw [if_neg h2, if_neg h2]
      obtain ⟨x, y⟩ := v
      obtain rfl : y = d := by simp only at hv h1 h2; omega
      have h3 := rayCrossings_add_up (v := (x, y - 1)) (Q := Q) (by simpa using hvQ)
      rw [rayCrossings_eq_zero (v := (x, y - 1))
        (.inr <| .inr fun u hu => (sub_one_lt y).trans_le (hQ u hu).1.2)] at h3
      simpa using h3
    rw [this]
    ring
  rw [value a (hP a P.start_mem_support) (hPQ a P.start_mem_support) ha,
    value b (hP b P.end_mem_support) (hPQ b P.end_mem_support) hb, if_neg hap.not_gt, if_pos hpb,
    if_neg (hap.trans (hpb.trans hbq)).not_gt, if_neg hbq.not_gt] at const
  exact one_ne_zero (α := ZMod 2) (by linear_combination -const)

/-- Two relations between neighbours in a rectangle that join boundary points alternately have a
common point. -/
theorem exists_reflTransGen_of_rimIndex {l r d t : ℤ} (hlr : l < r) (hdt : d < t) {a b : ℤ × ℤ}
    {R S : ℤ × ℤ → ℤ × ℤ → Prop}
    (hR : ∀ u v, R u v → squareLattice.Adj u v ∧ v ∈ Set.Icc (l, d) (r, t))
    (hS : ∀ u v, S u v → squareLattice.Adj u v ∧ v ∈ Set.Icc (l, d) (r, t))
    (ha : a ∈ Set.Icc (l, d) (r, t)) (hp : p ∈ Set.Icc (l, d) (r, t))
    (hab : ∀ v ∈ [a, b, p, q], v.1 = l ∨ v.1 = r ∨ v.2 = d ∨ v.2 = t)
    (hap : rimIndex l r d t a < rimIndex l r d t p)
    (hpb : rimIndex l r d t p < rimIndex l r d t b)
    (hbq : rimIndex l r d t b < rimIndex l r d t q)
    (hP : Relation.ReflTransGen R a b) (hQ : Relation.ReflTransGen S p q) :
    ∃ v, (Relation.ReflTransGen R a v ∧ Relation.ReflTransGen R v b) ∧
      Relation.ReflTransGen S p v ∧ Relation.ReflTransGen S v q := by
  have walk {R : ℤ × ℤ → ℤ × ℤ → Prop}
      (hR : ∀ u v, R u v → squareLattice.Adj u v ∧ v ∈ Set.Icc (l, d) (r, t)) {a b : ℤ × ℤ}
      (h : Relation.ReflTransGen R a b) : ∃ P : squareLattice.Walk a b,
        ∀ v ∈ P.support, Relation.ReflTransGen R a v ∧ Relation.ReflTransGen R v b := by
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨.nil, by simp [Relation.ReflTransGen.refl]⟩
    | @head a c hac hcb ih =>
      obtain ⟨P, hP⟩ := ih
      refine ⟨.cons (hR _ _ hac).1 P, ?_⟩
      rw [Walk.support_cons, List.forall_mem_cons]
      exact ⟨⟨.refl, hcb.head hac⟩, fun v hv => ⟨(hP v hv).1.head hac, (hP v hv).2⟩⟩
  have mem {R : ℤ × ℤ → ℤ × ℤ → Prop}
      (hR : ∀ u v, R u v → squareLattice.Adj u v ∧ v ∈ Set.Icc (l, d) (r, t)) {a b : ℤ × ℤ}
      (ha : a ∈ Set.Icc (l, d) (r, t)) (h : Relation.ReflTransGen R a b) :
      b ∈ Set.Icc (l, d) (r, t) := by
    cases h with
    | refl => exact ha
    | tail _ h => exact (hR _ _ h).2
  obtain ⟨P, hP'⟩ := walk hR hP
  obtain ⟨Q, hQ'⟩ := walk hS hQ
  obtain ⟨v, hv, hv'⟩ := exists_mem_support_of_rimIndex hlr hdt P Q
    (fun v hv => mem hR ha (hP' v hv).1) (fun v hv => mem hS hp (hQ' v hv).1) hab hap hpb hbq
  exact ⟨v, hP' v hv, hQ' v hv'⟩

end ComparisonTheorems.RandomBond
