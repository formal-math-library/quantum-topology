import Mathlib.Data.List.Chain
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The cycles of a permutation as lists

The boundary walk of a face is a cycle of the permutation that takes each edge to the next one.
This file writes such cycles as lists and says how they change when new points are put in.

## Main definitions and results

* `Checks.PlaneMap.IsWalk`: the lists that run once through a cycle.
* `Checks.PlaneMap.IsWalk.insert_cut`: a new point that cuts a cycle.
* `Checks.PlaneMap.IsWalk.insert_pair`: two new points in a cycle.
-/

open Equiv

namespace Checks.PlaneMap

variable {D : Type*} {φ φ' : Perm D} {u v w l m : List D} {d e a b : D}

/-- The list `w` runs once through a cycle of the permutation `φ`. -/
def IsWalk (φ : Perm D) (w : List D) : Prop :=
  w.Nodup ∧ ∃ d l, w = d :: l ∧ (w ++ [d]).IsChain fun x y => φ x = y

/-- The walks with a given first point. -/
theorem isWalk_cons : IsWalk φ (d :: l) ↔
    (d :: l).Nodup ∧ (d :: l ++ [d]).IsChain fun x y => φ x = y := by
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨d, l, rfl, h⟩⟩
  rintro ⟨d', l', h, hc⟩
  obtain ⟨rfl, rfl⟩ := List.cons.inj h
  exact hc

namespace IsWalk

/-- A walk has a first point. -/
theorem ne_nil (h : IsWalk φ w) : w ≠ [] := by
  obtain ⟨-, d, l, rfl, -⟩ := h
  exact List.cons_ne_nil d l

/-- A walk may begin at any of its points. -/
theorem append_comm (h : IsWalk φ (u ++ v)) : IsWalk φ (v ++ u) := by
  rcases u with _ | ⟨d, u⟩
  · simpa using h
  rcases v with _ | ⟨e, v⟩
  · simpa using h
  rw [List.cons_append, isWalk_cons] at h ⊢
  refine ⟨?_, ?_⟩
  · have h1 := h.1
    rw [← List.cons_append, List.nodup_append_comm] at h1
    simpa using h1
  · have h1 := h.2
    have e1 : d :: (u ++ e :: v) ++ [d] = (d :: u) ++ e :: (v ++ [d]) := by simp
    have e2 : e :: (v ++ d :: u) ++ [e] = (e :: v) ++ d :: (u ++ [e]) := by simp
    rw [e1, List.isChain_split] at h1
    rw [e2, List.isChain_split]
    exact ⟨by simpa using h1.2, by simpa using h1.1⟩

/-- A walk contains the next point of each of its points. -/
theorem apply_mem (h : IsWalk φ w) (hd : d ∈ w) : φ d ∈ w := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hd
  have h1 := h.append_comm
  rw [List.cons_append, isWalk_cons] at h1
  have h2 : φ d ∈ v ++ u ++ [d] := by
    generalize v ++ u = l at h1
    rcases l with _ | ⟨e, l⟩
    · have h3 := h1.2
      simp only [List.cons_append, List.nil_append, List.isChain_pair] at h3
      simp [h3]
    · have h3 := h1.2
      simp only [List.cons_append, List.isChain_cons_cons] at h3
      simp [h3.1]
  simp only [List.mem_append, List.mem_cons] at h2 ⊢
  tauto

/-- Only the last point of a walk is followed by the first. -/
theorem apply_ne (h : IsWalk φ (d :: u ++ e :: v)) {x : D} (hx : x ∈ d :: u) : φ x ≠ d := by
  have hn := h.1
  obtain ⟨w, y, hy⟩ : ∃ w y, e :: v = w ++ [y] :=
    ⟨_, _, (List.dropLast_concat_getLast (List.cons_ne_nil e v)).symm⟩
  rw [hy] at h hn
  rw [List.cons_append, isWalk_cons] at h
  have e1 : d :: (u ++ (w ++ [y])) ++ [d] = (d :: u ++ w) ++ y :: [d] := by simp
  have h1 := h.2
  rw [e1, List.isChain_split, List.isChain_pair] at h1
  intro h2
  exact List.disjoint_of_nodup_append hn hx (by simp [φ.injective (h2.trans h1.2.symm)])

/-- A walk is a whole cycle. -/
theorem mem_of_sameCycle [Finite D] (h : IsWalk φ w) (hd : d ∈ w) (hde : φ.SameCycle d e) :
    e ∈ w := by
  obtain ⟨k, rfl⟩ := hde.exists_nat_pow_eq
  induction k with
  | zero => exact hd
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    exact h.apply_mem (ih ⟨k, rfl⟩)

/-- Permutations that agree on a walk have it in common. -/
theorem congr (h : IsWalk φ w) (h' : ∀ d ∈ w, φ' d = φ d) : IsWalk φ' w := by
  obtain ⟨hn, d, l, rfl, hc⟩ := h
  refine ⟨hn, d, l, rfl, hc.imp_of_mem_imp fun x y hx _ hxy => ?_⟩
  have hx' : x ∈ d :: l := by
    simp only [List.mem_append, List.mem_cons] at hx ⊢
    tauto
  rw [h' x hx', hxy]

end IsWalk

/-- A path of a permutation from the list `u` to the point `e` is changed at its end. -/
theorem isChain_change (h : (u ++ [e]).IsChain fun x y => φ x = y) (he : e ∉ u.tail)
    (h1 : ∀ x ∈ u, φ x ≠ e → φ' x = φ x) (h2 : ∀ x ∈ u, φ x = e → φ' x = b) :
    (u ++ [b]).IsChain fun x y => φ' x = y := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rcases u with _ | ⟨y, u⟩
    · simp only [List.cons_append, List.nil_append, List.isChain_pair] at h ⊢
      exact h2 x (by simp) h
    · simp only [List.cons_append, List.isChain_cons_cons, List.tail_cons] at h ih he ⊢
      refine ⟨?_, ih h.2 (fun he' => he (List.mem_cons_of_mem _ he'))
        (fun z hz => h1 z (List.mem_cons_of_mem _ hz)) fun z hz => h2 z (List.mem_cons_of_mem _ hz)⟩
      rw [h1 x (by simp) ?_, h.1]
      rw [h.1]
      rintro rfl
      exact he (by simp)

namespace IsWalk

/-- A cycle is cut by a new point `b`, which follows the last point before `e` and is followed by
`d`. -/
theorem insert_cut (h : IsWalk φ (d :: u ++ e :: v)) (hb : b ∉ d :: u)
    (h1 : ∀ x ∈ d :: u, φ x ≠ e → φ' x = φ x) (h2 : ∀ x ∈ d :: u, φ x = e → φ' x = b)
    (h3 : φ' b = d) : IsWalk φ' (d :: u ++ [b]) := by
  have hn := h.1
  rw [List.cons_append, isWalk_cons] at h ⊢
  have e1 : d :: (u ++ e :: v) ++ [d] = (d :: u) ++ e :: (v ++ [d]) := by simp
  have h4 := h.2
  rw [e1, List.isChain_split] at h4
  have he : e ∉ d :: u := fun he => List.disjoint_of_nodup_append hn he (by simp)
  refine ⟨?_, ?_⟩
  · rw [← List.cons_append, List.nodup_append]
    exact ⟨hn.of_append_left, by simp, fun x hx y hy => by
      rw [List.mem_singleton] at hy
      rintro rfl
      exact hb (hy ▸ hx)⟩
  · have e2 : d :: (u ++ [b]) ++ [d] = (d :: u) ++ b :: [d] := by simp
    rw [e2, List.isChain_split]
    exact ⟨isChain_change h4.1 (fun h => he (List.mem_of_mem_tail h)) h1 h2, by simpa using h3⟩

/-- Two new points `a` and `b` are put into a cycle, before the point `d`. -/
theorem insert_pair (h : IsWalk φ (d :: l)) (ha : a ∉ d :: l) (hb : b ∉ d :: l) (hab : a ≠ b)
    (h1 : ∀ x ∈ d :: l, φ x ≠ d → φ' x = φ x) (h2 : ∀ x ∈ d :: l, φ x = d → φ' x = a)
    (h3 : φ' a = b) (h4 : φ' b = d) : IsWalk φ' (d :: l ++ [a, b]) := by
  rw [isWalk_cons] at h
  rw [List.cons_append, isWalk_cons]
  refine ⟨?_, ?_⟩
  · rw [← List.cons_append, List.nodup_append]
    refine ⟨h.1, by simpa using hab, fun x hx y hy => ?_⟩
    rintro rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact ha hx
    · exact hb hx
  · have e2 : d :: (l ++ [a, b]) ++ [d] = (d :: l) ++ a :: [b, d] := by simp
    rw [e2, List.isChain_split]
    refine ⟨isChain_change h.2 (fun h' => ?_) h1 h2, by simp [h3, h4]⟩
    exact (List.nodup_cons.1 h.1).1 h'

end IsWalk

end Checks.PlaneMap
