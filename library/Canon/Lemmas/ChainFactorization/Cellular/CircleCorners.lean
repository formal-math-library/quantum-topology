/-
The corners along a closed incoming circle.
-/
import Canon.ChainFactorization.CellularGluing
import Canon.Lemmas.ChainFactorization.Cellular.ItemSurface

/-!
# Corners along a circle

The corners that gluing reads along the circle of a closed incoming boundary at a slot `s` are
the orbit of `s` under the boundary step: they are distinct, begin with `s`, and each is followed
by the next one in cyclic order.

* `ChainFactorization.IsCircleList`: these three properties, with the closedness of the orbit.
* `ChainFactorization.CellList.isCircleList_circleCorners`: they hold of `circleCorners`.
-/

universe u

namespace ChainFactorization

open List

/-- A list runs once around the orbit of `s` under `f`, starting at `s`. -/
structure IsCircleList (f : Equiv.Perm ℕ) (s : ℕ) (C : List ℕ) : Prop where
  head : ∃ C', C = s :: C'
  nodup : C.Nodup
  step : ∀ x ∈ C, f x = C.formPerm x

namespace IsCircleList

variable {f : Equiv.Perm ℕ} {s : ℕ} {C : List ℕ} (h : IsCircleList f s C)
include h

theorem self_mem : s ∈ C := by
  obtain ⟨C', rfl⟩ := h.head
  exact List.mem_cons_self

/-- The orbit is closed under the step. -/
theorem apply_mem {x : ℕ} (hx : x ∈ C) : f x ∈ C := by
  rw [h.step x hx]
  exact List.formPerm_apply_mem_of_mem hx

/-- The orbit is closed under stepping back. -/
theorem mem_of_apply_mem {x : ℕ} (hx : f x ∈ C) : x ∈ C := by
  have h' : f (C.formPerm.symm (f x)) = f x := by
    have hm : C.formPerm.symm (f x) ∈ C :=
      List.mem_of_formPerm_apply_mem (by rwa [Equiv.apply_symm_apply])
    rw [h.step _ hm, Equiv.apply_symm_apply]
  have hm : C.formPerm.symm (f x) ∈ C :=
    List.mem_of_formPerm_apply_mem (by rwa [Equiv.apply_symm_apply])
  rwa [f.injective h'] at hm

/-- The last corner steps to `s`. -/
theorem apply_last {P : List ℕ} {x : ℕ} (hC : C = P ++ [x]) : f x = s := by
  rw [h.step x (by simp [hC])]
  refine formPerm_eq_of_infix h.nodup ?_
  obtain ⟨C', hC'⟩ := h.head
  refine ⟨P, C', ?_⟩
  conv_rhs => arg 2; rw [hC']
  rw [hC]
  simp

/-- A corner steps to the one that follows it. -/
theorem apply_next {P Q : List ℕ} {x y : ℕ} (hC : C = P ++ x :: y :: Q) : f x = y := by
  rw [h.step x (by simp [hC])]
  exact formPerm_eq_of_infix h.nodup ⟨P, Q ++ C, by simp [hC]⟩

/-- What holds at `s` and passes along the step holds at every corner. -/
theorem forall_mem {P : ℕ → Prop} (hs : P s) (hP : ∀ x, P x → P (f x)) : ∀ x ∈ C, P x := by
  intro x hx
  obtain ⟨A, Q, hC⟩ := List.append_of_mem hx
  clear hx
  induction A using List.reverseRecOn generalizing x Q with
  | nil =>
    obtain ⟨C', hC'⟩ := h.head
    rw [hC'] at hC
    obtain ⟨rfl, -⟩ := List.cons.inj hC
    exact hs
  | append_singleton A z ih =>
    have hz := h.apply_next (P := A) (Q := Q) (x := z) (y := x) (by simpa using hC)
    exact hz ▸ hP z (ih (x := z) (Q := x :: Q) (by simpa using hC))

/-- Any two corners lie on one cycle. -/
theorem sameCycle {x : ℕ} (hx : x ∈ C) : f.SameCycle s x :=
  h.forall_mem (Equiv.Perm.SameCycle.refl _ _) (fun _ => Equiv.Perm.sameCycle_apply_right.2) x hx

end IsCircleList

/-- The orbit of a point that `f` keeps inside a finite set returns, and up to then it lists
distinct points. -/
theorem exists_period {f : Equiv.Perm ℕ} {s : ℕ} {S : List ℕ} (hs : s ∈ S)
    (hS : ∀ a ∈ S, f a ∈ S) :
    ∃ p, 0 < p ∧ p ≤ S.length ∧ f^[p] s = s ∧ ∀ k, 0 < k → k < p → f^[k] s ≠ s := by
  classical
  have hmem : ∀ k, f^[k] s ∈ S := fun k => by
    induction k with
    | zero => exact hs
    | succ k ih => rw [Function.iterate_succ_apply']; exact hS _ ih
  have hex : ∃ p, 0 < p ∧ p ≤ S.length ∧ f^[p] s = s := by
    by_contra hc
    push Not at hc
    have hn : ((List.range (S.length + 1)).map fun k => f^[k] s).Nodup := by
      refine (List.nodup_range).map_on fun i hi j hj hij => ?_
      simp only [List.mem_range] at hi hj
      by_contra hne
      rcases Nat.lt_or_ge i j with hlt | hge
      · refine hc (j - i) (by omega) (by omega) (f.injective.iterate i ?_)
        rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]
        exact hij.symm
      · refine hc (i - j) (by omega) (by omega) (f.injective.iterate j ?_)
        rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]
        exact hij
    have hle := (hn.subperm (fun a ha => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 ha
      exact hmem k : _ ⊆ S)).length_le
    simp at hle
  obtain ⟨h0, h1, h2⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex, h0, h1, h2,
    fun k hk hlt he => Nat.find_min hex hlt ⟨hk, by omega, he⟩⟩

/-- Cutting the orbit of `s` at its first return gives a circle list. -/
theorem isCircleList_takeWhile {f : Equiv.Perm ℕ} {s : ℕ} {S : List ℕ} (hs : s ∈ S)
    (hS : ∀ a ∈ S, f a ∈ S) :
    IsCircleList f s
      (s :: ((List.range S.length).map fun k => f^[k + 1] s).takeWhile fun x => x != s) := by
  obtain ⟨p, hp, hpS, hper, hmin⟩ := exists_period hs hS
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have key : (s :: ((List.range S.length).map fun k => f^[k + 1] s).takeWhile fun x => x != s) =
      (List.range (q + 1)).map fun k => f^[k] s := by
    have h1 : List.range S.length =
        List.range q ++ (List.range (S.length - q)).map (q + ·) := by
      rw [← List.range_add]
      congr 1
      omega
    rw [h1, List.map_append, List.takeWhile_append_of_pos]
    · obtain ⟨m, hm⟩ : ∃ m, S.length - q = m + 1 := ⟨S.length - q - 1, by omega⟩
      have hrange : List.range (q + 1) = 0 :: (List.range q).map Nat.succ :=
        List.range_succ_eq_map
      rw [hm, List.range_succ_eq_map, List.map_cons, List.map_cons, List.takeWhile_cons_of_neg]
      · rw [hrange, List.map_cons, List.map_map]
        simp [Function.comp_def]
      · simpa using hper
    · intro a ha
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
      simp only [bne_iff_ne, ne_eq]
      exact hmin (k + 1) (by omega) (by have := List.mem_range.1 hk; omega)
  rw [key]
  have hnd : ((List.range (q + 1)).map fun k => f^[k] s).Nodup := by
    refine (List.nodup_range).map_on fun i hi j hj hij => ?_
    simp only [List.mem_range] at hi hj
    by_contra hne
    rcases Nat.lt_or_ge i j with hlt | hge
    · refine hmin (j - i) (by omega) (by omega) (f.injective.iterate i ?_)
      rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]
      exact hij.symm
    · refine hmin (i - j) (by omega) (by omega) (f.injective.iterate j ?_)
      rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]
      exact hij
  refine ⟨⟨(List.range q).map fun k => f^[k + 1] s, ?_⟩, hnd, fun x hx => ?_⟩
  · rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_range] at hk
    have hg := List.formPerm_apply_getElem _ hnd k (by simpa using hk)
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range] at hg
    rw [hg, ← Function.iterate_succ_apply' f k s]
    by_cases hlast : k + 1 = q + 1
    · rw [show k.succ = q + 1 from hlast, show k + 1 = q + 1 from hlast, Nat.mod_self]
      exact hper
    · rw [Nat.mod_eq_of_lt (by omega)]

namespace CellList

open CellItem

variable {L : Type u} {α β γ : OpenClosedBoundary L}

/-- The corners along a circle form a circle list. -/
theorem isCircleList_circleCorners {g : List (PairItem α β γ)} (hg : IsWellFormed g) {s : ℕ}
    (hs : s ∈ itemSlots g) : IsCircleList (boundaryStep g) s (circleCorners g s) := by
  have h := isCircleList_takeWhile (f := boundaryStep g) hs fun a ha => hg.boundaryStep_mem ha
  have hlen : (itemSlots g).length = (g.flatMap CellItem.word).length := by
    simp [itemSlots]
  rw [hlen] at h
  exact h

end CellList

end ChainFactorization
