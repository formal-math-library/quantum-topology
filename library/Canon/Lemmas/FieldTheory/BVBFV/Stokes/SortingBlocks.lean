/-
The sign of sorting a list of blocks of graded factors.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.SortingSign

/-!
# Sorting blocks of graded factors

When the keys of one block all lie on one side of those of another one, a list of blocks is
sorted by sorting inside the blocks and then the blocks as factors of their total degree.

## Main results

* `BVBFV.crossParity_append_right`: the exchanges with a concatenation.
* `BVBFV.sortingSign_flatMap`: the sign of a list of blocks.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace BVBFV

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {J : Type*}

omit [LinearOrder α] in
/-- The degree sum of a concatenation. -/
theorem degreeTotal_append (l l' : List (ℤ × α)) :
    degreeTotal (l ++ l') = degreeTotal l + degreeTotal l' := by
  simp [degreeTotal]

/-- The exchanges with a concatenation add up. -/
theorem crossParity_append_right (l l₁ l₂ : List (ℤ × α)) :
    crossParity l (l₁ ++ l₂) = crossParity l l₁ + crossParity l l₂ := by
  simp only [crossParity, List.filter_append, List.map_append, List.sum_append, mul_add,
    List.sum_map_add]

/-- The exchanges of a concatenation with a list add up. -/
theorem crossParity_append_left (l₁ l₂ l : List (ℤ × α)) :
    crossParity (l₁ ++ l₂) l = crossParity l₁ l + crossParity l₂ l := by
  simp [crossParity]

/-- A block exchanged with blocks that lie on one side of it each. -/
theorem crossParity_flatMap (B : J → List (ℤ × α)) (g : J → β) (a : J) (L : List J)
    (hne : ∀ b ∈ L, g b ≠ g a)
    (h : ∀ b ∈ L, (g b < g a → ∀ x ∈ B a, ∀ y ∈ B b, y.2 < x.2) ∧
      (g a < g b → ∀ x ∈ B a, ∀ y ∈ B b, x.2 < y.2)) :
    crossParity (B a) (L.flatMap B) =
      crossParity [(degreeTotal (B a), g a)] (keyed (fun b => degreeTotal (B b)) g L) := by
  induction L with
  | nil => simp [crossParity]
  | cons b L ih =>
    have ih := ih (fun c hc => hne c (List.mem_cons_of_mem _ hc))
      fun c hc => h c (List.mem_cons_of_mem _ hc)
    rw [List.flatMap_cons, crossParity_append_right, ih]
    have e := crossParity_append_right [(degreeTotal (B a), g a)] [(degreeTotal (B b), g b)]
      (keyed (fun c => degreeTotal (B c)) g L)
    simp only [keyed, List.map_cons, List.singleton_append] at e ⊢
    rw [e]
    congr 1
    rcases lt_or_gt_of_ne (hne b List.mem_cons_self) with hlt | hlt
    · rw [crossParity_eq_mul ((h b List.mem_cons_self).1 hlt), crossParity_eq_mul]
      · simp [degreeTotal]
      · simpa using hlt
    · rw [crossParity_eq_zero fun x hx y hy => ((h b List.mem_cons_self).2 hlt x hx y hy).le,
        crossParity_eq_zero]
      simpa using hlt.le

/-- **The sign of a list of blocks**: that of sorting the blocks, each of the sum of its degrees,
times those of sorting inside them. -/
theorem sortingSign_flatMap (B : J → List (ℤ × α)) (g : J → β) (L : List J)
    (hg : (L.map g).Nodup)
    (h : ∀ a ∈ L, ∀ b ∈ L, g a < g b → ∀ x ∈ B a, ∀ y ∈ B b, x.2 < y.2) :
    sortingSign (L.flatMap B) =
      sortingSign (keyed (fun a => degreeTotal (B a)) g L) *
        (L.map fun a => sortingSign (B a)).prod := by
  induction L with
  | nil => simp [sortingSign, sortingParity]
  | cons a L ih =>
    simp only [List.map_cons, List.nodup_cons] at hg
    have ih := ih hg.2 fun b hb c hc => h b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc)
    rw [List.flatMap_cons, sortingSign_append, ih,
      crossParity_flatMap B g a L (fun b hb he => hg.1 (he ▸ List.mem_map_of_mem hb))
        (fun b hb => ⟨fun hlt x hx y hy => h b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hlt
          y hy x hx, h a List.mem_cons_self b (List.mem_cons_of_mem _ hb)⟩)]
    simp only [keyed, List.map_cons, sortingSign_cons, List.prod_cons]
    ac_rfl

end BVBFV
