/-
Rules for the Koszul sign of sorting a list of graded factors.
-/
import Canon.FieldTheory.BVBFV.GradedWedge
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# Sorting signs of graded factors

The items of a list carry a degree and a key.  The sign of sorting by one key times the sign of
sorting by another one does not depend on the order of the list; this is the rule by which every
rearrangement of the factors of a Feynman integrand is computed.

## Main results

* `BVBFV.sortingSign_append`: the sign of a concatenation.
* `BVBFV.sortingSign_swap_adjacent`: exchanging two neighbours.
* `BVBFV.sortingSign_mul_sortingSign_perm`: two keys and a rearrangement of the list.
* `BVBFV.sortingSign_perm`: sorting in two steps.
* `BVBFV.sortingSign_eq_one`: a sorted list costs nothing.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

namespace BVBFV

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {ι : Type*}

/-- The sum of the degrees of a list of factors. -/
def degreeTotal (l : List (ℤ × α)) : ℤ :=
  (l.map Prod.fst).sum

/-- The exponent of the sign of exchanging the factors of `l` with those of `l'` that precede
them in the order of the keys. -/
def crossParity (l l' : List (ℤ × α)) : ℤ :=
  (l.map fun x => x.1 * ((l'.filter fun y => y.2 < x.2).map Prod.fst).sum).sum

/-- The exponent for a concatenation. -/
theorem sortingParity_append (l l' : List (ℤ × α)) :
    sortingParity (l ++ l') = sortingParity l + sortingParity l' + crossParity l l' := by
  induction l with
  | nil => simp [sortingParity, crossParity]
  | cons x l ih =>
    obtain ⟨p, a⟩ := x
    simp only [List.cons_append, sortingParity, ih, crossParity, List.map_cons, List.sum_cons,
      List.filter_append, List.map_append, List.sum_append]
    ring

/-- The sign of a concatenation. -/
theorem sortingSign_append (l l' : List (ℤ × α)) :
    sortingSign (l ++ l') =
      sortingSign l * sortingSign l' * (crossParity l l').negOnePow := by
  simp only [sortingSign, sortingParity_append, Int.negOnePow_add]

/-- Nothing is exchanged when all keys of the second list are at least those of the first. -/
theorem crossParity_eq_zero {l l' : List (ℤ × α)} (h : ∀ x ∈ l, ∀ y ∈ l', x.2 ≤ y.2) :
    crossParity l l' = 0 := by
  refine List.sum_eq_zero fun z hz => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
  rw [List.filter_eq_nil_iff.mpr fun y hy => by simpa using h x hx y hy]
  simp

/-- Everything is exchanged when all keys of the second list are below those of the first. -/
theorem crossParity_eq_mul {l l' : List (ℤ × α)} (h : ∀ x ∈ l, ∀ y ∈ l', y.2 < x.2) :
    crossParity l l' = degreeTotal l * degreeTotal l' := by
  induction l with
  | nil => simp [crossParity, degreeTotal]
  | cons x l ih =>
    have ih := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    simp only [crossParity] at ih
    simp only [crossParity, List.map_cons, List.sum_cons, ih, degreeTotal]
    rw [List.filter_eq_self.mpr fun y hy => by simpa using h x List.mem_cons_self y hy]
    ring

/-- The sign of a list with a first factor. -/
theorem sortingSign_cons (x : ℤ × α) (l : List (ℤ × α)) :
    sortingSign (x :: l) = sortingSign l * (crossParity [x] l).negOnePow := by
  rw [show x :: l = [x] ++ l from rfl, sortingSign_append]
  simp [sortingSign, sortingParity]

/-- The exponent does not depend on the order of the second list. -/
theorem crossParity_perm_right {l l₁ l₂ : List (ℤ × α)} (h : l₁.Perm l₂) :
    crossParity l l₁ = crossParity l l₂ := by
  simp only [crossParity, ((h.filter _).map Prod.fst).sum_eq]

/-- The exponent does not depend on the order of the first list. -/
theorem crossParity_perm_left {l₁ l₂ l : List (ℤ × α)} (h : l₁.Perm l₂) :
    crossParity l₁ l = crossParity l₂ l :=
  (h.map _).sum_eq

omit [LinearOrder α] in
/-- The degree sum does not depend on the order. -/
theorem degreeTotal_perm {l₁ l₂ : List (ℤ × α)} (h : l₁.Perm l₂) :
    degreeTotal l₁ = degreeTotal l₂ :=
  (h.map _).sum_eq

/-- A list whose keys do not decrease costs nothing. -/
theorem sortingSign_eq_one {l : List (ℤ × α)} (h : l.Pairwise fun x y => x.2 ≤ y.2) :
    sortingSign l = 1 := by
  suffices sortingParity l = 0 by simp [sortingSign, this]
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.pairwise_cons] at h
    obtain ⟨p, a⟩ := x
    rw [sortingParity, ih h.2, List.filter_eq_nil_iff.mpr fun y hy => by simpa using h.1 y hy]
    simp

/-- Exchanging two neighbours with different keys costs the product of their degrees. -/
theorem sortingSign_swap_adjacent (pre post : List (ℤ × α)) {x y : ℤ × α} (h : x.2 ≠ y.2) :
    sortingSign (pre ++ x :: y :: post) =
      (x.1 * y.1).negOnePow * sortingSign (pre ++ y :: x :: post) := by
  obtain ⟨p, a⟩ := x
  obtain ⟨q, b⟩ := y
  simp only [sortingSign, sortingParity_append, sortingParity,
    crossParity_perm_right (List.Perm.swap (q, b) (p, a) post), ← Int.negOnePow_add,
    Int.negOnePow_eq_iff]
  rcases lt_or_gt_of_ne h with hab | hab
  · exact ⟨-(p * q), by simp [hab, hab.not_gt]; ring⟩
  · exact ⟨0, by simp [hab, hab.not_gt]; ring⟩

/-- The list of degrees and keys of items. -/
abbrev keyed (deg : ι → ℤ) (key : ι → α) (L : List ι) : List (ℤ × α) :=
  L.map fun a => (deg a, key a)

/-- For two keys, both injective on the items, the product of the two sorting signs does not
depend on the order of the items. -/
theorem sortingSign_mul_sortingSign_perm (deg : ι → ℤ) {f : ι → α} {g : ι → β} {L L' : List ι}
    (h : L.Perm L') (hf : (L.map f).Nodup) (hg : (L.map g).Nodup) :
    sortingSign (keyed deg f L) * sortingSign (keyed deg g L) =
      sortingSign (keyed deg f L') * sortingSign (keyed deg g L') := by
  induction h with
  | nil => rfl
  | @cons x l₁ l₂ h ih =>
    simp only [List.map_cons, List.nodup_cons] at hf hg
    have ef : crossParity [(deg x, f x)] (keyed deg f l₁) =
        crossParity [(deg x, f x)] (keyed deg f l₂) := crossParity_perm_right (h.map _)
    have eg : crossParity [(deg x, g x)] (keyed deg g l₁) =
        crossParity [(deg x, g x)] (keyed deg g l₂) := crossParity_perm_right (h.map _)
    simp only [keyed, List.map_cons, sortingSign_cons] at ef eg ih ⊢
    rw [ef, eg, mul_mul_mul_comm, ih hf.2 hg.2, mul_mul_mul_comm]
  | @swap x y l =>
    have hfne : f y ≠ f x := fun he => by simp [he] at hf
    have hgne : g y ≠ g x := fun he => by simp [he] at hg
    have hx := sortingSign_swap_adjacent (x := (deg y, f y)) (y := (deg x, f x)) []
      (keyed deg f l) hfne
    have hy := sortingSign_swap_adjacent (x := (deg y, g y)) (y := (deg x, g x)) []
      (keyed deg g l) hgne
    simp only [List.nil_append] at hx hy
    show sortingSign ((deg y, f y) :: (deg x, f x) :: keyed deg f l) *
      sortingSign ((deg y, g y) :: (deg x, g x) :: keyed deg g l) = _
    rw [hx, hy, mul_mul_mul_comm, Int.units_mul_self, one_mul]
    rfl
  | @trans l₁ l₂ l₃ h₁ _ ih₁ ih₂ =>
    rw [ih₁ hf hg, ih₂ ((h₁.map f).nodup_iff.mp hf) ((h₁.map g).nodup_iff.mp hg)]

/-- Sorting in two steps: first by `g` into the order `L'`, then by `f`. -/
theorem sortingSign_perm (deg : ι → ℤ) {f : ι → α} {g : ι → β} {L L' : List ι}
    (h : L.Perm L') (hf : (L.map f).Nodup) (hg : (L.map g).Nodup)
    (hs : L'.Pairwise fun a b => g a ≤ g b) :
    sortingSign (keyed deg f L) = sortingSign (keyed deg g L) * sortingSign (keyed deg f L') := by
  have e := sortingSign_mul_sortingSign_perm deg h hf hg
  rw [sortingSign_eq_one (l := keyed deg g L') (List.pairwise_map.mpr hs), mul_one] at e
  rw [← e, mul_comm (sortingSign (keyed deg f L)), ← mul_assoc, Int.units_mul_self, one_mul]

/-- Keys in the same order give the same sign. -/
theorem sortingSign_congr_key (deg : ι → ℤ) {f : ι → α} {g : ι → β} (L : List ι)
    (h : ∀ a ∈ L, ∀ b ∈ L, (f a < f b ↔ g a < g b)) :
    sortingSign (keyed deg f L) = sortingSign (keyed deg g L) := by
  suffices sortingParity (keyed deg f L) = sortingParity (keyed deg g L) by
    simp [sortingSign, this]
  induction L with
  | nil => rfl
  | cons x L ih =>
    have e : (keyed deg f L).filter (fun y => y.2 < f x) =
        keyed deg f (L.filter fun a => f a < f x) := by
      simp [keyed, List.filter_map, Function.comp_def]
    have e' : (keyed deg g L).filter (fun y => y.2 < g x) =
        keyed deg g (L.filter fun a => g a < g x) := by
      simp [keyed, List.filter_map, Function.comp_def]
    simp only [keyed, List.map_cons, sortingParity] at *
    rw [ih fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb), e, e']
    simp only [List.map_map, Function.comp_def]
    congr 4
    refine List.filter_congr fun a ha => ?_
    simp only [decide_eq_decide]
    exact h a (List.mem_cons_of_mem _ ha) x List.mem_cons_self

/-- Degrees of equal parity give the same sign. -/
theorem sortingSign_congr_degree {deg deg' : ι → ℤ} (f : ι → α) (L : List ι)
    (h : ∀ a ∈ L, Even (deg a - deg' a)) :
    sortingSign (keyed deg f L) = sortingSign (keyed deg' f L) := by
  rw [sortingSign, sortingSign, Int.negOnePow_eq_iff]
  induction L with
  | nil => simp [sortingParity]
  | cons x L ih =>
    have hsum : ∀ l : List ι, (∀ a ∈ l, Even (deg a - deg' a)) →
        Even ((l.map deg).sum - (l.map deg').sum) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l ihl =>
        simpa [add_sub_add_comm] using (hl a List.mem_cons_self).add
          (ihl fun b hb => hl b (List.mem_cons_of_mem _ hb))
    have hs := hsum (L.filter fun a => f a < f x) fun a ha =>
      h a (List.mem_cons_of_mem _ (List.mem_filter.mp ha).1)
    have := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    simp only [keyed, List.map_cons, sortingParity, List.filter_map, List.map_map,
      Function.comp_def] at this ⊢
    obtain ⟨u, hu⟩ := h x List.mem_cons_self
    obtain ⟨v, hv⟩ := hs
    obtain ⟨w, hw⟩ := this
    refine ⟨u * ((L.filter fun a => f a < f x).map deg).sum + deg' x * v + w, ?_⟩
    linear_combination hw + ((L.filter fun a => f a < f x).map deg).sum * hu + deg' x * hv

/-- A factor moved to the front from behind factors with other keys. -/
theorem sortingSign_move_front (pre post : List (ℤ × α)) (x : ℤ × α)
    (h : ∀ y ∈ pre, y.2 ≠ x.2) :
    sortingSign (pre ++ x :: post) =
      (x.1 * degreeTotal pre).negOnePow * sortingSign (x :: pre ++ post) := by
  induction pre generalizing post with
  | nil => simp [degreeTotal]
  | cons y pre ih =>
    have hy := h y List.mem_cons_self
    have ih := ih post fun z hz => h z (List.mem_cons_of_mem _ hz)
    rw [List.cons_append, sortingSign_cons, ih,
      crossParity_perm_right (l₂ := x :: pre ++ post) (by simp),
      mul_assoc, ← sortingSign_cons,
      show (y :: (x :: pre ++ post)) = [] ++ y :: x :: (pre ++ post) from rfl,
      sortingSign_swap_adjacent [] (pre ++ post) hy, ← mul_assoc, ← Int.negOnePow_add,
      show x.1 * degreeTotal pre + y.1 * x.1 = x.1 * degreeTotal (y :: pre) by
        simp [degreeTotal]; ring]
    rfl

end BVBFV
