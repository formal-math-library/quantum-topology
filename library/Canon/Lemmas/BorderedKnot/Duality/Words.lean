/-
Words of pure elements without idempotents.
-/
import Canon.Lemmas.BorderedKnot.BoxSettled
import Canon.Lemmas.BorderedKnot.MinimumCancellation

/-!
# Words without idempotents

A word between two states is a composable list of pure elements none of which is an idempotent.
The bar differential keeps words, and the size of a word, its total doubled weight, bounds its
length.  The rank of a word, its length and the number of its exterior generators, is bounded by
its size too.  The depth of a word, twice its size minus its rank, falls when a word is replaced
by a part of a word with one more in rank and the same size.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.Duality.IsWord.of_mem_barD`: the bar differential keeps words.
* `BorderedKnot.Duality.IsWord.split`: parts of words are words.
* `BorderedKnot.Duality.depth_lt`: the depth falls.
-/

namespace BorderedKnot

open SliceAlgebra Coefficients DAOperations

namespace PureElement

variable {m k : ℕ} {S : Finset ℕ}

/-- The total doubled weight of a pure element over the points of its line. -/
def size (p : PureElement m k S) : ℕ :=
  ∑ t ∈ Finset.Icc 1 m, p.totalWeight t

/-- Exactly the idempotents have size zero. -/
theorem size_eq_zero_iff {p : PureElement m k S} : p.size = 0 ↔ p = idem p.left := by
  refine ⟨fun h => eq_idem_of_weight fun t ht => Finset.sum_eq_zero_iff.1 h t ht, fun h => ?_⟩
  rw [h]
  exact Finset.sum_eq_zero fun t _ => (idem_gradings p.left).2.2 t

/-- A derivative keeps the states and the total weights. -/
theorem of_deriv_eq_some {p r : PureElement m k S} {j : ℕ} (h : deriv j p = some r) :
    r.left = p.left ∧ r.right = p.right ∧ ∀ t, r.totalWeight t = p.totalWeight t := by
  unfold deriv ofData at h
  split_ifs at h with h1 h2
  cases h
  refine ⟨rfl, rfl, fun t => ?_⟩
  simp only [totalWeight, SlicePure.raise, Finset.mem_erase]
  by_cases ht : t = j <;> simp [ht, h1]

end PureElement

namespace Duality

variable {m k : ℕ} {S : Finset ℕ}

/-- A composable list of pure elements from `e` to `e'` without idempotents. -/
def IsWord (e : IdemState m k) (w : List (PureElement m k S)) (e' : IdemState m k) : Prop :=
  Composable e w e' ∧ ∀ a ∈ w, a.size ≠ 0

/-- The total doubled weight of a list. -/
def listSize (w : List (PureElement m k S)) : ℕ :=
  (w.map PureElement.size).sum

/-- The rank of a list: its length and the number of its exterior generators. -/
def rank (w : List (PureElement m k S)) : ℕ :=
  (w.map fun a => a.gens.card + 1).sum

/-- The recursion depth of a word. -/
def depth (w : List (PureElement m k S)) : ℕ :=
  2 * listSize w - rank w

/-- The parts of a composable list. -/
theorem composable_append_iff {e e' : IdemState m k} {u v : List (PureElement m k S)} :
    Composable e (u ++ v) e' ↔ ∃ z, Composable e u z ∧ Composable z v e' := by
  induction u generalizing e with
  | nil => simp [Composable]
  | cons a u ih => simp [Composable, ih, and_assoc]

/-- A composable list that is not empty determines its end. -/
theorem composable_unique {e e' e'' : IdemState m k} {u : List (PureElement m k S)}
    (h : Composable e u e') (h' : Composable e u e'') : e' = e'' := by
  induction u generalizing e with
  | nil => exact h.symm.trans h'
  | cons a u ih => exact ih h.2 h'.2

variable {e e' : IdemState m k}

/-- The parts of a word are words. -/
theorem IsWord.split {u v : List (PureElement m k S)} (h : IsWord e (u ++ v) e') :
    ∃ z, IsWord e u z ∧ IsWord z v e' := by
  obtain ⟨z, h1, h2⟩ := composable_append_iff.1 h.1
  exact ⟨z, ⟨h1, fun a ha => h.2 a (List.mem_append_left v ha)⟩,
    h2, fun a ha => h.2 a (List.mem_append_right u ha)⟩

/-- A list with one entry replaced by others between the same states is still composable. -/
theorem composable_replace {p r : List (PureElement m k S)} {old new : List (PureElement m k S)}
    (h : Composable e (p ++ old ++ r) e')
    (hnew : ∀ z z', Composable z old z' → Composable z new z') :
    Composable e (p ++ new ++ r) e' := by
  obtain ⟨z', h1, h2⟩ := composable_append_iff.1 h
  obtain ⟨z, h3, h4⟩ := composable_append_iff.1 h1
  exact composable_append_iff.2 ⟨z', composable_append_iff.2 ⟨z, h3, hnew z z' h4⟩, h2⟩

/-- The lists in the entrywise differential. -/
theorem exists_of_mem_dList {w w' : List (PureElement m k S)}
    (h : w' ∈ (dList diffCoef w).support) :
    ∃ p a r j b, w = p ++ [a] ++ r ∧ w' = p ++ [b] ++ r ∧ PureElement.deriv j a = some b := by
  classical
  induction w generalizing w' with
  | nil => simp [dList] at h
  | cons a r ih =>
    rcases Finset.mem_union.1 (Finsupp.support_add h) with h | h
    · obtain ⟨b, hb, rfl⟩ := exists_of_mem_support_mapDomain h
      rw [diffCoef, differential_basisElem, map_sum] at hb
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hb)
      refine ⟨[], a, r, j, b, rfl, rfl, ?_⟩
      cases hd : PureElement.deriv j a with
      | none => simp [hd, ofOption] at hj
      | some c =>
        rw [hd, ofOption, toFinsupp_basisElem] at hj
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hj)]
    · obtain ⟨v, hv, rfl⟩ := exists_of_mem_support_mapDomain h
      obtain ⟨p, c, r', j, b, h1, h2, h3⟩ := ih hv
      exact ⟨a :: p, c, r', j, b, by simp [h1], by simp [h2], h3⟩

/-- The lists in the sum of the products of neighbours. -/
theorem exists_of_mem_pList {w w' : List (PureElement m k S)}
    (h : w' ∈ (pList mulCoef w).support) :
    ∃ p a b r c, w = p ++ [a, b] ++ r ∧ w' = p ++ [c] ++ r ∧ PureElement.mul a b = some c := by
  classical
  induction w generalizing w' with
  | nil => simp [pList] at h
  | cons a r ih =>
    cases r with
    | nil => simp [pList] at h
    | cons b r =>
      rcases Finset.mem_union.1 (Finsupp.support_add h) with h | h
      · obtain ⟨c, hc, rfl⟩ := exists_of_mem_support_mapDomain h
        exact ⟨[], a, b, r, c, rfl, rfl, mul_of_mem_mulCoef hc⟩
      · obtain ⟨v, hv, rfl⟩ := exists_of_mem_support_mapDomain h
        obtain ⟨p, x, y, r', c, h1, h2, h3⟩ := ih hv
        exact ⟨a :: p, x, y, r', c, by simp [h1], by simp [h2], h3⟩

/-- The bar differential keeps words. -/
theorem IsWord.of_mem_barD {w w' : List (PureElement m k S)} (hw : IsWord e w e')
    (h : w' ∈ (barD mulCoef diffCoef w).support) : IsWord e w' e' := by
  classical
  rcases Finset.mem_union.1 (Finsupp.support_add h) with h | h
  · obtain ⟨p, a, r, j, b, rfl, rfl, hj⟩ := exists_of_mem_dList h
    obtain ⟨hl, hr, ht⟩ := PureElement.of_deriv_eq_some hj
    have hsize : b.size = a.size := Finset.sum_congr rfl fun t _ => ht t
    refine ⟨composable_replace hw.1 fun z z' hz => ?_, fun x hx => ?_⟩
    · simpa [Composable, hl, hr] using hz
    · simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx | rfl) | hx
      · exact hw.2 x (by simp [hx])
      · exact hsize ▸ hw.2 a (by simp)
      · exact hw.2 x (by simp [hx])
  · obtain ⟨p, a, b, r, c, rfl, rfl, hc⟩ := exists_of_mem_pList h
    obtain ⟨-, -, hl, hr, -⟩ := PureElement.of_mul_eq_some hc
    have hsize : c.size = a.size + b.size := by
      simp only [PureElement.size, ← Finset.sum_add_distrib, PureElement.totalWeight_mul hc]
    refine ⟨composable_replace hw.1 fun z z' hz => ?_, fun x hx => ?_⟩
    · simp only [Composable] at hz ⊢
      exact ⟨hl.trans hz.1, hr.trans hz.2.2⟩
    · simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx | rfl) | hx
      · exact hw.2 x (by simp [hx])
      · have := hw.2 a (by simp)
        omega
      · exact hw.2 x (by simp [hx])

/-- A word is no longer than its size. -/
theorem length_le_listSize {w : List (PureElement m k S)} (h : ∀ a ∈ w, a.size ≠ 0) :
    w.length ≤ listSize w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have h1 := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    have h2 := h a List.mem_cons_self
    simp only [listSize, List.map_cons, List.sum_cons, List.length_cons] at h1 ⊢
    omega

/-- Lists of the same weight at every point have the same size. -/
theorem listSize_eq_sum (w : List (PureElement m k S)) :
    listSize w = ∑ t ∈ Finset.Icc 1 m, inputWeight w t := by
  induction w with
  | nil => simp [listSize, inputWeight]
  | cons a w ih =>
    simp only [listSize, inputWeight, List.map_cons, List.sum_cons, Finset.sum_add_distrib,
      PureElement.size] at ih ⊢
    rw [ih]

/-- A pure element with weight has less exterior generators than size. -/
theorem gens_card_lt_size {p : PureElement m k S} (h : p.size ≠ 0) : p.gens.card + 1 ≤ p.size := by
  have h2 : ∑ _t ∈ p.gens, 2 ≤ p.size := by
    refine (Finset.sum_le_sum (g := p.totalWeight) fun t ht => ?_).trans (Finset.sum_le_sum_of_subset
      fun t ht => (Finset.mem_inter.1 (p.gens_subset ht)).2)
    simp [PureElement.totalWeight, ht]
  simp only [Finset.sum_const, smul_eq_mul] at h2
  omega

/-- The rank of a word is no more than its size. -/
theorem rank_le_listSize {w : List (PureElement m k S)} (h : ∀ a ∈ w, a.size ≠ 0) :
    rank w ≤ listSize w := by
  induction w with
  | nil => simp [rank]
  | cons a w ih =>
    have h1 := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    have h2 := gens_card_lt_size (h a List.mem_cons_self)
    simp only [rank, listSize, List.map_cons, List.sum_cons] at h1 ⊢
    omega

/-- The depth of a part of a word of higher rank and the same size is smaller. -/
theorem depth_lt {w u v : List (PureElement m k S)} (hu : ∀ a ∈ u, a.size ≠ 0)
    (hv : ∀ a ∈ v, a.size ≠ 0) (hsize : listSize (u ++ v) = listSize w)
    (hrank : rank (u ++ v) = rank w + 1) : depth u < depth w ∧ depth v < depth w := by
  have h1 := rank_le_listSize hu
  have h2 := rank_le_listSize hv
  simp only [listSize, depth, rank, List.map_append, List.sum_append] at *
  omega

end Duality

end BorderedKnot
