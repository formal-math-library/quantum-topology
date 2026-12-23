/-
Replacing a term of a formal linear combination by terms of smaller value.
-/
import Mathlib.Data.Finsupp.SMul
import Mathlib.Data.Multiset.DershowitzManna
import Mathlib.Data.Multiset.Sort

/-!
# Decreasing lists and the replacement of a term

A formal linear combination whose terms have values in a linear order has a list of values, in
decreasing order. If one term is replaced by terms of smaller value, this list becomes smaller in
the lexicographic order, and this can happen only finitely often when the values are well-ordered.
-/

namespace ComplementaryLemmas.SortedList

variable {α γ : Type*} [LinearOrder γ]

/-- Two decreasing lists are compared by the largest value which they do not hold equally often. -/
theorem lt_of_count_lt {l m : List γ} (hl : l.Pairwise (· ≥ ·)) (hm : m.Pairwise (· ≥ ·)) {c : γ}
    (hc : l.count c < m.count c) (h : ∀ d > c, l.count d ≤ m.count d) : l < m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => simp at hc
    | cons y m => exact List.nil_lt_cons y m
  | cons x l ih =>
    cases m with
    | nil => simp at hc
    | cons y m =>
      rw [List.pairwise_cons] at hl hm
      rcases lt_trichotomy x y with hxy | rfl | hxy
      · exact List.cons_lt_cons_iff.2 (Or.inl hxy)
      · refine List.cons_lt_cons_iff.2 (Or.inr ⟨rfl, ih hl.2 hm.2 ?_ fun d hd ↦ ?_⟩)
        · rw [List.count_cons, List.count_cons] at hc
          omega
        · have h1 := h d hd
          rw [List.count_cons, List.count_cons] at h1
          omega
      · have hx : x ∉ y :: m := by
          rw [List.mem_cons, not_or]
          exact ⟨hxy.ne', fun h1 ↦ (hm.1 x h1).not_gt hxy⟩
        have hcy : c ≤ y := by
          have h1 : c ∈ y :: m := List.count_pos_iff.1 (Nat.zero_lt_of_lt hc)
          rcases List.mem_cons.1 h1 with rfl | h1
          · exact le_rfl
          · exact hm.1 c h1
        have h1 := h x (hcy.trans_lt hxy)
        rw [List.count_eq_zero_of_not_mem hx, List.count_cons_self] at h1
        omega

/-- The multiset order of Dershowitz and Manna on a linear order is the lexicographic order of the
decreasing lists. -/
theorem sort_lt_sort {s t : Multiset γ} (h : Multiset.IsDershowitzMannaLT s t) :
    s.sort (· ≥ ·) < t.sort (· ≥ ·) := by
  obtain ⟨X, Y, Z, hZ, rfl, rfl, hYZ⟩ := h
  obtain ⟨c, hc, hmax⟩ : ∃ c ∈ Z, ∀ d ∈ Z, d ≤ c := by
    obtain ⟨c, hc, hmax⟩ := Z.toFinset.exists_max_image id
      (Multiset.toFinset_nonempty.2 (by simpa using hZ))
    exact ⟨c, Multiset.mem_toFinset.1 hc, fun d hd ↦ hmax d (Multiset.mem_toFinset.2 hd)⟩
  have hY : ∀ d, c ≤ d → Y.count d = 0 := by
    intro d hd
    refine Multiset.count_eq_zero.2 fun h1 ↦ ?_
    obtain ⟨z, hz, h2⟩ := hYZ d h1
    exact ((h2.trans_le (hmax z hz)).trans_le hd).false
  refine lt_of_count_lt (Multiset.pairwise_sort _ _) (Multiset.pairwise_sort _ _) (c := c) ?_ ?_
  · rw [← Multiset.coe_count, ← Multiset.coe_count, Multiset.sort_eq, Multiset.sort_eq,
      Multiset.count_add, Multiset.count_add, hY c le_rfl]
    have := Multiset.count_pos.2 hc
    omega
  · intro d hd
    rw [← Multiset.coe_count, ← Multiset.coe_count, Multiset.sort_eq, Multiset.sort_eq,
      Multiset.count_add, Multiset.count_add, hY d hd.le]
    omega

open Classical in
/-- Let a term `x` of a formal linear combination be replaced by a combination of terms of smaller
value `κ`. Then the multiset of the values of the terms becomes smaller. -/
theorem isDershowitzMannaLT_of_replace (κ : α → γ) {x : α} {a : ℤ} (ha : a ≠ 0) {z u : α →₀ ℤ}
    (hu : u x = 0) (hz : ∀ y ∈ z.support, κ y < κ x) :
    Multiset.IsDershowitzMannaLT ((a • z + u).support.val.map κ)
      ((Finsupp.single x a + u).support.val.map κ) := by
  set A := (a • z + u).support
  set B := (Finsupp.single x a + u).support
  have hx : x ∈ B \ A := by
    have h1 : z x = 0 := by
      by_contra h1
      exact (hz x (Finsupp.mem_support_iff.2 h1)).false
    rw [Finset.mem_sdiff, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    simp [hu, h1, ha]
  have hA : ∀ y ∈ A \ B, κ y < κ x := by
    intro y hy
    refine hz y (Finsupp.mem_support_iff.2 fun h1 ↦ ?_)
    rw [Finset.mem_sdiff, Finsupp.mem_support_iff, Finsupp.mem_support_iff, not_not] at hy
    rcases eq_or_ne y x with rfl | hyx
    · simp [h1, hu] at hy
    · simp [h1, hyx.symm] at hy
  refine ⟨(A ∩ B).val.map κ, (A \ B).val.map κ, (B \ A).val.map κ, ?_, ?_, ?_, ?_⟩
  · exact fun h ↦ Finset.ne_empty_of_mem hx (Finset.val_eq_zero.1 (Multiset.map_eq_zero.1 h))
  · rw [← Multiset.map_add, ← Finset.disjUnion_val _ _ (Finset.disjoint_sdiff_inter A B).symm,
      Finset.disjUnion_eq_union, Finset.union_comm, Finset.sdiff_union_inter]
  · rw [← Multiset.map_add, Finset.inter_comm, ← Finset.disjUnion_val _ _
      (Finset.disjoint_sdiff_inter B A).symm, Finset.disjUnion_eq_union, Finset.union_comm,
      Finset.sdiff_union_inter]
  · intro c hc
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hc
    exact ⟨κ x, Multiset.mem_map_of_mem κ hx, hA y hy⟩

/-- **The list of values drops.** If a term `x` of a formal linear combination is replaced by a
combination of terms of smaller value `κ`, the decreasing list of the values of the terms becomes
smaller in the lexicographic order. -/
theorem sort_lt_of_replace (κ : α → γ) {x : α} {a : ℤ} (ha : a ≠ 0) {z u : α →₀ ℤ}
    (hu : u x = 0) (hz : ∀ y ∈ z.support, κ y < κ x) :
    ((a • z + u).support.val.map κ).sort (· ≥ ·) <
      ((Finsupp.single x a + u).support.val.map κ).sort (· ≥ ·) :=
  sort_lt_sort (isDershowitzMannaLT_of_replace κ ha hu hz)

/-- **Replacements come to an end.** A relation between formal linear combinations, each step of
which makes the multiset of the values of the terms smaller, has no infinite chain if the values
are well-ordered. -/
theorem wellFounded_of_replace [WellFoundedLT γ] (κ : α → γ) {r : (α →₀ ℤ) → (α →₀ ℤ) → Prop}
    (hr : ∀ v w, r v w → ∃ (x : α) (a : ℤ) (z u : α →₀ ℤ), a ≠ 0 ∧ u x = 0 ∧
      (∀ y ∈ z.support, κ y < κ x) ∧ v = .single x a + u ∧ w = a • z + u) :
    WellFounded fun w v ↦ r v w := by
  refine Subrelation.wf (fun {w v} h ↦ ?_) (InvImage.wf (fun v : α →₀ ℤ ↦ v.support.val.map κ)
    Multiset.wellFounded_isDershowitzMannaLT)
  obtain ⟨x, a, z, u, ha, hu, hz, rfl, rfl⟩ := hr v w h
  exact isDershowitzMannaLT_of_replace κ ha hu hz

end ComplementaryLemmas.SortedList
