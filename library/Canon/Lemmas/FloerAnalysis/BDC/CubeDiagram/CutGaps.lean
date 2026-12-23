/-
The pieces left between finitely many disjoint cuts of an interval.
-/
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Gaps between cuts

Finitely many disjoint closed intervals inside an interval leave gaps.  A gap is numbered by
`none` when it starts at the left end and by a cut when it starts where that cut stops; it ends
at the nearest start of a cut to its right, or at the right end.

## Main definitions

* `FloerAnalysis.BDC.IsCuts`: disjoint cuts inside an interval.
* `FloerAnalysis.BDC.gapStart`, `FloerAnalysis.BDC.gapEnd`: the ends of the gaps.
-/

open Set

noncomputable section

namespace FloerAnalysis.BDC

variable {ι : Type*} [Fintype ι] {a b : ℝ} {l r : ι → ℝ}

/-- The intervals `[l k, r k]` are disjoint cuts inside `[a, b]`. -/
structure IsCuts (a b : ℝ) (l r : ι → ℝ) : Prop where
  lt : a < b
  lt_left : ∀ k, a < l k
  lt_cut : ∀ k, l k < r k
  lt_right : ∀ k, r k < b
  disjoint : Pairwise fun k k' => Disjoint (Icc (l k) (r k)) (Icc (l k') (r k'))

/-- Where a gap starts. -/
def gapStart (a : ℝ) (r : ι → ℝ) : Option ι → ℝ
  | none => a
  | some k => r k

/-- Where a gap ends. -/
def gapEnd (a b : ℝ) (l r : ι → ℝ) (o : Option ι) : ℝ := by
  classical
  exact (insert b ((Finset.univ.filter fun k => gapStart a r o ≤ l k).image l)).min'
    (Finset.insert_nonempty _ _)

theorem gapEnd_le_right (o : Option ι) : gapEnd a b l r o ≤ b :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

theorem gapEnd_le {o : Option ι} {k : ι} (h : gapStart a r o ≤ l k) :
    gapEnd a b l r o ≤ l k :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨k, by simpa using h, rfl⟩))

theorem gapEnd_cases (o : Option ι) :
    gapEnd a b l r o = b ∨ ∃ k, gapStart a r o ≤ l k ∧ gapEnd a b l r o = l k := by
  classical
  have h := Finset.min'_mem (insert b ((Finset.univ.filter fun k =>
    gapStart a r o ≤ l k).image l)) (Finset.insert_nonempty _ _)
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and] at h
  rcases h with h | ⟨k, hk, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨k, hk, h.symm⟩

namespace IsCuts

variable (h : IsCuts a b l r)

include h

omit [Fintype ι] in
theorem apart {k k' : ι} (hne : k ≠ k') : r k < l k' ∨ r k' < l k := by
  by_contra! hc
  exact Set.disjoint_left.1 (h.disjoint hne)
    (⟨le_max_left _ _, max_le (h.lt_cut k).le hc.1⟩ : max (l k) (l k') ∈ Icc (l k) (r k))
    ⟨le_max_right _ _, max_le hc.2 (h.lt_cut k').le⟩

omit [Fintype ι] in
theorem le_start (o : Option ι) : a ≤ gapStart a r o := by
  cases o with
  | none => exact le_rfl
  | some k => exact ((h.lt_left k).trans (h.lt_cut k)).le

omit [Fintype ι] in
theorem start_notMem (o : Option ι) (k : ι) : gapStart a r o ∉ Ioo (l k) (r k) := by
  rintro ⟨h1, h2⟩
  cases o with
  | none => exact absurd (h.lt_left k) (not_lt.2 h1.le)
  | some k' =>
    simp only [gapStart] at h1 h2
    by_cases hk : k = k'
    · exact absurd (hk ▸ h2) (lt_irrefl _)
    · rcases h.apart hk with e | e
      · linarith [h.lt_cut k']
      · linarith

theorem start_lt_end (o : Option ι) : gapStart a r o < gapEnd a b l r o := by
  rcases gapEnd_cases (a := a) (b := b) (l := l) (r := r) o with e | ⟨k, hk, e⟩ <;> rw [e]
  · cases o with
    | none => exact h.lt
    | some k => exact h.lt_right k
  · refine hk.lt_of_ne fun heq => ?_
    cases o with
    | none => exact (h.lt_left k).ne heq
    | some k' =>
      simp only [gapStart] at heq
      by_cases hk' : k = k'
      · exact (h.lt_cut k).ne' (hk' ▸ heq)
      · rcases h.apart hk' with e' | e' <;> linarith [h.lt_cut k, h.lt_cut k']

theorem Icc_subset (o : Option ι) : Icc (gapStart a r o) (gapEnd a b l r o) ⊆ Icc a b :=
  Icc_subset_Icc (h.le_start o) (gapEnd_le_right o)

/-- A gap contains no point of the inside of a cut. -/
theorem notMem_cut {o : Option ι} {x : ℝ} (hx : x ∈ Icc (gapStart a r o) (gapEnd a b l r o))
    (k : ι) : x ∉ Ioo (l k) (r k) := by
  rintro ⟨h1, h2⟩
  rcases le_or_gt (gapStart a r o) (l k) with e | e
  · linarith [hx.2, gapEnd_le (b := b) e]
  · exact h.start_notMem o k ⟨e, lt_of_le_of_lt hx.1 h2⟩

/-- Different gaps are disjoint. -/
theorem disjoint_gap {o o' : Option ι} (hne : o ≠ o') :
    Disjoint (Icc (gapStart a r o) (gapEnd a b l r o))
      (Icc (gapStart a r o') (gapEnd a b l r o')) := by
  have key : ∀ (o : Option ι) (k : ι), gapStart a r o < r k →
      gapEnd a b l r o < r k := fun o k hlt =>
    lt_of_le_of_lt (gapEnd_le (not_lt.1 fun e => h.start_notMem o k ⟨e, hlt⟩)) (h.lt_cut k)
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  rcases lt_trichotomy (gapStart a r o) (gapStart a r o') with e | e | e
  · cases o' with
    | none => exact absurd e (not_lt.2 (h.le_start o))
    | some k => linarith [key o k e, hx.2, show r k ≤ x from hx'.1]
  · refine hne ?_
    cases o with
    | none =>
      cases o' with
      | none => rfl
      | some k => exact absurd e ((h.lt_left k).trans (h.lt_cut k)).ne
    | some k =>
      cases o' with
      | none => exact absurd e ((h.lt_left k).trans (h.lt_cut k)).ne'
      | some k' =>
        by_contra hk
        simp only [gapStart] at e
        rcases h.apart (fun e' => hk (congrArg some e') : k ≠ k') with e' | e' <;>
          linarith [h.lt_cut k, h.lt_cut k']
  · cases o with
    | none => exact absurd e (not_lt.2 (h.le_start o'))
    | some k => linarith [key o' k e, hx'.2, show r k ≤ x from hx.1]

/-- A subinterval which avoids the inside of every cut lies in one gap. -/
theorem exists_gap_supset {u v : ℝ} (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b)
    (hcut : ∀ x ∈ Icc u v, ∀ k, x ∉ Ioo (l k) (r k)) :
    ∃ o, Icc u v ⊆ Icc (gapStart a r o) (gapEnd a b l r o) := by
  classical
  obtain ⟨o, ho, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun o => gapStart a r o ≤ u) (gapStart a r)
    ⟨none, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho hmax
  refine ⟨o, Icc_subset_Icc ho ?_⟩
  rcases gapEnd_cases (a := a) (b := b) (l := l) (r := r) o with e | ⟨k, hk, e⟩ <;> rw [e]
  · exact hv
  by_contra hlt
  push Not at hlt
  by_cases hr : r k ≤ u
  · exact absurd (hmax (some k) hr) (not_le.2 (lt_of_le_of_lt hk (h.lt_cut k)))
  · push Not at hr
    rcases lt_or_ge (l k) u with e' | e'
    · exact hcut u ⟨le_rfl, huv⟩ k ⟨e', hr⟩
    · obtain ⟨x, hx1, hx2⟩ := exists_between (lt_min hlt (h.lt_cut k))
      exact hcut x ⟨e'.trans hx1.le, hx2.le.trans (min_le_left _ _)⟩ k
        ⟨hx1, hx2.trans_le (min_le_right _ _)⟩

omit [Fintype ι] in
theorem cut_start_notMem (k k' : ι) : l k ∉ Ioo (l k') (r k') := by
  rintro ⟨h1, h2⟩
  by_cases hk : k = k'
  · exact absurd (hk ▸ h1) (lt_irrefl _)
  · rcases h.apart hk with e | e <;> linarith [h.lt_cut k, h.lt_cut k']

theorem exists_gapEnd_eq (k : ι) : ∃ o, gapEnd a b l r o = l k := by
  obtain ⟨o, ho⟩ := h.exists_gap_supset (h.lt_left k).le le_rfl
    ((h.lt_cut k).trans (h.lt_right k)).le fun x hx k' => by
      obtain rfl : x = l k := le_antisymm hx.2 hx.1
      exact h.cut_start_notMem k k'
  exact ⟨o, le_antisymm (gapEnd_le (ho (left_mem_Icc.2 le_rfl)).1)
    (ho (left_mem_Icc.2 le_rfl)).2⟩

theorem exists_gapEnd_eq_right : ∃ o, gapEnd a b l r o = b := by
  obtain ⟨o, ho⟩ := h.exists_gap_supset h.lt.le le_rfl le_rfl fun x hx k hk => by
    linarith [hk.2, h.lt_right k, hx.1]
  exact ⟨o, le_antisymm (gapEnd_le_right o) (ho (left_mem_Icc.2 le_rfl)).2⟩

end IsCuts

end FloerAnalysis.BDC
