/-
Two curves in an annulus that are read as the same word are matched row by row.
-/
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Beside
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Heights

/-!
# Matching curves that are read as the same word

For two curves in the annulus `A_{j,k}` that are read as the same word from top to bottom, an
increasing diffeomorphism of the line carries the heights of one to those of the other. So their
continuations beyond the annulus are matched.
-/

open Set Filter PlanarAlgebra PlanarAlgebraB TangleB
open scoped ContDiff Topology

namespace ComparisonTheorems.AnnularIsotopy

/-- Half the height of a slice: the hole has height one, cups and caps count as points. -/
noncomputable def halfHeight (g : Entry) : ℝ :=
  if g.2.isLeft then 0 else 1 / 2

/-- Half the height of a slice is not negative. -/
theorem halfHeight_nonneg (g : Entry) : 0 ≤ halfHeight g := by
  rw [halfHeight]
  split_ifs <;> norm_num

/-- Half the height of the hole. -/
theorem halfHeight_of_isRight {g : Entry} (hg : g.2.isRight) : halfHeight g = 1 / 2 :=
  if_neg (by simpa using hg)

variable {j k : ℕ} {T : Set ℂ} {p p' : ℂ} {g g' : Entry}

/-- The slices lie strictly between the horizontal edges of the outer rectangle. -/
theorem ShowsAt.mem_Ioo (h : ShowsAt j k T p g) (hTA : T ⊆ annulus j k) :
    -(1 / 2) < p.im - halfHeight g ∧ p.im + halfHeight g < j + 3 / 2 := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rcases h.2 with ⟨b, a, hb, hf, -, ha⟩ | ⟨⟨x, hx⟩, rfl⟩
  · have hp : p ∈ T := ha.2.2.self_of_nhds.2 (by simp [ha.2.1])
    have h1 := (mem_Ioo_of_notMem_frontier (hTA hp) hf).2
    simpa [halfHeight, hb] using h1
  · simp only [halfHeight, hx, Sum.isLeft_inr]
    constructor
    · norm_num
    · norm_num
      linarith

/-- Different slices are at disjoint heights. -/
theorem ShowsAt.add_lt (h : ShowsAt j k T p g) (h' : ShowsAt j k T p' g') (hlt : p.im < p'.im) :
    p.im + halfHeight g < p'.im - halfHeight g' := by
  rcases h.2 with ⟨b, a, hb, -, him, -⟩ | ⟨⟨x, hx⟩, rfl⟩ <;>
    rcases h'.2 with ⟨b', a', hb', -, him', -⟩ | ⟨⟨x', hx'⟩, rfl⟩
  · simpa [halfHeight, hb, hb'] using hlt
  · simp only [halfHeight, hb, hx', Sum.isLeft_inl, Sum.isLeft_inr]
    rw [mem_Icc, not_and_or, not_le, not_le] at him
    norm_num at hlt ⊢
    rcases him with him | him <;> linarith
  · simp only [halfHeight, hb', hx, Sum.isLeft_inl, Sum.isLeft_inr]
    rw [mem_Icc, not_and_or, not_le, not_le] at him'
    norm_num at hlt ⊢
    rcases him' with him' | him' <;> linarith
  · exact absurd hlt (lt_irrefl _)

/-- The heights of two curves that are read as the same word correspond under an increasing
diffeomorphism of the line that is the identity at the heights of the hole and outside the outer
rectangle, and a translation near the heights of cups and caps. -/
theorem IsPlotted.exists_isIncrDiffeo {T' : Set ℂ} {P P' : List ℂ} {w : List Entry}
    (h : IsPlotted j k T P w) (h' : IsPlotted j k T' P' w) (hole : ∃ g ∈ w, g.2.isRight) :
    ∃ φ, IsIncrDiffeo φ ∧ (∀ y ≤ -(1 / 2), φ y = y) ∧ (∀ y, (j : ℝ) + 3 / 2 ≤ y → φ y = y) ∧
      (∀ y ∈ Icc (0 : ℝ) 1, φ y = y) ∧ ∀ i : Turn w, ∀ᶠ y in 𝓝 (P.getD i.1 0).im,
        φ y = (P'.getD i.1 0).im + (y - (P.getD i.1 0).im) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  let y : Fin w.length → ℝ := fun i => (P.getD i 0).im
  let y' : Fin w.length → ℝ := fun i => (P'.getD i 0).im
  let r : Fin w.length → ℝ := fun i => halfHeight (w.get i)
  have hr : ∀ i, 0 ≤ r i := fun i => halfHeight_nonneg _
  have hm := fun i => (h.showsAt_getD i).mem_Ioo h.subset_annulus
  have hm' := fun i => (h'.showsAt_getD i).mem_Ioo h'.subset_annulus
  have hlt := fun i i' (hi : i < i') =>
    (h.showsAt_getD i').add_lt (h.showsAt_getD i) (h.im_getD_lt hi)
  have hlt' := fun i i' (hi : i < i') =>
    (h'.showsAt_getD i').add_lt (h'.showsAt_getD i) (h'.im_getD_lt hi)
  obtain ⟨φ, hφ, hl, hu, ε, hε, hp⟩ := exists_isIncrDiffeo_translate
    (α := fun i : Fin w.length => y i.rev - r i.rev) (β := fun i => y i.rev + r i.rev)
    (δ := fun i => y' i.rev - y i.rev) (show (-(1 / 2) : ℝ) < j + 3 / 2 by linarith)
    (fun i => by linarith [hr i.rev])
    (fun i => ⟨(hm i.rev).1, by linarith [(hm' i.rev).1]⟩)
    (fun i => ⟨(hm i.rev).2, by linarith [(hm' i.rev).2]⟩)
    (fun i i' hi => by
      have h1 : i'.rev < i.rev := Fin.rev_lt_rev.2 hi
      exact ⟨hlt _ _ h1, by linarith [hlt' _ _ h1]⟩)
  refine ⟨φ, hφ, hl, hu, fun t ht => ?_, fun i => ?_⟩
  · obtain ⟨g, hg, hg2⟩ := hole
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hg
    let i : Fin w.length := ⟨n, hn⟩
    have h2 := hp i.rev t
    have h3 : r i = 1 / 2 := halfHeight_of_isRight hg2
    simp only [Fin.rev_rev, h3, y, y', (h.showsAt_getD i).eq_of_isRight hg2,
      (h'.showsAt_getD i).eq_of_isRight hg2] at h2
    rw [h2 ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    ring
  · have h1 := hp i.1.rev
    simp only [Fin.rev_rev] at h1
    filter_upwards [Icc_mem_nhds (show (P.getD i.1 0).im - ε < (P.getD i.1 0).im by linarith)
      (show (P.getD i.1 0).im < (P.getD i.1 0).im + ε by linarith)] with t ht
    rw [h1 t ⟨by linarith [ht.1, hr i.1], by linarith [ht.2, hr i.1]⟩]
    simp only [y, y']
    ring

/-- Outside the annulus, and on the horizontal edges of the outer rectangle, only the vertical
continuations are met. -/
theorem IsPlotted.row_union_rays_of_outer {P : List ℂ} {w : List Entry} (h : IsPlotted j k T P w)
    {y : ℝ} (hy : y ≤ -(1 / 2) ∨ (j : ℝ) + 3 / 2 ≤ y) :
    row (T ∪ rays j k) y = row (rays j k) y := by
  ext x
  rw [mem_row, mem_row, mem_union, or_iff_right_iff_imp]
  intro hx
  have hA := (mem_annulus' rfl rfl rfl).1 (h.subset_annulus hx)
  refine annulusMarks_subset_rays j k (h.inter_frontier ▸ ⟨hx, ?_⟩)
  refine (mem_frontier_annulus' rfl rfl rfl).2 (Or.inl ⟨hA.1.1, hA.1.2, ?_⟩)
  rcases hy with hy | hy
  · exact Or.inr (Or.inr (Or.inl (le_antisymm hy hA.1.2.1)))
  · exact Or.inr (Or.inr (Or.inr (le_antisymm hA.1.2.2 hy)))

/-- At the heights of the hole a point of the continued curve is on the left of the hole if and only
if it has fewer points on its left than the hole. -/
theorem IsPlotted.re_neg_iff {P : List ℂ} {w : List Entry} (h : IsPlotted j k T P w) {z : ℂ}
    (hz : z ∈ T ∪ rays j k) :
    z.re < 0 ↔ rank (T ∪ rays j k) z < (row (T ∪ rays j k) z.im ∩ Iio 0).ncard := by
  obtain ⟨a, ha⟩ := h.exists_isDrawn
  constructor
  · intro hlt
    exact ncard_lt_ncard ((inter_subset_inter_right _ (Iio_subset_Iio hlt.le)).ssubset_of_mem_notMem
      ⟨hz, hlt⟩ fun h => lt_irrefl z.re h.2) ((ha.finite_row _).inter_of_left _)
  · intro hlt
    by_contra hcon
    exact absurd hlt (not_lt.2 (ncard_le_ncard (inter_subset_inter_right _
      (Iio_subset_Iio (not_lt.1 hcon))) ((ha.finite_row _).inter_of_left _)))

/-- Curves that are read as the same word have equally many points on the left of the hole. -/
theorem IsPlotted.ncard_left_eq {T' : Set ℂ} {P P' : List ℂ} {w : List Entry}
    (h : IsPlotted j k T P w) (h' : IsPlotted j k T' P' w) (hole : ∃ g ∈ w, g.2.isRight) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) :
    (row (T ∪ rays j k) y ∩ Iio 0).ncard = (row (T' ∪ rays j k) y ∩ Iio 0).ncard := by
  obtain ⟨g, hg, hg2⟩ := hole
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hg
  have h1 : ∀ {T : Set ℂ} {P : List ℂ} (h : IsPlotted j k T P w),
      (row (T ∪ rays j k) y ∩ Iio 0).ncard = (w.get ⟨n, hn⟩).pos := by
    intro T P h
    have h2 := h.showsAt_getD ⟨n, hn⟩
    rw [← h2.rank_union_rays h.subset_annulus, h2.eq_of_isRight hg2,
      h.ncard_row_inter_Iio_zero hy (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)]
    rfl
  rw [h1 h, h1 h']

/-- Two curves that are read as the same word are matched. -/
theorem IsPlotted.exists_isMatched {T' : Set ℂ} {P P' : List ℂ} {w : List Entry}
    (h : IsPlotted j k T P w) (h' : IsPlotted j k T' P' w) (hole : ∃ g ∈ w, g.2.isRight) :
    ∃ φ a a', IsMatched (T ∪ rays j k) (T' ∪ rays j k) φ (fun i : Turn w => P.getD i.1 0)
        (fun i => P'.getD i.1 0) (opening w) a a' ∧
      (∀ y, y ≤ -(1 / 2) ∨ (j : ℝ) + 3 / 2 ≤ y → φ y = y) ∧ ∀ y ∈ Icc (0 : ℝ) 1, φ y = y := by
  obtain ⟨φ, hφ, hl, hr, h01, hev⟩ := h.exists_isIncrDiffeo h' hole
  obtain ⟨a, ha⟩ := h.exists_isDrawn
  obtain ⟨a', ha'⟩ := h'.exists_isDrawn
  refine ⟨φ, a, a', ⟨ha, ha', hφ, hev, fun i => ?_, ⟨(j : ℝ) + 3 / 2, ?_⟩⟩,
    fun y hy => hy.elim (hl y) (hr y), h01⟩
  · rw [(h.showsAt_getD i.1).rank_union_rays h.subset_annulus,
      (h'.showsAt_getD i.1).rank_union_rays h'.subset_annulus]
  · rw [hr _ le_rfl, h.row_union_rays_of_outer (Or.inr le_rfl),
      h'.row_union_rays_of_outer (Or.inr le_rfl)]

end ComparisonTheorems.AnnularIsotopy
