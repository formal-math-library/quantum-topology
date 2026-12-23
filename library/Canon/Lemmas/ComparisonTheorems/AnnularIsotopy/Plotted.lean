/-
Plane curves in an annulus that are read as a word of cups, caps and the hole from top to bottom.
-/
import Canon.Lemmas.AnnularIsotopy.AnnulusSegments
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Matching
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Rays
import Canon.PlanarAlgebra.Annular
import Mathlib.Data.List.GetD

/-!
# Curves in an annulus read from top to bottom

A curve in the annulus `A_{j,k}` is read from top to bottom as a list of slices, which are cups,
caps and the hole. The points where the curve turns and the hole are at different heights, with the
numbers of points on their left that the slices give. Continued vertically beyond the annulus, the
curve is a closed curve in the plane that is a parabola near its turning points and a graph over the
vertical axis elsewhere.
-/

open Set Filter PlanarAlgebra PlanarAlgebraB TangleB
open scoped ContDiff Topology

namespace ComparisonTheorems.AnnularIsotopy

/-- A slice of an annular tangle without boxes: a cup, a cap or the hole. -/
abbrev Entry : Type :=
  Slice (Holed fun _ => Empty)

/-- The curve `T` in the annulus `A_{j,k}` shows the slice `g` at the point `p`: as many points of
`T` as `g` says lie on the left of `p`, and `p` is a turning point inside the annulus, above or
below the hole, that opens downwards for a cap and upwards for a cup; for the hole it is the
midpoint of its left edge. -/
def ShowsAt (j k : ℕ) (T : Set ℂ) (p : ℂ) (g : Entry) : Prop :=
  rank T p = g.pos ∧
    ((∃ b a, g.2 = Sum.inl b ∧ p ∉ frontier (annulus j k) ∧ p.im ∉ Icc (0 : ℝ) 1 ∧
        IsParabolaAt T p (if b then -1 else 1) a) ∨
      (∃ x, g.2 = Sum.inr ⟨j, x⟩) ∧ p = ⟨0, 1 / 2⟩)

/-- The hole is shown at the midpoint of its left edge. -/
theorem ShowsAt.eq_of_isRight {j k : ℕ} {T : Set ℂ} {p : ℂ} {g : Entry} (h : ShowsAt j k T p g)
    (hg : g.2.isRight) : p = ⟨0, 1 / 2⟩ := by
  rcases h.2 with ⟨b, a, hb, -⟩ | ⟨-, h1⟩
  · simp [hb] at hg
  · exact h1

/-- Cups and caps are shown above or below the hole. -/
theorem ShowsAt.notMem_Icc {j k : ℕ} {T : Set ℂ} {p : ℂ} {g : Entry} (h : ShowsAt j k T p g)
    (hg : g.2.isLeft) : p.im ∉ Icc (0 : ℝ) 1 := by
  rcases h.2 with ⟨b, a, -, -, h1, -⟩ | ⟨⟨x, hx⟩, -⟩
  · exact h1
  · simp [hx] at hg

/-- The set `T` is a compact curve in the annulus `A_{j,k}` with its ends in the marked points. Read
from top to bottom it shows the slices `w` at the points `P`, and elsewhere it is the graph of a
smooth function over the vertical axis. -/
structure IsPlotted (j k : ℕ) (T : Set ℂ) (P : List ℂ) (w : List Entry) : Prop where
  isCompact : IsCompact T
  subset_annulus : T ⊆ annulus j k
  inter_frontier : T ∩ frontier (annulus j k) = annulusMarks j k
  pairwise : P.Pairwise fun p p' => p'.im < p.im
  showsAt : List.Forall₂ (ShowsAt j k T) P w
  exists_graph : ∀ p ∈ T, p ∉ P → ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g p.im = p.re ∧
    ∀ᶠ z in 𝓝 p, z ∈ T ↔ z ∈ annulus j k ∧ z.re = g z.im

open Classical in
/-- The function `g` at the heights where the vertical line through `p` is in the annulus, continued
by a constant. -/
noncomputable def continued (j k : ℕ) (p : ℂ) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  if (⟨p.re, y⟩ : ℂ) ∈ annulus j k then g y else p.re

/-- The continued function has the same value at the height of the point. -/
theorem continued_im {j k : ℕ} {p : ℂ} {g : ℝ → ℝ} (hgp : g p.im = p.re) :
    continued j k p g p.im = p.re := by
  rw [continued, hgp, ite_self]

/-- The continued function is continuous at the height of the point. -/
theorem continuousAt_continued {j k : ℕ} {p : ℂ} {g : ℝ → ℝ} (hg : ContinuousAt g p.im)
    (hgp : g p.im = p.re) : ContinuousAt (continued j k p g) p.im := by
  rw [ContinuousAt, continued_im hgp]
  rw [ContinuousAt, hgp] at hg
  intro U hU
  have h1 : ∀ᶠ y in 𝓝 p.im, g y ∈ U := hg hU
  show ∀ᶠ y in 𝓝 p.im, continued j k p g y ∈ U
  filter_upwards [h1] with y hy
  rw [continued]
  split_ifs
  · exact hy
  · exact mem_of_mem_nhds hU

/-- Where the curve is a graph over the vertical axis in the annulus, the continued curve is a graph
over the vertical axis in the plane. -/
theorem isUprightAt_union_rays {j k : ℕ} {T : Set ℂ}
    (hT : T ∩ frontier (annulus j k) = annulusMarks j k) {p : ℂ} (hp : p ∈ T)
    (hpA : p ∈ annulus j k) {g : ℝ → ℝ} (hg : ContinuousAt g p.im) (hgp : g p.im = p.re)
    (h : ∀ᶠ z in 𝓝 p, z ∈ T ↔ z ∈ annulus j k ∧ z.re = g z.im) :
    IsUprightAt (T ∪ rays j k) p (continued j k p g) := by
  refine ⟨continuousAt_continued hg hgp, continued_im hgp, ?_⟩
  -- near `p` the annulus is seen on the vertical line through `p`
  have hproj : Tendsto (fun z : ℂ => (⟨p.re, z.im⟩ : ℂ)) (𝓝 p) (𝓝 p) := by
    have h1 : ContinuousAt (fun z : ℂ => (⟨p.re, z.im⟩ : ℂ)) p :=
      continuous_mk_swap.continuousAt.comp
        (Complex.continuous_im.continuousAt.prodMk continuousAt_const)
    exact h1
  by_cases hpf : p ∈ frontier (annulus j k)
  · have hpm : p ∈ annulusMarks j k := hT ▸ ⟨hp, hpf⟩
    obtain ⟨L, hL, hLA⟩ := eventually_mem_annulus_iff hpm
    filter_upwards [h, hLA, hproj.eventually hLA,
      eventually_mem_rays_iff (annulusMarks_subset_rays j k hpm)] with z h1 h2 h3 h4
    have h5 : L ⟨p.re, z.im⟩ = L z := by
      rcases hL with rfl | rfl <;> simp
    rw [h5, ← h2] at h3
    rw [mem_union, h1, h4, continued]
    by_cases hz : z ∈ annulus j k
    · rw [if_pos (h3.2 hz)]
      constructor
      · rintro (h6 | ⟨h6, h7⟩)
        · exact h6.2
        · rw [h6, h7 hz, hgp]
      · exact fun h6 => Or.inl ⟨hz, h6⟩
    · rw [if_neg fun h6 => hz (h3.1 h6)]
      exact ⟨fun h6 => h6.elim (fun h7 => absurd h7.1 hz) And.left,
        fun h6 => Or.inr ⟨h6, fun h7 => absurd h7 hz⟩⟩
  · have hpi : annulus j k ∈ 𝓝 p := by
      rw [← mem_interior_iff_mem_nhds]
      by_contra hcon
      exact hpf ⟨subset_closure hpA, hcon⟩
    have hpr : p ∉ rays j k := fun hr =>
      hpf (annulusMarks_subset_frontier (mem_annulusMarks_of_mem_rays hr hpA))
    filter_upwards [h, hpi, hproj hpi, (isClosed_rays j k).isOpen_compl.mem_nhds hpr] with
      z h1 h2 h3 h4
    rw [mem_union, h1, continued, if_pos (show (⟨p.re, z.im⟩ : ℂ) ∈ annulus j k from h3)]
    exact ⟨fun h5 => h5.elim And.right fun h6 => absurd h6 h4, fun h5 => Or.inl ⟨h2, h5⟩⟩

/-- On the added vertical lines the continued curve is a vertical line. -/
theorem isUprightAt_const_of_mem_rays {j k : ℕ} {T : Set ℂ} (hTc : IsClosed T)
    (hT : annulusMarks j k ⊆ T) {p : ℂ} (hp : p ∈ rays j k) (hpT : p ∉ T) :
    IsUprightAt (T ∪ rays j k) p fun _ => p.re := by
  have hpA : p ∉ annulus j k := fun h => hpT (hT (mem_annulusMarks_of_mem_rays hp h))
  refine ⟨continuousAt_const, rfl, ?_⟩
  filter_upwards [eventually_mem_rays_iff hp, (isClosed_annulus j k).isOpen_compl.mem_nhds hpA,
    hTc.isOpen_compl.mem_nhds hpT] with z h1 h2 h3
  rw [mem_union, h1]
  exact ⟨fun h => h.elim (fun h4 => absurd h4 h3) And.left,
    fun h => Or.inr ⟨h, fun h4 => absurd h4 h2⟩⟩

/-- A turning point inside the annulus is a turning point of the continued curve. -/
theorem IsParabolaAt.union_rays {j k : ℕ} {T : Set ℂ} (hTA : T ⊆ annulus j k) {p : ℂ}
    (hpf : p ∉ frontier (annulus j k)) {s : ℝ} {a : ℝ → ℝ} (h : IsParabolaAt T p s a) :
    IsParabolaAt (T ∪ rays j k) p s a := by
  refine ⟨h.1, h.2.1, ?_⟩
  have hp : p ∈ T := h.2.2.self_of_nhds.2 (by simp [h.2.1])
  have hpr : p ∉ rays j k := fun hr =>
    hpf (annulusMarks_subset_frontier (mem_annulusMarks_of_mem_rays hr (hTA hp)))
  filter_upwards [h.2.2, (isClosed_rays j k).isOpen_compl.mem_nhds hpr] with z h1 h2
  rw [mem_union, ← h1]
  exact ⟨fun h => h.elim id fun h3 => absurd h3 h2, Or.inl⟩

/-- A point inside the annulus is inside the outer rectangle. -/
theorem mem_Ioo_of_notMem_frontier {j k : ℕ} {p : ℂ} (hp : p ∈ annulus j k)
    (hpf : p ∉ frontier (annulus j k)) :
    p.re ∈ Ioo (-(1 / 2) : ℝ) (((j : ℝ) + 2) * (k + 1) - 1 / 2) ∧
      p.im ∈ Ioo (-(1 / 2) : ℝ) (j + 3 / 2) := by
  rw [mem_annulus' rfl rfl rfl] at hp
  rw [mem_frontier_annulus' rfl rfl rfl] at hpf
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact lt_of_le_of_ne hp.1.1.1 fun h => hpf (Or.inl ⟨hp.1.1, hp.1.2, by simp [← h]⟩)
  · exact lt_of_le_of_ne hp.1.1.2 fun h => hpf (Or.inl ⟨hp.1.1, hp.1.2, by simp [h]⟩)
  · exact lt_of_le_of_ne hp.1.2.1 fun h => hpf (Or.inl ⟨hp.1.1, hp.1.2, by simp [← h]⟩)
  · exact lt_of_le_of_ne hp.1.2.2 fun h => hpf (Or.inl ⟨hp.1.1, hp.1.2, by simp [h]⟩)

/-- At the heights of the annulus above and below the hole there are no vertical continuations. -/
theorem row_union_rays {j k : ℕ} {T : Set ℂ} {y : ℝ} (hy : y ∈ Ioo (-(1 / 2) : ℝ) (j + 3 / 2))
    (hy' : y ∉ Icc (0 : ℝ) 1) : row (T ∪ rays j k) y = row T y := by
  ext x
  rw [mem_row, mem_row, mem_union, or_iff_left]
  rintro (⟨-, h⟩ | ⟨-, h | h⟩)
  · exact hy' h
  · exact absurd hy.1 (not_lt.2 h)
  · exact absurd hy.2 (not_lt.2 h)

/-- On the left of the lines above and below the hole, and at all other heights of the annulus,
there are no vertical continuations. -/
theorem row_union_rays_inter_Iio {j k : ℕ} {T : Set ℂ} {y x : ℝ}
    (hy : y ∈ Ioo (-(1 / 2) : ℝ) (j + 3 / 2)) (h : y ∈ Icc (0 : ℝ) 1 → x ≤ 1) :
    row (T ∪ rays j k) y ∩ Iio x = row T y ∩ Iio x := by
  by_cases hI : y ∈ Icc (0 : ℝ) 1
  · ext x'
    simp only [mem_inter_iff, mem_row, mem_union, mem_Iio, and_congr_left_iff, or_iff_left_iff_imp]
    rintro hx' (⟨⟨i, h1, -, h3⟩, -⟩ | ⟨-, h4 | h4⟩)
    · have h1' : (1 : ℝ) ≤ i := by exact_mod_cast h1
      have h3' : x' = i := h3
      linarith [h hI]
    · exact absurd hy.1 (not_lt.2 h4)
    · exact absurd hy.2 (not_lt.2 h4)
  · rw [row_union_rays hy hI]

/-- The slices count the points of the continued curve as well. -/
theorem ShowsAt.rank_union_rays {j k : ℕ} {T : Set ℂ} (hTA : T ⊆ annulus j k) {p : ℂ} {g : Entry}
    (h : ShowsAt j k T p g) : rank (T ∪ rays j k) p = g.pos := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [← h.1, rank, rank]
  rcases h.2 with ⟨b, a, -, hpf, him, ha⟩ | ⟨-, rfl⟩
  · have hp : p ∈ T := ha.2.2.self_of_nhds.2 (by simp [ha.2.1])
    rw [row_union_rays (mem_Ioo_of_notMem_frontier (hTA hp) hpf).2 him]
  · rw [row_union_rays_inter_Iio ⟨by norm_num, by norm_num; linarith⟩ fun _ => zero_le_one]

/-- The places of the cups and caps in a word. -/
abbrev Turn (w : List Entry) : Type :=
  {i : Fin w.length // (w.get i).2.isLeft}

/-- The direction in which a curve opens at a cup or cap of a word: `1` upwards, `-1` downwards. -/
noncomputable def opening (w : List Entry) (i : Turn w) : ℝ :=
  if (w.get i).2.getLeft i.2 then -1 else 1

namespace IsPlotted

variable {j k : ℕ} {T : Set ℂ} {P : List ℂ} {w : List Entry}

/-- The curve has all marked points. -/
theorem annulusMarks_subset (h : IsPlotted j k T P w) : annulusMarks j k ⊆ T :=
  h.inter_frontier ▸ inter_subset_left

/-- The midpoint of the left edge of the hole is not on the curve. -/
theorem hole_notMem (h : IsPlotted j k T P w) : (⟨0, 1 / 2⟩ : ℂ) ∉ T := by
  intro hT
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h1 : (⟨0, 1 / 2⟩ : ℂ) ∈ annulusMarks j k := by
    rw [← h.inter_frontier]
    refine ⟨hT, (mem_frontier_annulus' rfl rfl rfl).2 (Or.inr ⟨⟨le_rfl, ?_⟩, ?_, Or.inl rfl⟩)⟩
    · positivity
    · norm_num
  rcases mem_annulusMarks.1 h1 with ⟨-, h2 | h2⟩ | ⟨-, h2 | h2⟩
  · norm_num at h2
  · norm_num at h2
  · norm_num at h2
  · have h3 : (1 / 2 : ℝ) = j + 3 / 2 := h2
    linarith

/-- The slices are shown at the points of the list. -/
theorem showsAt_getD (h : IsPlotted j k T P w) (i : Fin w.length) :
    ShowsAt j k T (P.getD i 0) (w.get i) := by
  have hlen := h.showsAt.length_eq
  have h1 := h.showsAt.get (i := i) (by omega) i.2
  rwa [List.getD_eq_getElem _ _ (by omega)]

/-- Later slices are lower. -/
theorem im_getD_lt (h : IsPlotted j k T P w) {i i' : Fin w.length} (hi : i < i') :
    (P.getD i' 0).im < (P.getD i 0).im := by
  have hlen := h.showsAt.length_eq
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  exact List.pairwise_iff_getElem.1 h.pairwise i i' (by omega) (by omega) hi

/-- The points at which cups and caps are shown are turning points inside the annulus, above or
below the hole. -/
theorem exists_isParabolaAt (h : IsPlotted j k T P w) (i : Turn w) :
    P.getD i.1 0 ∉ frontier (annulus j k) ∧ (P.getD i.1 0).im ∉ Icc (0 : ℝ) 1 ∧
      ∃ a, IsParabolaAt T (P.getD i.1 0) (opening w i) a := by
  rcases (h.showsAt_getD i.1).2 with ⟨b, a, hb, hf, him, ha⟩ | ⟨⟨x, hx⟩, -⟩
  · refine ⟨hf, him, a, ?_⟩
    have h1 : (w.get i.1).2.getLeft i.2 = b := by
      simp only [hb, Sum.getLeft_inl]
    rwa [opening, h1]
  · have h1 := i.2
    rw [hx] at h1
    simp at h1

/-- A point of the curve that is in the list is the turning point of a cup or cap. -/
theorem notMem_of_forall_ne (h : IsPlotted j k T P w) {z : ℂ} (hz : z ∈ T)
    (hq : ∀ i : Turn w, z ≠ P.getD i.1 0) : z ∉ P := fun hP => by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hP
  have hlen := h.showsAt.length_eq
  let i : Fin w.length := ⟨n, by omega⟩
  have hi : P.getD i 0 = P[n] := List.getD_eq_getElem _ _ hn
  rcases (h.showsAt_getD i).2 with ⟨b, a, hb, -⟩ | ⟨-, h1⟩
  · exact hq ⟨i, by rw [hb]; rfl⟩ hi.symm
  · rw [hi] at h1
    exact h.hole_notMem (h1 ▸ hz)

/-- The continued curve is drawn with the cups and caps of the word as its turning points. -/
theorem exists_isDrawn (h : IsPlotted j k T P w) :
    ∃ a, IsDrawn (T ∪ rays j k) (fun i : Turn w => P.getD i.1 0) (opening w) a := by
  choose hf him a ha using h.exists_isParabolaAt
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine ⟨a, h.isCompact.isClosed.union (isClosed_rays j k),
    ⟨-1, ((j : ℝ) + 2) * (k + 1), ?_⟩, fun i => ?_,
    fun i => (ha i).union_rays h.subset_annulus (hf i), fun i i' hi => ?_, fun z hz hq => ?_⟩
  · rintro z (hz | ⟨⟨i, h1, h2, h3⟩, -⟩ | ⟨⟨i, h1, h2, h3⟩, -⟩)
    · have h1 := ((mem_annulus' rfl rfl rfl).1 (h.subset_annulus hz)).1.1
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · have h1' : (1 : ℝ) ≤ i := by exact_mod_cast h1
      have h2' : (i : ℝ) ≤ j := by exact_mod_cast h2
      rw [h3]
      constructor <;> nlinarith
    · have h1' : (1 : ℝ) ≤ i := by exact_mod_cast h1
      have h2' : (i : ℝ) ≤ k := by exact_mod_cast h2
      rw [h3]
      constructor <;> nlinarith
  · rw [opening]
    split_ifs <;> norm_num
  · have hi' : (P.getD i.1 0).im = (P.getD i'.1 0).im := hi
    rcases lt_trichotomy i.1 i'.1 with h1 | h1 | h1
    · exact absurd hi' (h.im_getD_lt h1).ne'
    · exact Subtype.ext h1
    · exact absurd hi' (h.im_getD_lt h1).ne
  · by_cases hzT : z ∈ T
    · obtain ⟨g, hg, hgz, hgT⟩ := h.exists_graph z hzT (h.notMem_of_forall_ne hzT hq)
      exact ⟨_, isUprightAt_union_rays h.inter_frontier hzT (h.subset_annulus hzT)
        hg.continuous.continuousAt hgz hgT⟩
    · exact ⟨_, isUprightAt_const_of_mem_rays h.isCompact.isClosed h.annulusMarks_subset
        (hz.resolve_left hzT) hzT⟩

end IsPlotted

end ComparisonTheorems.AnnularIsotopy
