/-
The rows of a curve in an annulus at the heights of the hole.
-/
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Plotted

/-!
# Rows beside the hole

At the heights of the hole, the continued curve has points on the left of the hole, as many at every
height, then the vertical lines through the hole, and then points on the right of the hole.
-/

open Set Filter PlanarAlgebra PlanarAlgebraB TangleB
open scoped ContDiff Topology

namespace ComparisonTheorems.AnnularIsotopy

/-- A function that is constant near every point of an interval is constant on it. -/
theorem eq_of_forall_eventually_eq {α : Type*} {f : ℝ → α} {S : Set ℝ} (hS : IsPreconnected S)
    (h : ∀ y ∈ S, ∀ᶠ y' in 𝓝 y, f y' = f y) {y y' : ℝ} (hy : y ∈ S) (hy' : y' ∈ S) :
    f y = f y' := by
  have := Subtype.preconnectedSpace hS
  have h1 : IsLocallyConstant fun y : S => f y := by
    rw [IsLocallyConstant.iff_eventually_eq]
    exact fun y => continuous_subtype_val.continuousAt.eventually (h y y.2)
  exact h1.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨y', hy'⟩

namespace IsPlotted

variable {j k : ℕ} {T : Set ℂ} {P : List ℂ} {w : List Entry}

/-- A point of the curve that is not marked is inside the annulus. -/
theorem notMem_frontier (h : IsPlotted j k T P w) {z : ℂ} (hz : z ∈ T) (hm : z ∉ annulusMarks j k) :
    z ∉ frontier (annulus j k) := fun hf => hm (h.inter_frontier ▸ ⟨hz, hf⟩)

/-- At the heights of the hole the points of the continued curve are on the left of the hole, on the
vertical lines through it, or on its right. -/
theorem re_cases (h : IsPlotted j k T P w) {z : ℂ} (hz : z ∈ T ∪ rays j k)
    (him : z.im ∈ Icc (0 : ℝ) 1) :
    z.re < 0 ∨ (∃ i : ℕ, 1 ≤ i ∧ i ≤ j ∧ z.re = i) ∨ (j : ℝ) + 1 < z.re := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hmark : z ∈ annulusMarks j k → ∃ i : ℕ, 1 ≤ i ∧ i ≤ j ∧ z.re = i := fun hm => by
    rcases mem_annulusMarks.1 hm with ⟨h1, -⟩ | ⟨-, h1 | h1⟩
    · exact h1
    · linarith [him.1]
    · linarith [him.2]
  rcases hz with hz | ⟨h1, -⟩ | ⟨-, h1 | h1⟩
  · by_cases hm : z ∈ annulusMarks j k
    · exact Or.inr (Or.inl (hmark hm))
    · have hA := (mem_annulus' rfl rfl rfl).1 (h.subset_annulus hz)
      have hf := h.notMem_frontier hz hm
      rw [mem_frontier_annulus' rfl rfl rfl] at hf
      by_contra hcon
      rw [not_or, not_or, not_lt, not_lt] at hcon
      refine hA.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · exact lt_of_le_of_ne hcon.1 fun h1 => hf (Or.inr ⟨⟨hcon.1, hcon.2.2⟩, him, Or.inl h1.symm⟩)
      · exact lt_of_le_of_ne hcon.2.2 fun h1 =>
          hf (Or.inr ⟨⟨hcon.1, hcon.2.2⟩, him, Or.inr (Or.inl h1)⟩)
      · exact lt_of_le_of_ne him.1 fun h1 =>
          hf (Or.inr ⟨⟨hcon.1, hcon.2.2⟩, him, Or.inr (Or.inr (Or.inl h1.symm))⟩)
      · exact lt_of_le_of_ne him.2 fun h1 =>
          hf (Or.inr ⟨⟨hcon.1, hcon.2.2⟩, him, Or.inr (Or.inr (Or.inr h1))⟩)
  · exact Or.inr (Or.inl h1)
  · linarith [him.1]
  · linarith [him.2]

/-- At all heights of the hole equally many points are on its left. -/
theorem ncard_row_inter_Iio_zero (h : IsPlotted j k T P w) {y y' : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (hy' : y' ∈ Icc (0 : ℝ) 1) : (row (T ∪ rays j k) y ∩ Iio 0).ncard =
      (row (T ∪ rays j k) y' ∩ Iio 0).ncard := by
  obtain ⟨a, ha⟩ := h.exists_isDrawn
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  refine eq_of_forall_eventually_eq (f := fun y => (row (T ∪ rays j k) y ∩ Iio 0).ncard)
    isPreconnected_Icc (fun y hy => ?_) hy hy'
  have h0 : (⟨0, y⟩ : ℂ) ∉ T ∪ rays j k := fun h0 => by
    rcases h.re_cases h0 hy with h1 | ⟨i, h1, -, h2⟩ | h1
    · exact lt_irrefl _ h1
    · have h1' : (1 : ℝ) ≤ i := by exact_mod_cast h1
      have h2' : (0 : ℝ) = i := h2
      linarith
    · have h1' : (j : ℝ) + 1 < 0 := h1
      linarith
  refine (ha.eventually_ncard (m := fun _ => 0) continuousAt_const (fun i hi => ?_) ?_).mono
    fun y' h' => h'.2
  · obtain ⟨-, h1, -⟩ := h.exists_isParabolaAt i
    exact absurd (hi ▸ hy) h1
  · filter_upwards [eventually_mk_swap (ha.isClosed.isOpen_compl.mem_nhds h0)] with p hp _
    exact hp

/-- The number of points on the left of a vertical line through the hole. -/
theorem rank_of_re_eq (h : IsPlotted j k T P w) {z : ℂ} (him : z.im ∈ Icc (0 : ℝ) 1) {i : ℕ}
    (h1 : 1 ≤ i) (hi : i ≤ j) (hz : z.re = i) :
    rank (T ∪ rays j k) z + 1 = (row (T ∪ rays j k) z.im ∩ Iio 0).ncard + i := by
  obtain ⟨a, ha⟩ := h.exists_isDrawn
  have h2 : row (T ∪ rays j k) z.im ∩ Iio z.re =
      (row (T ∪ rays j k) z.im ∩ Iio 0) ∪ ((↑) : ℕ → ℝ) '' Ico 1 i := by
    have h1' : (1 : ℝ) ≤ i := by exact_mod_cast h1
    have hi' : (i : ℝ) ≤ j := by exact_mod_cast hi
    ext x
    rw [hz]
    constructor
    · rintro ⟨hx, hxi⟩
      have hxi' : x < i := hxi
      rcases h.re_cases hx him with h3 | ⟨i', h3, -, h4⟩ | h3
      · exact Or.inl ⟨hx, h3⟩
      · have h4' : x = i' := h4
        refine Or.inr ⟨i', ⟨h3, ?_⟩, h4'.symm⟩
        rw [h4'] at hxi'
        exact_mod_cast hxi'
      · have h3' : (j : ℝ) + 1 < x := h3
        linarith
    · rintro (⟨hx, hx0⟩ | ⟨i', ⟨h3, h4⟩, rfl⟩)
      · exact ⟨hx, lt_of_lt_of_le (mem_Iio.1 hx0) (by linarith)⟩
      · exact ⟨Or.inr (Or.inl ⟨⟨i', h3, by omega, rfl⟩, him⟩), mem_Iio.2 (by exact_mod_cast h4)⟩
  rw [rank, h2, ncard_union_eq ?_ ((ha.finite_row _).inter_of_left _) ((finite_Ico 1 i).image _),
    ncard_image_of_injective _ Nat.cast_injective, ← Finset.coe_Ico, ncard_coe_finset,
    Nat.card_Ico]
  · omega
  · refine disjoint_left.2 fun x hx => ?_
    rintro ⟨i', ⟨h3, -⟩, rfl⟩
    have h3' : (0 : ℝ) ≤ i' := Nat.cast_nonneg i'
    exact absurd hx.2 (not_lt.2 h3')

end IsPlotted

end ComparisonTheorems.AnnularIsotopy
