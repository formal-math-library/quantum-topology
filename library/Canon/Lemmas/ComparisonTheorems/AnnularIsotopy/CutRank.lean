/-
The number of points on the left after the parts of a cut curve have slid.
-/
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.CutImage

/-!
# Counting points on the left after sliding

When the two parts of a cut curve slide independently, points on the left of the graph keep the
number of points of the curve on their left. For points on the right the points on the left of the
graph are those that have come to the new height.
-/

open Set Filter Function PlanarAlgebra PlanarAlgebraB TangleB IsotopyExtension
open scoped Topology

namespace ComparisonTheorems.AnnularIsotopy

/-- Sliding keeps the order of points at one height. -/
theorem slide_re_lt_iff {c χ : ℝ → ℝ} {e σ : ℝ} (hpos : ∀ y y', 0 < (c y' - e) / (c y - e))
    {z z' : ℂ} (him : z.im = z'.im) :
    (slide c e χ σ z).re < (slide c e χ σ z').re ↔ z.re < z'.re := by
  simp only [slide, him, add_lt_add_iff_left]
  rw [mul_lt_mul_iff_left₀ (hpos _ _), sub_lt_sub_iff_right]

namespace IsCut

variable {j k : ℕ} {T : Set ℂ} {c φ ψ : ℝ → ℝ}

/-- At one height sliding keeps the order of points on one side of the graph. -/
theorem shift_re_lt_shift_re_iff (h : IsCut j k T c φ ψ) {σ : ℝ} {z z' : ℂ} (him : z.im = z'.im)
    (hside : z.re < c z.im ↔ z'.re < c z'.im) :
    (shift j k c φ ψ σ z).re < (shift j k c φ ψ σ z').re ↔ z.re < z'.re := by
  by_cases hz : z.re < c z.im
  · rw [shift, shift, if_pos hz, if_pos (hside.1 hz)]
    exact slide_re_lt_iff h.scale_left_pos him
  · rw [shift, shift, if_neg hz, if_neg fun h1 => hz (hside.2 h1)]
    exact slide_re_lt_iff h.scale_right_pos him

/-- The new height of a point on the left. -/
theorem shift_im_of_lt {z : ℂ} (hz : z.re < c z.im) : (shift j k c φ ψ 1 z).im = φ z.im := by
  rw [shift, if_pos hz]
  simp [slide]

/-- The new height of a point on the right. -/
theorem shift_im_of_le {z : ℂ} (hz : c z.im ≤ z.re) : (shift j k c φ ψ 1 z).im = ψ z.im := by
  rw [shift, if_neg (not_lt.2 hz)]
  simp [slide]

/-- Sliding keeps the number of points of a row on one side of the graph. -/
theorem ncard_image_shift (h : IsCut j k T c φ ψ) {y : ℝ} {S : Set ℝ}
    (hS : (∀ x ∈ S, x < c y) ∨ ∀ x ∈ S, c y ≤ x) :
    ((fun x => (shift j k c φ ψ 1 ⟨x, y⟩).re) '' S).ncard = S.ncard := by
  refine InjOn.ncard_image fun x hx x' hx' he => ?_
  have h1 : x < c y ↔ x' < c y := by
    rcases hS with hS | hS
    · exact iff_of_true (hS x hx) (hS x' hx')
    · exact iff_of_false (not_lt.2 (hS x hx)) (not_lt.2 (hS x' hx'))
  rcases lt_trichotomy x x' with h2 | h2 | h2
  · exact absurd he ((h.shift_re_lt_shift_re_iff (z := ⟨x, y⟩) (z' := ⟨x', y⟩) rfl h1).2 h2).ne
  · exact h2
  · exact absurd he
      ((h.shift_re_lt_shift_re_iff (z := ⟨x', y⟩) (z' := ⟨x, y⟩) rfl h1.symm).2 h2).ne'

/-- A point on the left keeps the number of points of the curve on its left. -/
theorem rank_shift_of_lt (h : IsCut j k T c φ ψ) {q : ℂ} (hq : q.re < c q.im) :
    rank (shift j k c φ ψ 1 '' T) (shift j k c φ ψ 1 q) = rank T q := by
  have h1 : row (shift j k c φ ψ 1 '' T) (shift j k c φ ψ 1 q).im ∩
      Iio (shift j k c φ ψ 1 q).re =
      (fun x => (shift j k c φ ψ 1 ⟨x, q.im⟩).re) '' (row T q.im ∩ Iio q.re) := by
    ext x
    constructor
    · rintro ⟨⟨r, hr, he⟩, hlt⟩
      have hre : (shift j k c φ ψ 1 r).re = x := congrArg Complex.re he
      have him : (shift j k c φ ψ 1 r).im = (shift j k c φ ψ 1 q).im := by rw [he]
      have hlt' : x < (shift j k c φ ψ 1 q).re := hlt
      have h2 := (h.shift_re_lt_iff 1 q).2 hq
      have h3 : r.re < c r.im := (h.shift_re_lt_iff 1 r).1 (by rw [him, hre]; exact hlt'.trans h2)
      rw [shift_im_of_lt h3, shift_im_of_lt hq] at him
      have h4 : r.im = q.im := h.left.strictMono.injective him
      refine ⟨r.re, ⟨by rw [mem_row, ← h4]; exact hr, ?_⟩, ?_⟩
      · exact (h.shift_re_lt_shift_re_iff h4 (iff_of_true h3 hq)).1 (hre ▸ hlt')
      · simp only [← h4]
        exact hre
    · rintro ⟨x, ⟨hx, hlt⟩, rfl⟩
      have h2 : (⟨x, q.im⟩ : ℂ).re < c (⟨x, q.im⟩ : ℂ).im := lt_trans hlt hq
      refine ⟨⟨⟨x, q.im⟩, hx, Complex.ext rfl ?_⟩, ?_⟩
      · rw [shift_im_of_lt h2, shift_im_of_lt hq]
      · exact (h.shift_re_lt_shift_re_iff (z := ⟨x, q.im⟩) (z' := q) rfl (iff_of_true h2 hq)).2 hlt
  rw [rank, h1, h.ncard_image_shift (Or.inl fun x hx => lt_trans hx.2 hq), rank]

/-- A point on the right finds the points on the left of the graph that have come to its new
height. -/
theorem rank_shift_of_le (h : IsCut j k T c φ ψ) (hfin : ∀ y, (row T y).Finite) {q : ℂ}
    (hq : c q.im ≤ q.re) :
    rank (shift j k c φ ψ 1 '' T) (shift j k c φ ψ 1 q) + (row T q.im ∩ Iio (c q.im)).ncard =
      rank T q + (row T (invFun φ (ψ q.im)) ∩ Iio (c (invFun φ (ψ q.im)))).ncard := by
  set y := invFun φ (ψ q.im)
  have hy : φ y = ψ q.im := h.left.apply_invFun _
  have hqn : ¬q.re < c q.im := not_lt.2 hq
  have hq' := not_lt.1 fun h1 => hqn ((h.shift_re_lt_iff 1 q).1 h1)
  have h1 : row (shift j k c φ ψ 1 '' T) (shift j k c φ ψ 1 q).im ∩
      Iio (shift j k c φ ψ 1 q).re =
      (fun x => (shift j k c φ ψ 1 ⟨x, y⟩).re) '' (row T y ∩ Iio (c y)) ∪
        (fun x => (shift j k c φ ψ 1 ⟨x, q.im⟩).re) '' (row T q.im ∩ Ico (c q.im) q.re) := by
    ext x
    constructor
    · rintro ⟨⟨r, hr, he⟩, hlt⟩
      have hre : (shift j k c φ ψ 1 r).re = x := congrArg Complex.re he
      have him : (shift j k c φ ψ 1 r).im = (shift j k c φ ψ 1 q).im := by rw [he]
      have hlt' : x < (shift j k c φ ψ 1 q).re := hlt
      by_cases h3 : r.re < c r.im
      · rw [shift_im_of_lt h3, shift_im_of_le hq, ← hy] at him
        have h4 : r.im = y := h.left.strictMono.injective him
        refine Or.inl ⟨r.re, ⟨by rw [mem_row, ← h4]; exact hr, by rw [← h4]; exact h3⟩, ?_⟩
        simp only [← h4]
        exact hre
      · rw [shift_im_of_le (not_lt.1 h3), shift_im_of_le hq] at him
        have h4 : r.im = q.im := h.right.strictMono.injective him
        refine Or.inr ⟨r.re, ⟨by rw [mem_row, ← h4]; exact hr,
          by rw [← h4]; exact not_lt.1 h3, ?_⟩, ?_⟩
        · exact (h.shift_re_lt_shift_re_iff h4 (iff_of_false h3 hqn)).1 (hre ▸ hlt')
        · simp only [← h4]
          exact hre
    · rintro (⟨x, ⟨hx, hlt⟩, rfl⟩ | ⟨x, ⟨hx, hle, hlt⟩, rfl⟩)
      · have h2 : (⟨x, y⟩ : ℂ).re < c (⟨x, y⟩ : ℂ).im := hlt
        have h3 : (shift j k c φ ψ 1 ⟨x, y⟩).im = (shift j k c φ ψ 1 q).im := by
          rw [shift_im_of_lt h2, shift_im_of_le hq, ← hy]
        refine ⟨⟨⟨x, y⟩, hx, Complex.ext rfl h3⟩, ?_⟩
        have h4 := (h.shift_re_lt_iff 1 _).2 h2
        rw [h3] at h4
        exact h4.trans_le hq'
      · have h2 : ¬(⟨x, q.im⟩ : ℂ).re < c (⟨x, q.im⟩ : ℂ).im := not_lt.2 hle
        refine ⟨⟨⟨x, q.im⟩, hx, Complex.ext rfl ?_⟩, ?_⟩
        · rw [shift_im_of_le (not_lt.1 h2), shift_im_of_le hq]
        · exact (h.shift_re_lt_shift_re_iff (z := ⟨x, q.im⟩) (z' := q) rfl
            (iff_of_false h2 hqn)).2 hlt
  have h2 : row T q.im ∩ Iio q.re =
      (row T q.im ∩ Iio (c q.im)) ∪ (row T q.im ∩ Ico (c q.im) q.re) := by
    rw [← inter_union_distrib_left, Iio_union_Ico_eq_Iio hq]
  have f1 : ∀ (y : ℝ) (S : Set ℝ), (row T y ∩ S).Finite := fun y S => (hfin y).inter_of_left S
  have d1 : Disjoint (row T q.im ∩ Iio (c q.im)) (row T q.im ∩ Ico (c q.im) q.re) :=
    disjoint_left.2 fun x hx hx' => absurd hx.2 (not_lt.2 hx'.2.1)
  have d2 : Disjoint ((fun x => (shift j k c φ ψ 1 ⟨x, y⟩).re) '' (row T y ∩ Iio (c y)))
      ((fun x => (shift j k c φ ψ 1 ⟨x, q.im⟩).re) '' (row T q.im ∩ Ico (c q.im) q.re)) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
    have h3 : (⟨x, y⟩ : ℂ).re < c (⟨x, y⟩ : ℂ).im := hx.2
    have h4 : c (⟨x', q.im⟩ : ℂ).im ≤ (⟨x', q.im⟩ : ℂ).re := hx'.2.1
    have h5 := (h.shift_re_lt_iff 1 _).2 h3
    have h6 := fun h7 => not_lt.2 h4 ((h.shift_re_lt_iff 1 _).1 h7)
    rw [shift_im_of_lt h3] at h5
    rw [shift_im_of_le h4] at h6
    refine h6 ?_
    simp only at he h5 ⊢
    rw [he, ← hy]
    exact h5
  rw [rank, rank, h1, h2, ncard_union_eq d2 ((f1 _ _).image _) ((f1 _ _).image _),
    ncard_union_eq d1 (f1 _ _) (f1 _ _), h.ncard_image_shift (Or.inl fun x hx => hx.2),
    h.ncard_image_shift (Or.inr fun x hx => hx.2.1)]
  omega

end IsCut

end ComparisonTheorems.AnnularIsotopy
