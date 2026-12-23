import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Drawing
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Nearby
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Pieces

/-!
# Drawings whose ends leave in the directions of marked points

The drawing of a shaded tangle ends in vertical lines above the height `1 / 2`. To put it in place
of a vertex of another drawing, these lines are bent into the rays to the marked points of a disc.

* `spread`: the drawing with its ends bent, above the height `3 / 4`;
* `mem_spread_iff_mem`: below that height nothing is changed;
* `mem_spread_iff_mem_cone`: outside a disc there are only the rays;
* `isRegularAt_spread`: the new part has no minimum, no maximum and no vertex.
-/

open Set Filter Topology ShadedPlanar FurtherNotions FurtherNotions.PlanarIsotopy
open scoped ContDiff

noncomputable section

namespace Checks.ShadedTangle

variable {n i j : ℕ} {a z : ℂ} {y : ℝ}

/-- The rays to the marked points of a disc are steep. -/
theorem abs_slope_le (h : j < n) : |PlanarIsotopy.slope n j| ≤ 1 := by
  obtain ⟨h0, h1⟩ := mark_mem h
  have hpi := Real.pi_pos
  rw [PlanarIsotopy.slope, markDir_eq, abs_div, abs_of_pos (dir_im_pos h0 h1),
    div_le_one (dir_im_pos h0 h1), dir_re, dir_im, abs_le, neg_le, ← Real.cos_pi_sub,
    ← Real.cos_pi_div_two_sub, ← Real.cos_abs (Real.pi / 2 - _)]
  set s := ((j : ℝ) + 1) / (n + 1)
  constructor
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by nlinarith)
      (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by nlinarith)
      (abs_le.2 ⟨by nlinarith, by nlinarith⟩)

/-- The slopes of the rays to the marked points increase from left to right. -/
theorem slope_lt_slope (hij : i < j) (hj : j < n) :
    PlanarIsotopy.slope n i < PlanarIsotopy.slope n j := by
  rw [PlanarIsotopy.slope, PlanarIsotopy.slope, markDir_eq, markDir_eq]
  refine dir_slope_lt (mark_mem (hij.trans hj)).1 ?_ (mark_mem hj).2
  gcongr

/-- The place of the string number `j` of a tangle at its outer disc. -/
def endAt (n j : ℕ) : ℝ :=
  ((j : ℝ) + 1) / (n + 1) - 1 / 2

/-- The places of the strings at the outer disc increase from left to right. -/
theorem endAt_lt_endAt (hij : i < j) : endAt n i < endAt n j := by
  unfold endAt
  gcongr

/-- The places of the strings at the outer disc lie in the open interval from `-1 / 2` to
`1 / 2`. -/
theorem abs_endAt_lt (hj : j < n) : |endAt n j| < 1 / 2 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h : ((j : ℝ) + 1) < n + 1 := by
    have : (j : ℝ) < n := by exact_mod_cast hj
    linarith
  have h1 : 0 < ((j : ℝ) + 1) / (n + 1) := by positivity
  have h2 : ((j : ℝ) + 1) / (n + 1) < 1 := (div_lt_one hn).2 h
  exact abs_lt.2 ⟨by unfold endAt; linarith, by unfold endAt; linarith⟩

/-- A string that goes up vertically and bends, between the heights `3 / 4` and `1`, into the ray to
a marked point. -/
def strand (n j : ℕ) (y : ℝ) : ℝ :=
  endAt n j + Real.smoothTransition (4 * y - 3) * (PlanarIsotopy.slope n j * y - endAt n j)

/-- The strings are smooth. -/
theorem contDiff_strand (n j : ℕ) : ContDiff ℝ ∞ (strand n j) := by
  have h : ContDiff ℝ ∞ fun y : ℝ => Real.smoothTransition (4 * y - 3) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  unfold strand
  fun_prop

/-- Up to the height `3 / 4` a string is vertical. -/
theorem strand_of_le (h : y ≤ 3 / 4) : strand n j y = endAt n j := by
  rw [strand, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

/-- From the height `1` on a string is the ray to its marked point. -/
theorem strand_of_ge (h : 1 ≤ y) : strand n j y = PlanarIsotopy.slope n j * y := by
  rw [strand, Real.smoothTransition.one_of_one_le (by linarith), one_mul, add_sub_cancel]

/-- Above the height `0` the strings keep their order from left to right. -/
theorem strand_lt_strand (hij : i < j) (hj : j < n) (hy : 0 < y) :
    strand n i y < strand n j y := by
  have h1 := slope_lt_slope hij hj
  have h2 := endAt_lt_endAt (n := n) hij
  have h3 := Real.smoothTransition.nonneg (4 * y - 3)
  have h4 := Real.smoothTransition.le_one (4 * y - 3)
  unfold strand
  set t := Real.smoothTransition (4 * y - 3)
  have h5 := mul_lt_mul_of_pos_right h1 hy
  rcases h3.eq_or_lt with h | h
  · rw [← h]
    linarith
  · nlinarith [mul_lt_mul_of_pos_left h5 h, mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h2.le)]

/-- Between the heights `0` and `1` the real part of a string is at most `1` in absolute value. -/
theorem abs_strand_le (hj : j < n) (h0 : 0 ≤ y) (h1 : y ≤ 1) : |strand n j y| ≤ 1 := by
  have h2 := abs_endAt_lt hj
  have h3 : |PlanarIsotopy.slope n j * y| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_one₀ (abs_slope_le hj) h0 h1
  have h4 := Real.smoothTransition.nonneg (4 * y - 3)
  have h5 := Real.smoothTransition.le_one (4 * y - 3)
  unfold strand
  set t := Real.smoothTransition (4 * y - 3)
  rw [abs_le] at h3 ⊢
  rw [abs_lt] at h2
  constructor <;> nlinarith

/-- The strings together. -/
def strands (n : ℕ) : Set ℂ :=
  {a | ∃ j ∈ Iio n, a.re = strand n j a.im}

/-- The set `K` up to the height `1 / 2`, its ends being bent into rays above it. -/
def spread (n : ℕ) (K : Set ℂ) : Set ℂ :=
  stack (1 / 2) K (strands n)

variable {ι : Type} {X : ι → Colour} {u : ι → ℂ} {w : List (Slice ι)} {K : Set ℂ}
  (hK : IsDrawing X u (-1 / 2) (1 / 2) (1 / 2) ∅ w (ends n) K)
include hK

/-- The drawing with bent ends is closed. -/
theorem isClosed_spread : IsClosed (spread n K) :=
  isClosed_stack hK.isClosed
    (isClosed_graphs (finite_Iio n) fun j _ => (contDiff_strand n j).continuous)

/-- Between the heights `1 / 2` and `3 / 4` the drawing consists of the strings. -/
theorem mem_iff_mem_strands (h : 1 / 2 ≤ a.im) (h' : a.im ≤ 3 / 4) : a ∈ K ↔ a ∈ strands n := by
  rw [hK.above a h]
  exact ⟨fun ⟨j, hj, h1⟩ => ⟨j, hj, h1.trans (strand_of_le h').symm⟩,
    fun ⟨j, hj, h1⟩ => ⟨j, hj, h1.trans (strand_of_le h')⟩⟩

/-- Below the height `3 / 4` nothing is changed. -/
theorem mem_spread_iff_mem (h : a.im ≤ 3 / 4) : a ∈ spread n K ↔ a ∈ K := by
  rcases le_total a.im (1 / 2) with h1 | h1
  · refine ⟨fun h2 => h2.elim And.right fun h2 => ?_, fun h2 => Or.inl ⟨h1, h2⟩⟩
    exact (mem_iff_mem_strands hK h2.1 h).2 h2.2
  · refine ⟨fun h2 => h2.elim And.right fun h2 => ?_, fun h2 => Or.inr ⟨h1, ?_⟩⟩
    exacts [(mem_iff_mem_strands hK h1 h).2 h2.2, (mem_iff_mem_strands hK h1 h).1 h2]

/-- Above the height `1 / 2` there are only the strings. -/
theorem mem_spread_iff_mem_strands (h : 1 / 2 ≤ a.im) : a ∈ spread n K ↔ a ∈ strands n := by
  refine ⟨fun h2 => h2.elim (fun h2 => ?_) And.right, fun h2 => Or.inr ⟨h, h2⟩⟩
  exact (mem_iff_mem_strands hK h (h2.1.trans (by norm_num))).1 h2.2

omit hK in
/-- A point above the height `0` lies on a ray exactly when its real part is its height times the
slope of the ray to a marked point. -/
theorem mem_cone_iff (h : 0 < a.im) :
    a ∈ cone n ↔ ∃ j < n, a.re = PlanarIsotopy.slope n j * a.im := by
  have h1 := sub_mem_cone_iff (n := n) (w := a) (z := 0) (by simpa using h.ne')
  rw [sub_zero] at h1
  rw [h1]
  simp only [Complex.zero_im, Complex.zero_re, zero_add, sub_zero, h, true_and,
    PlanarIsotopy.slope, mul_comm]

omit hK in
/-- The rays stay near the vertical line. -/
theorem abs_re_le_of_mem_cone (h : a ∈ cone n) : |a.re| ≤ a.im := by
  rcases h with rfl | ⟨j, hj, t, ht, rfl⟩
  · simp
  · have h1 := abs_slope_le hj
    rw [PlanarIsotopy.slope, abs_div, abs_of_pos (markDir_im_pos hj),
      div_le_one (markDir_im_pos hj)] at h1
    rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left h1 ht

/-- Outside a disc there are only the rays. -/
theorem mem_spread_iff_mem_cone (h : 2 ≤ ‖a‖) : a ∈ spread n K ↔ a ∈ cone n := by
  have key : 1 < a.im → (a ∈ spread n K ↔ a ∈ cone n) := fun h1 => by
    rw [mem_spread_iff_mem_strands hK (by linarith), mem_cone_iff (by linarith)]
    exact exists_congr fun j => and_congr_right fun _ => by rw [strand_of_ge h1.le]
  have hn : ¬(|a.re| ≤ 1 ∧ |a.im| ≤ 1) := fun h1 => by
    have h2 := Complex.sq_norm a
    rw [Complex.normSq_apply, ← sq, ← sq] at h2
    nlinarith [(sq_le_one_iff_abs_le_one a.re).2 h1.1, (sq_le_one_iff_abs_le_one a.im).2 h1.2]
  by_cases h1 : 1 < a.im
  · exact key h1
  · rw [not_lt] at h1
    refine iff_of_false (fun h2 => ?_) fun h2 => ?_
    · rcases le_total a.im (1 / 2) with h3 | h3
      · have h4 := (mem_spread_iff_mem hK (by linarith)).1 h2
        have h5 := hK.abs_re_lt a h4
        have h6 : -1 / 2 < a.im := by
          by_contra! h6
          exact (hK.below a h6).1 h4
        exact hn ⟨by linarith, abs_le.2 ⟨by linarith, h1⟩⟩
      · obtain ⟨j, hj, h4⟩ := (mem_spread_iff_mem_strands hK h3).1 h2
        have h5 := abs_strand_le hj (by linarith) h1
        exact hn ⟨h4 ▸ h5, abs_le.2 ⟨by linarith, h1⟩⟩
    · have h3 := abs_re_le_of_mem_cone h2
      exact hn ⟨h3.trans h1, abs_le.2 ⟨by linarith [abs_nonneg a.re], h1⟩⟩

/-- The points of the drawing with bent ends above the height `1 / 2` are regular. -/
theorem isRegularAt_spread (ha : a ∈ spread n K) (h : 1 / 2 < a.im) :
    IsRegularAt (spread n K) a := by
  obtain ⟨j, hj, h1⟩ := (mem_spread_iff_mem_strands hK h.le).1 ha
  refine isRegularAt_of_graphs (finite_Iio n) (fun j _ => contDiff_strand n j) ?_ hj h1 ?_
  · filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds h)] with b hb
    exact mem_spread_iff_mem_strands hK hb.le
  · intro i hi hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h2 | h2
    · exact (strand_lt_strand h2 hj (by linarith)).ne hij
    · exact (strand_lt_strand h2 hi (by linarith)).ne' hij

end Checks.ShadedTangle

end
