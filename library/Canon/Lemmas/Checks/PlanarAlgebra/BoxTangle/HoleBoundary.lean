import Canon.Lemmas.AnnularIsotopy.AnnulusMarks
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.TurnedBox
import Canon.Lemmas.Planar.BoxCircle
import Canon.Lemmas.Planar.NetworkImage

/-!
# The curves of an annular tangle at its hole

The region at the corner of the hole of an annular tangle is positive. So the regions along the
boundary of the hole have alternating signs, and the curves leave the hole at the marked points with
an odd number.

## Main results

* `Checks.BoxTangle.mem_edge_iff`: the signs of the regions.
* `Checks.BoxTangle.eventually_mem_hole_iff`: the curves cross the boundary of the hole.
-/

open Set Filter Topology PlanarAlgebra
open scoped ContDiff

namespace Checks.BoxTangle

/-! ### Curves and regions -/

section Curves

variable {C : CurveSystem} {B P : Set ℂ}

/-- The points of a connected set off the curves and boxes lie in regions of the same sign. -/
theorem mem_iff_of_isPreconnected (hP : C.IsCoherent B P) {S : Set ℂ} (hS : IsPreconnected S)
    (hSB : S ⊆ (C.support ∪ B)ᶜ) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) : x ∈ P ↔ y ∈ P :=
  ⟨fun h => hP.2.1 x h (hS.subset_connectedComponentIn hx hSB hy), fun h =>
    hP.2.1 y h (hS.subset_connectedComponentIn hy hSB hx)⟩

/-- A curve that crosses a horizontal line upwards has a positive region on its left. -/
theorem eventually_mem_horizontal (hP : C.IsCoherent B P) (hB : IsClosed B) {s : Fin C.m ⊕ Fin C.l}
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hne : C.curve s t ∉ range C.endpoint) (hzB : C.curve s t ∉ B)
    (hd : (deriv (C.curve s) t).im ≠ 0) : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (C.curve s t - r ∈ P ↔ 0 < (deriv (C.curve s) t).im) ∧
        (C.curve s t + r ∈ P ↔ (deriv (C.curve s) t).im < 0) := by
  have h1 : ∀ v : ℂ, HasDerivAt (fun r : ℝ => C.curve s t + r * v) v 0 := fun v => by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v).const_add (C.curve s t)
  rcases hd.lt_or_gt with hd | hd
  · filter_upwards [hP.eventually_mem_sdiff hB ht hne hzB (h1 (-1)) (by simp) (by simpa using hd),
      hP.eventually_mem hB ht hne hzB (h1 1) (by simp) (by simpa using hd)] with r h2 h3
    rw [mul_neg, mul_one, ← sub_eq_add_neg] at h2
    rw [mul_one] at h3
    exact ⟨iff_of_false h2.2 hd.not_gt, iff_of_true h3 hd⟩
  · filter_upwards [hP.eventually_mem hB ht hne hzB (h1 (-1)) (by simp) (by simpa using hd),
      hP.eventually_mem_sdiff hB ht hne hzB (h1 1) (by simp) (by simpa using hd)] with r h2 h3
    rw [mul_neg, mul_one, ← sub_eq_add_neg] at h2
    rw [mul_one] at h3
    exact ⟨iff_of_true h2 hd, iff_of_false h3.2 hd.not_gt⟩

end Curves

/-! ### Curves at the boundary of the standard box -/

/-- The sign of a function near a zero at which it increases. -/
theorem eventually_pos_iff {g : ℝ → ℝ} {c t : ℝ} (hg : HasDerivAt g c t) (h0 : g t = 0)
    (hc : 0 < c) : ∀ᶠ u in 𝓝 t, (0 < g u ↔ t < u) ∧ (g u < 0 ↔ u < t) := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hg).eventually (lt_mem_nhds hc)
  filter_upwards [eventually_nhdsWithin_iff.1 h1] with u hu
  rcases lt_trichotomy u t with h | rfl | h
  · have h2 := hu h.ne
    rw [slope_def_field, h0, sub_zero] at h2
    have h3 : g u < 0 := not_le.1 fun h3 =>
      h2.not_ge (div_nonpos_of_nonneg_of_nonpos h3 (sub_neg.2 h).le)
    exact ⟨iff_of_false h3.not_gt h.not_gt, iff_of_true h3 h⟩
  · simp [h0]
  · have h2 := hu h.ne'
    rw [slope_def_field, h0, sub_zero, div_pos_iff_of_pos_right (sub_pos.2 h)] at h2
    exact ⟨iff_of_true h2 h, iff_of_false h2.not_gt h.not_gt⟩

/-- The distance from an edge along a curve. -/
theorem hasDerivAt_edgeHeight {j : ℕ} (i : Fin (2 * j)) {γ : ℝ → ℂ} {d : ℂ} {t : ℝ}
    (h : HasDerivAt γ d t) :
    HasDerivAt (fun u => edgeHeight j i (γ u)) (if (i : ℕ) < j then d.im else -d.im) t := by
  have h1 : HasDerivAt (fun u => (γ u).im) d.im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  unfold edgeHeight
  split_ifs
  exacts [h1.sub_const 1, h1.neg]

/-- The boundary of the open standard box. -/
theorem frontier_interior_standardBox (j : ℕ) :
    frontier (interior (standardBox j)) = frontier (standardBox j) := by
  have hj : (0 : ℝ) < j + 1 := by positivity
  rw [frontier, interior_interior, frontier, (isClosed_standardBox j).closure_eq,
    show standardBox j = Icc 0 ((j : ℝ) + 1) ×ℂ Icc 0 1 from rfl, Complex.interior_reProdIm,
    interior_Icc, interior_Icc, Complex.closure_reProdIm, closure_Ioo hj.ne,
    closure_Ioo zero_ne_one]

/-- A curve that crosses the boundary of the standard box in a marked point. -/
theorem eventually_mem_interior_iff {j : ℕ} {γ : ℝ → ℂ} {d : ℂ} {t : ℝ} (hγ : HasDerivAt γ d t)
    {i : Fin (2 * j)} (hi : γ t = standardBoxMark j i) (hd : d.im ≠ 0) :
    ∀ᶠ u in 𝓝 t, γ u ∈ interior (standardBox j) ↔
      if 0 < d.im ↔ (i : ℕ) < j then u < t else t < u := by
  have h1 := hasDerivAt_edgeHeight i hγ
  have h4 := hγ.continuousAt.eventually (hi ▸ eventually_mem_interior_standardBox i)
  have h5 : edgeHeight j i (γ t) = 0 := by rw [hi, edgeHeight_mark]
  split_ifs with h
  · have h6 : 0 < if (i : ℕ) < j then d.im else -d.im := by
      split_ifs with h'
      · exact h.2 h'
      · exact neg_pos.2 ((not_lt.1 fun h7 => h' (h.1 h7)).lt_of_ne hd)
    filter_upwards [h4, eventually_pos_iff h1 h5 h6] with u h7 h8
    rw [h7, h8.2]
  · have h6 : 0 < -if (i : ℕ) < j then d.im else -d.im := by
      split_ifs with h'
      · exact neg_pos.2 ((not_lt.1 fun h7 => h (iff_of_true h7 h')).lt_of_ne hd)
      · rw [neg_neg]
        exact not_le.1 fun h7 => h (iff_of_false h7.not_gt h')
    filter_upwards [h4, eventually_pos_iff h1.neg (by simp [h5]) h6] with u h7 h8
    rw [h7, ← h8.1]
    simp

/-! ### The hole -/

section Hole

variable {N : PlanarNetwork} {j k : ℕ} {T P : Set ℂ} (hN : N.IsAnnularTangle j k T)
include hN

/-- The boundary of the hole of an annular tangle. -/
theorem mem_range_mark {z : ℂ} (hz : z ∈ frontier (standardBox j)) (hzN : z ∈ N.carrier) :
    z ∈ range (standardBoxMark j) := by
  have h1 := (mem_frontier_standardBox' rfl).1 hz
  have h2 := hN.2.1.subset ⟨mem_frontier_annulus.2 (.inr ⟨h1.1.1, h1.1.2, h1.2⟩), hzN⟩
  rw [ComparisonTheorems.AnnularIsotopy.mem_annulusMarks] at h2
  refine ComparisonTheorems.AnnularIsotopy.mem_range_standardBoxMark.2 (h2.resolve_right fun h3 => ?_)
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  obtain ⟨h4, h5⟩ := h1.1.2
  rcases h3.2 with h | h <;> rw [h] at h4 h5 <;> linarith

/-- The points of a part of the boundary of the hole without marked points lie in regions of the
same sign. -/
theorem mem_iff_of_edge (hP : N.curves.IsCoherent (boxUnion N.size N.chart) P) {I J : Set ℝ}
    (hI : Convex ℝ I) (hJ : Convex ℝ J) (hIJ : ∀ x ∈ I, ∀ y ∈ J, x ∈ Icc 0 ((j : ℝ) + 1) ∧
      y ∈ Icc (0 : ℝ) 1 ∧ (x = 0 ∨ y = 0 ∨ y = 1) ∧ ∀ n : ℕ, 0 < n → x ≠ n) {z w : ℂ}
    (hz : z ∈ I ×ℂ J) (hw : w ∈ I ×ℂ J) : z ∈ P ↔ w ∈ P := by
  have h0 : Convex ℝ (I ×ℂ J) := (hI.linear_preimage Complex.reLm).inter
    (hJ.linear_preimage Complex.imLm)
  refine mem_iff_of_isPreconnected hP h0.isPreconnected (fun z hz h => ?_) hz hw
  obtain ⟨h1, h2, h3, h4⟩ := hIJ z.re hz.1 z.im hz.2
  obtain ⟨⟨i, hi, -, h5⟩, -⟩ := ComparisonTheorems.AnnularIsotopy.mem_range_standardBoxMark.1
    (mem_range_mark hN ((mem_frontier_standardBox' rfl).2 ⟨⟨h1, h2⟩, by tauto⟩) h)
  exact h4 i hi h5

/-- A curve runs through every marked point of the hole. -/
theorem exists_curve_eq {z : ℂ} (hz : z ∈ range (standardBoxMark j)) :
    ∃ s, ∃ t ∈ Icc (0 : ℝ) 1, N.curves.curve s t = z := by
  obtain ⟨s, t, ht, h⟩ := mem_iUnion.1 (hN.2.2.1 (.inl hz)).1
  exact ⟨s, t, ht, h⟩

/-- The regions on both sides of a marked point of the hole. -/
theorem eventually_mem_mark (hP : N.curves.IsCoherent (boxUnion N.size N.chart) P)
    {s : Fin N.curves.m ⊕ Fin N.curves.l} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hst : N.curves.curve s t ∈ range (standardBoxMark j)) : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (N.curves.curve s t - r ∈ P ↔ 0 < (deriv (N.curves.curve s) t).im) ∧
        (N.curves.curve s t + r ∈ P ↔ (deriv (N.curves.curve s) t).im < 0) := by
  have h := hN.2.2.1 (.inl hst)
  exact eventually_mem_horizontal hP (isClosed_boxUnion _ _) ht h.2 (disjoint_left.1 N.interior h)
    (hN.2.2.2.1 s t ht (.inl hst))

/-- **The regions at the boundary of the hole have alternating signs.** -/
theorem mem_edge_iff (hP : N.curves.IsCoherent (boxUnion N.size N.chart) P) (h0 : (0 : ℂ) ∈ P)
    {y : ℝ} (hy : y = 0 ∨ y = 1) (n : ℕ) (hn : n ≤ j) {x : ℝ} (hx : x ∈ Ioo (n : ℝ) (n + 1)) :
    (⟨x, y⟩ : ℂ) ∈ P ↔ Even n := by
  have hy' : y ∈ Icc (0 : ℝ) 1 := by rcases hy with rfl | rfl <;> simp
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  induction n generalizing x with
  | zero =>
    rw [Nat.cast_zero, zero_add] at hx
    have h1 : (0 : ℂ) ∈ P ↔ (⟨0, y⟩ : ℂ) ∈ P :=
      mem_iff_of_edge hN hP (convex_singleton (0 : ℝ)) (convex_Icc (0 : ℝ) 1) (by
        rintro x rfl y hy
        exact ⟨⟨le_rfl, by linarith⟩, hy, .inl rfl, fun n hn => by exact_mod_cast hn.ne⟩)
        ⟨rfl, left_mem_Icc.2 zero_le_one⟩ ⟨rfl, hy'⟩
    have h2 : (⟨0, y⟩ : ℂ) ∈ P ↔ (⟨x, y⟩ : ℂ) ∈ P :=
      mem_iff_of_edge hN hP (convex_Ico (0 : ℝ) 1) (convex_singleton y) (by
        rintro x hx _ rfl
        refine ⟨⟨hx.1, by linarith [hx.2]⟩, hy', .inr hy, fun n hn h => ?_⟩
        have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith [hx.2]) ⟨left_mem_Ico.2 one_pos, rfl⟩ ⟨Ioo_subset_Ico_self hx, rfl⟩
    exact iff_of_true (h2.1 (h1.1 h0)) Even.zero
  | succ n ih =>
    rw [Nat.cast_add_one] at hx
    have hnj : (n : ℝ) + 1 ≤ j := by exact_mod_cast hn
    have h1 : (⟨(n : ℝ) + 1, y⟩ : ℂ) ∈ range (standardBoxMark j) :=
      ComparisonTheorems.AnnularIsotopy.mem_range_standardBoxMark.2
        ⟨⟨n + 1, by omega, hn, (Nat.cast_add_one n).symm⟩, hy⟩
    obtain ⟨s, t, ht, hst⟩ := exists_curve_eq hN h1
    have hd := hN.2.2.2.1 s t ht (.inl (hst ▸ h1))
    obtain ⟨r, ⟨h2, h3⟩, hr⟩ := ((eventually_mem_mark hN hP ht (hst ▸ h1)).and
      (Ioo_mem_nhdsGT one_pos)).exists
    rw [hst] at h2 h3
    have h4 : (⟨(n : ℝ) + 1, y⟩ - r : ℂ) = ⟨n + 1 - r, y⟩ := by apply Complex.ext <;> simp
    have h5 : (⟨(n : ℝ) + 1, y⟩ + r : ℂ) = ⟨n + 1 + r, y⟩ := by apply Complex.ext <;> simp
    have h6 : (⟨n + 1 - r, y⟩ : ℂ) ∈ P ↔ Even n :=
      ih (by omega) ⟨by linarith [hr.2], by linarith [hr.1]⟩
    rw [h4, h6] at h2
    rw [h5] at h3
    rw [Nat.even_add_one, h2, not_lt, hd.le_iff_lt, ← h3]
    refine mem_iff_of_edge hN hP (convex_Ioo ((n : ℝ) + 1) (n + 1 + 1)) (convex_singleton y) ?_
      ⟨hx, rfl⟩ ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, rfl⟩
    rintro x hx _ rfl
    refine ⟨⟨by linarith [hx.1, n.cast_nonneg (α := ℝ)], by linarith [hx.2]⟩, hy', .inr hy,
      fun m _ h => ?_⟩
    rw [h] at hx
    have h6 : n + 1 < m := by exact_mod_cast hx.1
    have h7 : m < n + 1 + 1 := by exact_mod_cast hx.2
    omega

/-- **The curves leave the hole at the marked points with an odd number.** -/
theorem im_deriv_pos_iff (hP : N.curves.IsCoherent (boxUnion N.size N.chart) P) (h0 : (0 : ℂ) ∈ P)
    {s : Fin N.curves.m ⊕ Fin N.curves.l} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {i : Fin (2 * j)}
    (hst : N.curves.curve s t = standardBoxMark j i) :
    0 < (deriv (N.curves.curve s) t).im ↔ ((i : ℕ) < j ↔ Even (i : ℕ)) := by
  have h1 : ∀ n < j, ∀ y : ℝ, y = 0 ∨ y = 1 → N.curves.curve s t = ⟨n + 1, y⟩ →
      (0 < (deriv (N.curves.curve s) t).im ↔ Even n) := fun n hn y hy h => by
    obtain ⟨r, ⟨h2, -⟩, hr⟩ := ((eventually_mem_mark hN hP ht ⟨i, hst.symm⟩).and
      (Ioo_mem_nhdsGT one_pos)).exists
    have h3 : (⟨(n : ℝ) + 1, y⟩ - r : ℂ) = ⟨n + 1 - r, y⟩ := by apply Complex.ext <;> simp
    rw [← h2, h, h3]
    exact mem_edge_iff hN hP h0 hy n hn.le ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hi := i.2
  rw [standardBoxMark] at hst
  split_ifs at hst with h
  · rw [h1 i h 1 (.inr rfl) hst, iff_true_left h]
  · rw [h1 (2 * j - i - 1) (by omega) 0 (.inl rfl) (by
      rw [hst, ← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]), iff_false_left h,
      Nat.even_iff, Nat.even_iff]
    omega

/-- The curves cross the boundary of the hole. -/
theorem eventually_mem_hole_iff (hP : N.curves.IsCoherent (boxUnion N.size N.chart) P)
    (h0 : (0 : ℂ) ∈ P) {s : Fin N.curves.m ⊕ Fin N.curves.l} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {i : Fin (2 * j)} (hst : N.curves.curve s t = standardBoxMark j i) :
    ∀ᶠ u in 𝓝 t, N.curves.curve s u ∈ interior (standardBox j) ↔
      if Even (i : ℕ) then u < t else t < u := by
  have h1 := eventually_mem_interior_iff ((N.curves.smooth s).differentiable (by simp) t).hasDerivAt
    hst (hN.2.2.2.1 s t ht (.inl ⟨i, hst.symm⟩))
  have h2 : (((i : ℕ) < j ↔ Even (i : ℕ)) ↔ (i : ℕ) < j) ↔ Even (i : ℕ) := by tauto
  simpa only [im_deriv_pos_iff hN hP h0 ht hst, h2] using h1

end Hole

end Checks.BoxTangle
