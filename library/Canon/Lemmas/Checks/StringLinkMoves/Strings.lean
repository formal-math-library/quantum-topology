/-
Polygonal strings in the cylinder, with rounded corners.
-/
import Canon.Lemmas.Checks.StringLink.VerticalPosition
import Canon.Lemmas.Checks.StringLinkMoves.SoftCorners
import Canon.Lemmas.LinkHomotopy.Config

/-!
# Polygonal strings with rounded corners

Polygonal lines with given ends and with all other vertices in the open cylinder become smooth
immersed strings when their corners are rounded, provided that no edge turns back on the previous
one.  They form a string link if they are disjoint and without double points.

## Main definitions and results

* `Checks.StringLinkMoves.ArePolygonalStrings`
* `Checks.StringLinkMoves.ArePolygonalStrings.isSmoothStringLink`
-/

open Set Filter AffineMap DiscStringLink LinkHomotopy
open scoped ContDiff Topology

namespace Checks.StringLinkMoves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : ℕ} {ε : ℝ}

/-- The velocity of the line with rounded corners is between those of two edges. -/
theorem exists_deriv_bend {w : ℕ → E} (hε : 0 < ε) (hε' : ε < 1 / 2) (hM : 2 ≤ M) (u : ℝ) :
    ∃ k, k + 2 ≤ M ∧ (k = 0 ∨ k + 1 / 2 ≤ u) ∧ (k + 2 = M ∨ u ≤ k + 3 / 2) ∧ ∃ r ∈ Icc (0 : ℝ) 1,
      deriv (bend ε M w) u = lineMap (w (k + 1) - w k) (w (k + 2) - w (k + 1)) r := by
  obtain ⟨k, hk, h0, h1⟩ := exists_window hM u
  have hd := ((contDiff_bend (w := w) hε hε' hM).differentiable (by simp) u).hasDerivAt
  have hclosed : IsClosed (lineMap (w (k + 1) - w k) (w (k + 2) - w (k + 1)) '' Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image (lineMap_continuous (R := ℝ))).isClosed
  obtain ⟨r, hr, h⟩ := hclosed.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.1 hd) (by
    have hI := Ioo_mem_nhds (show u - (1 / 2 - ε) < u by linarith)
      (show u < u + (1 / 2 - ε) by linarith)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hI, self_mem_nhdsWithin] with x hx hxu
    obtain ⟨r, hr, h⟩ := exists_bend_sub (w := w) (u := x) (u' := u) hε.le hε'.le hk
      (h0.imp_right fun h => by linarith [hx.1]) (h1.imp_right fun h => by linarith [hx.2])
      (h0.imp_right fun h => by linarith) (h1.imp_right fun h => by linarith)
    refine ⟨r, hr, ?_⟩
    rw [slope_def_module, h, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hxu), one_smul])
  exact ⟨k, hk, h0, h1, r, hr, h.symm⟩

/-- A combination of an inner point of the cylinder and two points of the closed cylinder. -/
theorem combo_mem_innerCylinder {x y z : ℂ × ℝ} (hx : x ∈ innerCylinder) (hy : y ∈ cylinder)
    (hz : z ∈ cylinder) {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) :
    a • x + b • y + c • z ∈ innerCylinder := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨hz1, hz2⟩ := hz
  rw [mem_ball_zero_iff] at hx1
  rw [mem_closedBall_zero_iff] at hy1 hz1
  refine ⟨mem_ball_zero_iff.2 ?_, ?_⟩
  · refine (norm_add₃_le (a := a • x.1) (b := b • y.1) (c := c • z.1)).trans_lt ?_
    rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb,
      Real.norm_of_nonneg hc]
    nlinarith [mul_lt_mul_of_pos_left hx1 ha, mul_le_mul_of_nonneg_left hy1 hb,
      mul_le_mul_of_nonneg_left hz1 hc]
  · show a * x.2 + b * y.2 + c * z.2 ∈ Ioo (0 : ℝ) 1
    constructor
    · nlinarith [mul_pos ha hx2.1, mul_nonneg hb hy2.1, mul_nonneg hc hz2.1]
    · nlinarith [mul_lt_mul_of_pos_left hx2.2 ha, mul_le_mul_of_nonneg_left hy2.2 hb,
        mul_le_mul_of_nonneg_left hz2.2 hc]

variable {n : ℕ} {q : Fin n → ℂ} {w : Fin n → ℕ → ℂ × ℝ}

/-- The lines through the points `w i 0, …, w i M` are strings of the cylinder over the points
`q i`: they have the right ends, their other vertices are inner points of the cylinder, and no edge
turns back on the previous one. -/
structure ArePolygonalStrings (q : Fin n → ℂ) (M : ℕ) (w : Fin n → ℕ → ℂ × ℝ) : Prop where
  bottom : ∀ i, w i 0 = (q i, 0)
  top : ∀ i, w i M = (q i, 1)
  inner : ∀ i k, 0 < k → k < M → w i k ∈ innerCylinder
  turn : ∀ i k, k + 2 ≤ M → ∀ r ∈ Icc (0 : ℝ) 1,
    lineMap (w i (k + 1) - w i k) (w i (k + 2) - w i (k + 1)) r ≠ 0

/-- The strings with rounded corners, run through in unit time. -/
noncomputable def strings (ε : ℝ) (M : ℕ) (w : Fin n → ℕ → ℂ × ℝ) (i : Fin n) (s : ℝ) : ℂ × ℝ :=
  bend ε M (w i) (M * s)

namespace ArePolygonalStrings

/-- Rounding the corners keeps the ends. -/
theorem ends (h : ArePolygonalStrings q M w) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2) (hM : 2 ≤ M)
    (i : Fin n) : strings ε M w i 0 = (q i, 0) ∧ strings ε M w i 1 = (q i, 1) := by
  constructor
  · have := bend_edge (w := w i) (k := 0) (r := 0) hε hε' hM (by omega) (Or.inl rfl)
      (Or.inr (by linarith))
    rw [lineMap_apply_zero, h.bottom] at this
    rw [strings, ← this]
    simp
  · have := bend_edge (w := w i) (k := M - 1) (r := 1) hε hε' hM (by omega) (Or.inr (by linarith))
      (Or.inl (by omega))
    rw [lineMap_apply_one, show M - 1 + 1 = M by omega, h.top] at this
    rw [strings, ← this, Nat.cast_sub (by omega)]
    simp

/-- The strings stay in the open cylinder. -/
theorem mem_innerCylinder (h : ArePolygonalStrings q M w) (hq : ∀ i, q i ∈ openDisc) (hε : 0 ≤ ε)
    (hε' : ε ≤ 1 / 4) (hM : 2 ≤ M) (i : Fin n) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    strings ε M w i s ∈ innerCylinder := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hcyl : ∀ k, k ≤ M → w i k ∈ cylinder := fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · rw [h.bottom]
      exact ⟨Metric.ball_subset_closedBall (hq i), by simp⟩
    rcases hk.eq_or_lt with rfl | h1
    · rw [h.top]
      exact ⟨Metric.ball_subset_closedBall (hq i), by simp⟩
    · exact innerCylinder_subset (h.inner i k h0 h1)
  obtain ⟨k, hk, h0, h1⟩ := exists_window hM (M * s)
  have hu0 : (k : ℝ) < M * s := by
    rcases h0 with rfl | h0
    · simpa using mul_pos hM0 hs.1
    · linarith
  have hu1 : M * s < k + 2 := by
    rcases h1 with h1 | h1
    · have : (k : ℝ) + 2 = M := by exact_mod_cast h1
      nlinarith [hs.2]
    · linarith
  rw [strings, bend_eq_corner hε (by linarith) hk (h0.imp_right fun h => by linarith)
    (h1.imp_right fun h => by linarith), corner]
  obtain ⟨x, hx⟩ : ∃ x, M * s - (k + 1) = x := ⟨_, rfl⟩
  rw [hx]
  -- the weights of the three vertices
  have hw : 0 ≤ soft ε x ∧ x ≤ soft ε x ∧ 0 < 1 + x - 2 * soft ε x := by
    rcases le_total x (-ε) with h2 | h2
    · rw [soft_of_le hε h2]
      exact ⟨le_rfl, by linarith, by linarith⟩
    rcases le_total ε x with h3 | h3
    · rw [soft_of_ge hε h3]
      exact ⟨by linarith, le_rfl, by linarith⟩
    · obtain ⟨r, hr, h4⟩ := exists_soft_sub hε x (-ε)
      obtain ⟨r', hr', h5⟩ := exists_soft_sub hε ε x
      rw [soft_of_le hε le_rfl] at h4
      rw [soft_of_ge hε le_rfl] at h5
      have h6 : 0 ≤ x - -ε := by linarith
      have h7 : 0 ≤ ε - x := by linarith
      have h8 := mul_nonneg hr.1 h6
      have h9 := mul_le_of_le_one_left h6 hr.2
      have h10 := mul_le_of_le_one_left h7 hr'.2
      have h11 := mul_nonneg hr'.1 h7
      refine ⟨by linarith, by linarith, ?_⟩
      rcases le_total x 0 with h12 | h12
      · linarith
      · linarith
  have := combo_mem_innerCylinder (h.inner i (k + 1) (by omega) (by omega)) (hcyl k (by omega))
    (hcyl (k + 2) (by omega)) hw.2.2 (sub_nonneg.2 hw.2.1) hw.1 (by ring)
  convert this using 1
  module

/-- The strings are smooth and immersed. -/
theorem smooth (h : ArePolygonalStrings q M w) (hε : 0 < ε) (hε' : ε < 1 / 2) (hM : 2 ≤ M)
    (i : Fin n) : ContDiff ℝ ∞ (strings ε M w i) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, derivWithin (strings ε M w i) (Icc 0 1) s ≠ 0 := by
  have hc : ContDiff ℝ ∞ (strings ε M w i) := (contDiff_bend hε hε' hM).comp (by fun_prop)
  refine ⟨hc, fun s hs => ?_⟩
  rw [VerticalPosition.derivWithin_eq hc hs]
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have := deriv_comp_mul_left (M : ℝ) (bend ε M (w i)) s
  change deriv (fun x => bend ε M (w i) (M * x)) s ≠ 0
  obtain ⟨k, hk, -, -, r, hr, hd⟩ := exists_deriv_bend (w := w i) hε hε' hM (M * s)
  rw [this, hd]
  exact smul_ne_zero hM0 (h.turn i k hk r hr)

/-- Disjoint strings without double points form a string link. -/
theorem isSmoothStringLink (h : ArePolygonalStrings q M w) (hq : ∀ i, q i ∈ openDisc) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 4) (hM : 2 ≤ M) (hinj : ∀ i j, ∀ u ∈ Icc (0 : ℝ) M, ∀ u' ∈ Icc (0 : ℝ) M,
      bend ε M (w i) u = bend ε M (w j) u' → i = j ∧ u = u') :
    IsSmoothStringLink q (strings ε M w) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  refine ⟨fun i => (h.smooth hε (by linarith) hM i).1.contDiffOn,
    fun i => (h.smooth hε (by linarith) hM i).2, h.ends hε.le (by linarith) hM,
    fun i s hs => h.mem_innerCylinder hq hε.le hε' hM i hs, fun i j s hs s' hs' he => ?_⟩
  obtain ⟨h1, h2⟩ := hinj i j (M * s) ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩ (M * s')
    ⟨by nlinarith [hs'.1], by nlinarith [hs'.2]⟩ he
  exact ⟨h1, mul_left_cancel₀ hM0.ne' h2⟩

end ArePolygonalStrings

end Checks.StringLinkMoves
