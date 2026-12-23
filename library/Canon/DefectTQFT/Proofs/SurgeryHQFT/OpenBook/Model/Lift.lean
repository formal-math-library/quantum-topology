/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Model.Gauge

/-!
# Straight triangles in the page with moved holes

A triangle of the straight model goes into the disc without discs about the centres by opening the
slits, towards the side on which the triangle lies, and straightening the hexagon.  Two points have
the same image exactly when they have the same weights at the vertices and, on a slit, the same
side; so the identifications do not depend on the centres.  Neither do the places of the points of
the rim, or the places of the points of a slit relative to its centre.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Model.Triangulates`: triangles valid at given centres.
* `DefectTQFT.SurgeryHQFT.OpenBook.Model.lift`: their maps into the holed disc.
* `DefectTQFT.SurgeryHQFT.OpenBook.Model.IsBound`: the points of the boundary, by weights.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Model.lift_eq_iff`: the identifications.
* `DefectTQFT.SurgeryHQFT.OpenBook.Model.exists_lift_eq`: the holed disc is covered.
* `DefectTQFT.SurgeryHQFT.OpenBook.Model.continuous_lift`: continuity in the centres as well.
* `DefectTQFT.SurgeryHQFT.OpenBook.Model.Triangulates.isBound_iff`: the boundary.
-/

open Set

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Model

variable {n N : ℕ}

/-- The disc of the page without the open discs about the centres `c`. -/
def holed (c : Fin n → ℂ) : Set ℂ :=
  {z | ‖z + 9‖ ≤ (n : ℝ) + 9 ∧ ∀ k, 1 / 20 ≤ ‖z - c k‖}

/-- Triangles that triangulate the straight model at the centres `c`, each slit an edge. -/
structure Triangulates (c : Fin n → ℂ) (tri : Fin N → Fin 3 → Vertex n) : Prop where
  /-- The centres are allowed. -/
  isCentres : IsCentres c
  /-- The triangles are positive. -/
  area_pos : ∀ i, 0 < area (position c) tri i
  /-- The edges add up to the rim. -/
  chain : ∀ f : Vertex n → Vertex n → ℤ, (∀ u v, f v u = -f u v) →
    ∑ i, (f (tri i 0) (tri i 1) + f (tri i 1) (tri i 2) + f (tri i 2) (tri i 0)) =
      ((rimEdges n).map fun e => f e.1 e.2).sum
  /-- Each slit is an edge. -/
  slit : ∀ k, ∃ i l, tri i (l + 1) = .leftEnd k ∧ tri i (l + 2) = .rightEnd k

/-- Whether a triangle has a slit as an edge with itself above. -/
def side (tri : Fin N → Fin 3 → Vertex n) (i : Fin N) (k : Fin n) : Bool :=
  decide (∃ l : Fin 3, tri i (l + 1) = .leftEnd k ∧ tri i (l + 2) = .rightEnd k)

/-- A point of a triangle is on the segment between two vertices. -/
def OnEdge (tri : Fin N → Fin 3 → Vertex n) (i : Fin N) (q : stdSimplex ℝ (Fin 3))
    (u v : Vertex n) : Prop :=
  weight tri i q u + weight tri i q v = 1

/-- A point of a triangle is inside a slit. -/
def OnSlit (tri : Fin N → Fin 3 → Vertex n) (i : Fin N) (q : stdSimplex ℝ (Fin 3))
    (k : Fin n) : Prop :=
  OnEdge tri i q (.leftEnd k) (.rightEnd k) ∧ weight tri i q (.leftEnd k) ≠ 0 ∧
    weight tri i q (.rightEnd k) ≠ 0

/-- A point of a triangle is on the rim or on a slit. -/
def IsBound (tri : Fin N → Fin 3 → Vertex n) (i : Fin N) (q : stdSimplex ℝ (Fin 3)) : Prop :=
  (∃ e ∈ rimEdges n, OnEdge tri i q e.1 e.2) ∨
    ∃ k, OnEdge tri i q (.leftEnd k) (.rightEnd k)

/-- The image of a point of a triangle in the holed disc. -/
def lift (c : Fin n → ℂ) (tri : Fin N → Fin 3 → Vertex n) (i : Fin N)
    (q : stdSimplex ℝ (Fin 3)) : ℂ :=
  straighten n (push c (side tri i) (point (position c) tri i q))

variable {tri : Fin N → Fin 3 → Vertex n}

theorem weight_nonneg (i : Fin N) (q : stdSimplex ℝ (Fin 3)) (v : Vertex n) :
    0 ≤ weight tri i q v :=
  Finset.sum_nonneg fun l _ => by split <;> [exact q.2.1 l; exact le_rfl]

theorem exists_corner {i : Fin N} {q : stdSimplex ℝ (Fin 3)} {v : Vertex n}
    (h : weight tri i q v ≠ 0) : ∃ l, tri i l = v ∧ q l ≠ 0 := by
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [ite_ne_right_iff] at hl
  exact ⟨l, hl⟩

/-- The weights on a finite set with all corners add up to one and give the point. -/
theorem sum_weight (p : Vertex n → ℂ) (i : Fin N) (q : stdSimplex ℝ (Fin 3))
    {s : Finset (Vertex n)} (hs : ∀ l, q l ≠ 0 → tri i l ∈ s) :
    ∑ v ∈ s, weight tri i q v = 1 ∧ ∑ v ∈ s, weight tri i q v • p v = point p tri i q := by
  simp only [weight, Finset.sum_smul, ite_smul, zero_smul]
  constructor <;> rw [Finset.sum_comm]
  · refine (Finset.sum_congr rfl fun l _ => ?_).trans q.2.2
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact (not_not.1 fun hq => h (hs l hq)).symm
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [not_not.1 fun hq => h (hs l hq), zero_smul]

theorem point_eq_of_weight_eq (p : Vertex n → ℂ) {i j : Fin N}
    {q q' : stdSimplex ℝ (Fin 3)} (h : weight tri i q = weight tri j q') :
    point p tri i q = point p tri j q' := by
  let s := Finset.univ.image (tri i) ∪ Finset.univ.image (tri j)
  rw [← (sum_weight (tri := tri) p i q (s := s) fun l _ => by simp [s]).2,
    ← (sum_weight (tri := tri) p j q' (s := s) fun l _ => by simp [s]).2, h]

/-- The corners of a point on a segment are its ends. -/
theorem OnEdge.corner_eq {i : Fin N} {q : stdSimplex ℝ (Fin 3)} {u v : Vertex n}
    (h : OnEdge tri i q u v) (huv : u ≠ v) {l : Fin 3} (hl : q l ≠ 0) :
    tri i l = u ∨ tri i l = v := by
  by_contra hne
  push Not at hne
  let s := Finset.univ.image (tri i) ∪ {u, v}
  have h1 := (sum_weight (tri := tri) (fun _ => 0) i q (s := s) fun l _ => by simp [s]).1
  have hsub : ({tri i l, u, v} : Finset (Vertex n)) ⊆ s := by
    intro x hx; simp [s] at hx ⊢; tauto
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun x _ _ => weight_nonneg (tri := tri) i q x
  rw [h1, Finset.sum_insert (by simp [hne]), Finset.sum_pair huv, h] at h2
  have hpos : 0 < weight tri i q (tri i l) := by
    refine lt_of_lt_of_le ((q.2.1 l).lt_of_ne hl.symm) ?_
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun m => if tri i m = tri i l then q m else 0)
      (fun m _ => by split <;> [exact q.2.1 m; exact le_rfl]) (Finset.mem_univ l))
    rw [if_pos rfl]
    exact le_rfl
  linarith

/-- A point on a segment is its affine combination of the ends. -/
theorem OnEdge.point_eq {i : Fin N} {q : stdSimplex ℝ (Fin 3)} {u v : Vertex n}
    (h : OnEdge tri i q u v) (huv : u ≠ v) (p : Vertex n → ℂ) :
    point p tri i q = weight tri i q u • p u + weight tri i q v • p v := by
  rw [← (sum_weight p i q (s := {u, v}) fun l hl => by simpa using h.corner_eq huv hl).2,
    Finset.sum_pair huv]

theorem ne_of_mem_rimEdges {e : Vertex n × Vertex n} (he : e ∈ rimEdges n) : e.1 ≠ e.2 := by
  simp [rimEdges] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The inside of the hexagon is where all the area forms of the rim are positive. -/
theorem hexSize_lt_one_iff (c : Fin n → ℂ) (z : ℂ) :
    hexSize n (z - mid n) < 1 ↔
      ∀ e ∈ rimEdges n, 0 < cross (position c e.1) (position c e.2) z := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := cross_rim c z
  simp only [rimEdges, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, h₁, h₂, h₃, h₄, h₅, h₆, hexSize, max_lt_iff, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  have hH := one_lt_peak n
  have ha := halfWide_pos n
  rw [div_lt_one ha, show |z.im| / peak n + |z.re - mid n| * ((1 - 1 / peak n) / halfWide n) =
    (halfWide n * |z.im| + (peak n - 1) * |z.re - mid n|) / (halfWide n * peak n) by field_simp,
    div_lt_one (by positivity)]
  constructor
  · rintro ⟨g₁, g₂⟩
    have h' : 0 ≤ peak n - 1 := by linarith
    have := mul_le_mul_of_nonneg_left (le_abs_self (z.re - mid n)) h'
    have := mul_le_mul_of_nonneg_left (neg_abs_le (z.re - mid n)) h'
    have := mul_le_mul_of_nonneg_left (le_abs_self z.im) ha.le
    have := mul_le_mul_of_nonneg_left (neg_abs_le z.im) ha.le
    have := abs_lt.1 g₁
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨g₁, g₂, g₃, g₄, g₅, g₆⟩
    refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, ?_⟩
    rcases abs_choice (z.re - mid n) with hx | hx <;> rcases abs_choice z.im with hy | hy <;>
      rw [hx, hy] <;> linarith

theorem side_eq_false_of_back {i : Fin N} (hinj : Function.Injective (tri i)) {k : Fin n}
    {l : Fin 3} (h₁ : tri i (l + 1) = .rightEnd k) (h₂ : tri i (l + 2) = .leftEnd k) :
    side tri i k = false := by
  simp only [side, decide_eq_false_iff_not, not_exists, not_and]
  intro l' e₁ e₂
  have a := hinj (e₁.trans h₂.symm)
  have b := hinj (e₂.trans h₁.symm)
  have : ∀ l l' : Fin 3, l' + 1 = l + 2 → l' + 2 = l + 1 → False := by decide
  exact this l l' a b

/-- On the line of a side of the hexagon there are no vertices but its ends. -/
theorem mem_of_cross_eq_zero {c : Fin n → ℂ} (hc : IsCentres c) {e : Vertex n × Vertex n}
    (he : e ∈ rimEdges n) {v : Vertex n}
    (h0 : cross (position c e.1) (position c e.2) (position c v) = 0) :
    v ∈ ({e.1, e.2} : Finset (Vertex n)) := by
  have hH := one_lt_peak n
  have ha := halfWide_pos n
  have k₁ := mul_pos ha (sub_pos.2 hH)
  have inner : ∀ z : ℂ, -halfWide n < z.re - mid n → z.re - mid n < halfWide n → -1 < z.im →
      z.im < 1 → ∀ e ∈ rimEdges n, 0 < cross (position c e.1) (position c e.2) z := by
    intro z b₁ b₂ b₃ b₄
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := cross_rim c z
    have t₁ := mul_pos (sub_pos.2 hH) (sub_pos.2 b₁)
    have t₂ := mul_pos (sub_pos.2 hH) (sub_pos.2 b₂)
    have t₃ := mul_pos ha (sub_pos.2 b₃)
    have t₄ := mul_pos ha (sub_pos.2 b₄)
    simp only [rimEdges, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, h₁, h₂, h₃, h₄, h₅, h₆]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  cases v with
  | leftEnd k =>
    refine absurd h0 (inner _ ?_ ?_ ?_ ?_ e he).ne' <;>
      simp [position, mid, halfWide, slitDir] <;>
      linarith [(hc.re_mem k).1, (hc.re_mem k).2, (abs_le.1 (hc.abs_im_le k)).1,
        (abs_le.1 (hc.abs_im_le k)).2]
  | rightEnd k =>
    refine absurd h0 (inner _ ?_ ?_ ?_ ?_ e he).ne' <;>
      simp [position, mid, halfWide, slitDir] <;>
      linarith [(hc.re_mem k).1, (hc.re_mem k).2, (abs_le.1 (hc.abs_im_le k)).1,
        (abs_le.1 (hc.abs_im_le k)).2]
  | _ =>
    simp [rimEdges] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [cross, position] at h0 <;>
      first
      | (simp; done)
      | (exfalso; linarith)

namespace Triangulates

variable {c : Fin n → ℂ} (h : Triangulates c tri)
include h

theorem isPositive : IsPositive (position c) tri (hexagon n) (rimEdges n) :=
  isPositive_position h.isCentres h.area_pos h.chain

theorem tri_injective (i : Fin N) : Function.Injective (tri i) := fun a b e => by
  by_contra hne
  have key : ∀ a b : Fin 3, a ≠ b →
      ∃ l : Fin 3, (l + 1 = a ∧ l + 2 = b) ∨ (l + 1 = b ∧ l + 2 = a) := by decide
  obtain ⟨l, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := key a b hne
  · exact h.isPositive.corner_ne i l (by rw [ha, hb, e])
  · exact h.isPositive.corner_ne i l (by rw [ha, hb, e])

omit h in
/-- The area form of a slit is a tenth of the ordinate along it. -/
theorem cross_slit (c : Fin n → ℂ) (k : Fin n) (x : ℂ) :
    cross (position c (.leftEnd k)) (position c (.rightEnd k)) x =
      (frame (c k) x).im / 10 := by
  conv_lhs => rw [← add_slitDir_mul_frame (c k) x]
  simp [cross, position, slitDir]
  ring

omit h in
theorem weight_corner {i : Fin N} (hinj : Function.Injective (tri i))
    (q : stdSimplex ℝ (Fin 3)) (l : Fin 3) : weight tri i q (tri i l) = q l := by
  simp [weight, hinj.eq_iff]

/-- Both sides of a slit are taken, and every point of the segment is reached. -/
theorem exists_slit_point (k : Fin n) (b : Bool) {x : ℝ} (hx : |x| ≤ 1 / 20) :
    ∃ i q, side tri i k = b ∧ weight tri i q (.leftEnd k) = 1 / 2 - 10 * x ∧
      weight tri i q (.rightEnd k) = 1 / 2 + 10 * x ∧
      frame (c k) (point (position c) tri i q) = x := by
  obtain ⟨i₀, l₀, e₁, e₂⟩ := h.slit k
  obtain ⟨i, l, u, v, huv, hside⟩ : ∃ i l, ∃ u v : Vertex n,
      (tri i (l + 1) = u ∧ tri i (l + 2) = v) ∧
      side tri i k = b ∧ (b = true → u = .leftEnd k ∧ v = .rightEnd k) ∧
        (b = false → u = .rightEnd k ∧ v = .leftEnd k) := by
    cases b
    · rcases h.isPositive.exists_twin i₀ l₀ with hr | ⟨i, l, f₁, f₂⟩
      · simp [rimEdges, e₁, e₂] at hr
      · exact ⟨i, l, _, _, ⟨f₁, f₂⟩,
          side_eq_false_of_back (h.tri_injective i) (f₁.trans e₂) (f₂.trans e₁), by simp,
          fun _ => ⟨e₂, e₁⟩⟩
    · exact ⟨i₀, l₀, _, _, ⟨e₁, e₂⟩, decide_eq_true ⟨l₀, e₁, e₂⟩, fun _ => ⟨rfl, rfl⟩, by simp⟩
  have hl : ∀ l : Fin 3, l + 1 ≠ l + 2 := by decide
  obtain ⟨hx₁, hx₂⟩ := abs_le.1 hx
  let s : ℝ := if b then x else -x
  obtain ⟨q, hq⟩ : ∃ q : stdSimplex ℝ (Fin 3), ∀ m, q m =
      if m = l + 1 then 1 / 2 - 10 * s else if m = l + 2 then 1 / 2 + 10 * s else 0 :=
    ⟨⟨fun m => if m = l + 1 then 1 / 2 - 10 * s else if m = l + 2 then 1 / 2 + 10 * s else 0,
      fun m => by
        dsimp only [s]
        split_ifs <;> linarith, by
      rw [Finset.sum_eq_add_of_mem (l + 1) (l + 2) (Finset.mem_univ _) (Finset.mem_univ _) (hl l)
        fun m _ hm => by simp [hm.1, hm.2]]
      simp [(hl l).symm]
      norm_num⟩, fun m => rfl⟩
  have w₁ := weight_corner (h.tri_injective i) q (l + 1)
  have w₂ := weight_corner (h.tri_injective i) q (l + 2)
  rw [hq, if_pos rfl, huv.1] at w₁
  rw [hq, if_neg (hl l).symm, if_pos rfl, huv.2] at w₂
  have hw : weight tri i q (.leftEnd k) = 1 / 2 - 10 * x ∧
      weight tri i q (.rightEnd k) = 1 / 2 + 10 * x := by
    cases b
    · obtain ⟨rfl, rfl⟩ := hside.2.2 rfl
      simp only [s, Bool.false_eq_true, if_false] at w₁ w₂
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨rfl, rfl⟩ := hside.2.1 rfl
      simp only [s, if_true] at w₁ w₂
      exact ⟨w₁, w₂⟩
  refine ⟨i, q, hside.1, hw.1, hw.2, ?_⟩
  rw [OnEdge.point_eq (u := .leftEnd k) (v := .rightEnd k)
    (show _ + _ = 1 by rw [hw.1, hw.2]; ring) (by simp), hw.1, hw.2]
  rw [frame, div_eq_iff slitDir_ne_zero]
  simp [position, Complex.real_smul]
  ring

/-- The points of a slit segment, by weights. -/
theorem onEdge_slit_iff (i : Fin N) (q : stdSimplex ℝ (Fin 3)) (k : Fin n) :
    (OnEdge tri i q (.leftEnd k) (.rightEnd k) ↔
      (frame (c k) (point (position c) tri i q)).im = 0 ∧
        |(frame (c k) (point (position c) tri i q)).re| ≤ 1 / 20) ∧
    (OnSlit tri i q k ↔
      (frame (c k) (point (position c) tri i q)).im = 0 ∧
        |(frame (c k) (point (position c) tri i q)).re| < 1 / 20) := by
  set o := frame (c k) (point (position c) tri i q) with ho
  have back : o.im = 0 → |o.re| ≤ 1 / 20 → weight tri i q (.leftEnd k) = 1 / 2 - 10 * o.re ∧
      weight tri i q (.rightEnd k) = 1 / 2 + 10 * o.re := fun h₀ h₁ => by
    obtain ⟨j, q', -, a, b, e⟩ := h.exists_slit_point k true h₁
    have := h.isPositive.weight_eq (i := i) (j := j) (q := q) (q' := q') (by
      rw [← add_slitDir_mul_frame (c k) (point _ tri i q), ← ho,
        ← add_slitDir_mul_frame (c k) (point _ tri j q'), e,
        show o = (o.re : ℂ) from Complex.ext rfl (by simpa using h₀)]
      simp)
    exact ⟨by rw [this, a], by rw [this, b]⟩
  have forth : OnEdge tri i q (.leftEnd k) (.rightEnd k) →
      o = ((weight tri i q (.rightEnd k) - weight tri i q (.leftEnd k)) / 20 : ℝ) := fun he => by
    rw [ho, he.point_eq (by simp), frame, div_eq_iff slitDir_ne_zero]
    set a := weight tri i q (.leftEnd k)
    set b := weight tri i q (.rightEnd k)
    rw [show b = 1 - a by unfold OnEdge at he; linarith]
    simp [position, Complex.real_smul]
    ring
  have ha := weight_nonneg (tri := tri) i q (.leftEnd k)
  have hb := weight_nonneg (tri := tri) i q (.rightEnd k)
  refine ⟨⟨fun he => ?_, fun he => ?_⟩, ⟨fun he => ?_, fun he => ?_⟩⟩
  · rw [forth he, Complex.ofReal_re, Complex.ofReal_im, abs_le]
    unfold OnEdge at he
    exact ⟨rfl, by linarith, by linarith⟩
  · obtain ⟨e₁, e₂⟩ := back he.1 he.2
    show _ + _ = 1
    rw [e₁, e₂]; ring
  · rw [forth he.1, Complex.ofReal_re, Complex.ofReal_im, abs_lt]
    have he' := he.1
    unfold OnEdge at he'
    have := ha.lt_of_ne he.2.1.symm
    have := hb.lt_of_ne he.2.2.symm
    exact ⟨rfl, by linarith, by linarith⟩
  · obtain ⟨e₁, e₂⟩ := back he.1 he.2.le
    have := abs_lt.1 he.2
    refine ⟨show _ + _ = 1 by rw [e₁, e₂]; ring, ?_, ?_⟩
    · rw [e₁]; exact ne_of_gt (by linarith)
    · rw [e₂]; exact ne_of_gt (by linarith)

omit h in
/-- Near a centre there is only the inside of the hexagon. -/
theorem mem_hexagon_of_near (hc : IsCentres c) {k : Fin n} {z : ℂ} (hz : ‖z - c k‖ ≤ 1 / 10) :
    z ∈ hexagon n ∧ hexSize n (z - mid n) ≠ 1 := by
  have hlt : ‖straighten n z + 9‖ < (n : ℝ) + 9 := by
    rw [straighten_of_near hc hz]
    have h₁ := norm_add_le (z - c k) (c k + 9)
    rw [show z - c k + (c k + 9) = z + 9 by ring] at h₁
    have h₂ := Complex.norm_le_abs_re_add_abs_im (c k + 9)
    have h₃ := hc.re_mem k
    have h₄ := hc.abs_im_le k
    simp only [Complex.add_re, Complex.re_ofNat, Complex.add_im, Complex.im_ofNat, add_zero,
      abs_of_nonneg (show (0 : ℝ) ≤ (c k).re + 9 by linarith)] at h₂
    linarith
  exact ⟨(norm_straighten_add_nine_le_iff n z).1.1 hlt.le,
    fun e => hlt.ne ((norm_straighten_add_nine_le_iff n z).2.2 e)⟩

theorem push_mem_hexagon (b : Fin n → Bool) {z : ℂ} (hz : z ∈ hexagon n) :
    push c b z ∈ hexagon n := by
  by_cases hnear : ∃ k, ‖z - c k‖ < 1 / 10
  · obtain ⟨k, hk⟩ := hnear
    exact (mem_hexagon_of_near h.isCentres (norm_push_sub_lt h.isCentres b hk).le).1
  · push Not at hnear
    rwa [push_of_far b hnear]

theorem lift_mem (i : Fin N) (q : stdSimplex ℝ (Fin 3)) : lift c tri i q ∈ holed c := by
  refine ⟨(norm_straighten_add_nine_le_iff n _).1.2
    (h.push_mem_hexagon _ (h.isPositive.point_mem i q)), fun k => ?_⟩
  unfold lift
  rcases norm_straighten_sub h.isCentres k
    (push c (side tri i) (point (position c) tri i q)) with e | e
  · rw [e]
    exact (norm_push_sub h.isCentres _ _ k).1
  · linarith [e.1]

/-- **The identifications of the triangles**, whatever the centres. -/
theorem lift_eq_iff (i j : Fin N) (q q' : stdSimplex ℝ (Fin 3)) :
    lift c tri i q = lift c tri j q' ↔ weight tri i q = weight tri j q' ∧
      ∀ k, OnSlit tri i q k → side tri i k = side tri j k := by
  rw [lift, lift, (straighten_injective n).eq_iff, push_eq_push_iff h.isCentres]
  constructor
  · exact fun ⟨e, hs⟩ => ⟨h.isPositive.weight_eq e, fun k hk =>
      hs k ((h.onEdge_slit_iff i q k).2.1 hk).1 ((h.onEdge_slit_iff i q k).2.1 hk).2⟩
  · exact fun ⟨e, hs⟩ => ⟨point_eq_of_weight_eq _ e, fun k h₀ h₁ =>
      hs k ((h.onEdge_slit_iff i q k).2.2 ⟨h₀, h₁⟩)⟩

/-- **The triangles cover the holed disc.** -/
theorem exists_lift_eq {w : ℂ} (hw : w ∈ holed c) : ∃ i q, lift c tri i q = w := by
  set w' := flatten n w with hw'
  have hsw : straighten n w' = w := straighten_flatten n w
  have hhex : w' ∈ hexagon n := (norm_straighten_add_nine_le_iff n w').1.1 (hsw.symm ▸ hw.1)
  have hhole : ∀ k, 1 / 20 ≤ ‖w' - c k‖ := fun k => by
    rcases norm_straighten_sub h.isCentres k w' with e | e
    · rw [show w' = w from e.symm.trans hsw]
      exact hw.2 k
    · linarith [e.2]
  set z := collapse c w'
  have hz : z ∈ hexagon n := by
    by_cases hnear : ∃ k, ‖w' - c k‖ < 1 / 10
    · obtain ⟨k, hk⟩ := hnear
      exact (mem_hexagon_of_near h.isCentres (norm_collapse_sub_lt h.isCentres hk).le).1
    · push Not at hnear
      rwa [show z = w' from collapse_of_far hnear]
  obtain ⟨i, q, e, hb⟩ : ∃ i q, point (position c) tri i q = z ∧
      ∀ k, (frame (c k) z).im = 0 → |(frame (c k) z).re| < 1 / 20 →
        (side tri i k = true ↔ 0 ≤ (frame (c k) w').im) := by
    by_cases hs : ∃ k, (frame (c k) z).im = 0 ∧ |(frame (c k) z).re| < 1 / 20
    · obtain ⟨k, h₀, h₁⟩ := hs
      obtain ⟨i, q, hside, -, -, e⟩ :=
        h.exists_slit_point k (decide (0 ≤ (frame (c k) w').im)) h₁.le
      refine ⟨i, q, ?_, fun j g₀ g₁ => ?_⟩
      · rw [← add_slitDir_mul_frame (c k) (point _ tri i q), e]
        conv_rhs => rw [← add_slitDir_mul_frame (c k) z,
          show frame (c k) z = ((frame (c k) z).re : ℂ) from Complex.ext rfl (by simpa using h₀)]
      obtain rfl : j = k := by
        by_contra hjk
        have near : ∀ k, (frame (c k) z).im = 0 → |(frame (c k) z).re| < 1 / 20 →
            ‖z - c k‖ < 1 / 20 := fun k a b => by
          have := Complex.norm_le_abs_re_add_abs_im (frame (c k) z)
          rw [norm_frame, a, abs_zero, add_zero] at this
          linarith
        have := norm_sub_le_norm_sub_add_norm_sub (c j) z (c k)
        rw [norm_sub_rev (c j) z] at this
        linarith [near j g₀ g₁, near k h₀ h₁, h.isCentres.apart j k hjk]
      simp [hside]
    · push Not at hs
      obtain ⟨i, q, e⟩ := h.isPositive.exists_point_eq hz
      exact ⟨i, q, e, fun k g₀ g₁ => absurd g₁ (hs k g₀).not_gt⟩
  refine ⟨i, q, ?_⟩
  rw [lift, e, push_collapse h.isCentres _ hhole hb, hsw]

/-- The points of a side of the hexagon, by its area form. -/
theorem onEdge_rim_iff (i : Fin N) (q : stdSimplex ℝ (Fin 3)) {e : Vertex n × Vertex n}
    (he : e ∈ rimEdges n) : OnEdge tri i q e.1 e.2 ↔
      cross (position c e.1) (position c e.2) (point (position c) tri i q) = 0 := by
  constructor
  · intro h'
    rw [h'.point_eq (ne_of_mem_rimEdges he)]
    set a := weight tri i q e.1
    rw [show weight tri i q e.2 = 1 - a by unfold OnEdge at h'; linarith]
    simp [cross]
    ring
  · intro h0
    have haff : cross (position c e.1) (position c e.2) (point (position c) tri i q) =
        ∑ l, q l * cross (position c e.1) (position c e.2) (position c (tri i l)) := by
      have h' : q 0 = 1 - q 1 - q 2 := by linarith [sum_simplex q]
      simp [point, cross, Fin.sum_univ_three, h']
      ring
    rw [haff] at h0
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => mul_nonneg (q.2.1 l)
      ((mem_hexagon_iff c _).1 (by
        rw [← show point (position c) tri i
          ⟨Pi.single l 1, fun m => by by_cases hm : m = l <;> simp [hm],
            by simp⟩ = position c (tri i l) from by simp [point, Pi.single_apply, ite_smul]]
        exact h.isPositive.point_mem i _) e he)).1 h0
    have hcorner : ∀ l, q l ≠ 0 → tri i l ∈ ({e.1, e.2} : Finset (Vertex n)) := fun l hl =>
      mem_of_cross_eq_zero h.isCentres he
        ((mul_eq_zero.1 (hzero l (Finset.mem_univ l))).resolve_left hl)
    have := (sum_weight (position c) i q hcorner).1
    rwa [Finset.sum_pair (ne_of_mem_rimEdges he)] at this

/-- A point of a side of the hexagon stays on it and goes to the circle of the disc. -/
theorem lift_of_rim {i : Fin N} {q : stdSimplex ℝ (Fin 3)} {e : Vertex n × Vertex n}
    (he : e ∈ rimEdges n) (hq : OnEdge tri i q e.1 e.2) :
    lift c tri i q = straighten n (point (position c) tri i q) ∧
      ‖lift c tri i q + 9‖ = (n : ℝ) + 9 := by
  have hz := h.isPositive.point_mem i q
  have h1 : hexSize n (point (position c) tri i q - mid n) = 1 :=
    le_antisymm hz (not_lt.1 fun hlt =>
      ((hexSize_lt_one_iff c _).1 hlt e he).ne' ((h.onEdge_rim_iff i q he).1 hq))
  have hfar : ∀ k, 1 / 10 ≤ ‖point (position c) tri i q - c k‖ := fun k => by
    by_contra hlt
    exact (mem_hexagon_of_near h.isCentres (not_le.1 hlt).le).2 h1
  have e' : lift c tri i q = straighten n (point (position c) tri i q) := by
    rw [lift, push_of_far _ hfar]
  exact ⟨e', by rw [e', (norm_straighten_add_nine_le_iff n _).2, h1]⟩

/-- A point of a slit goes to the circle about its centre, to a place known from the weights. -/
theorem lift_of_slit {i : Fin N} {q : stdSimplex ℝ (Fin 3)} {k : Fin n}
    (hq : OnEdge tri i q (.leftEnd k) (.rightEnd k)) :
    lift c tri i q = c k + slitDir *
        ⟨(weight tri i q (.rightEnd k) - weight tri i q (.leftEnd k)) / 20,
          opened (side tri i k)
            ((weight tri i q (.rightEnd k) - weight tri i q (.leftEnd k)) / 20 : ℝ)⟩ ∧
      ‖lift c tri i q - c k‖ = 1 / 20 := by
  obtain ⟨h₀, h₁⟩ := (h.onEdge_slit_iff i q k).1.1 hq
  set x := (weight tri i q (.rightEnd k) - weight tri i q (.leftEnd k)) / 20 with hx
  have e : frame (c k) (point (position c) tri i q) = (x : ℂ) := by
    rw [hq.point_eq (by simp), frame, div_eq_iff slitDir_ne_zero, hx]
    rw [show weight tri i q (.rightEnd k) = 1 - weight tri i q (.leftEnd k) by
      unfold OnEdge at hq; linarith]
    simp [position, Complex.real_smul]
    ring
  have hnorm := ((norm_push_sub h.isCentres (side tri i) (point (position c) tri i q) k).2).2
    ⟨h₀, h₁⟩
  have hnear : ‖point (position c) tri i q - c k‖ < 1 / 10 := by
    rw [← norm_frame, e, Complex.norm_real, Real.norm_eq_abs]
    rw [e, Complex.ofReal_re] at h₁
    linarith
  have e' : lift c tri i q = push c (side tri i) (point (position c) tri i q) := by
    rw [lift]
    exact straighten_of_near h.isCentres (by rw [hnorm]; norm_num)
  refine ⟨?_, e' ▸ hnorm⟩
  rw [e', ← add_slitDir_mul_frame (c k) (push c _ _), frame_push_self h.isCentres _ hnear, e,
    Complex.ofReal_re]

/-- **The boundary of the holed disc** comes from the rim and the slits. -/
theorem isBound_iff (i : Fin N) (q : stdSimplex ℝ (Fin 3)) : IsBound tri i q ↔
    ‖lift c tri i q + 9‖ = (n : ℝ) + 9 ∨ ∃ k, ‖lift c tri i q - c k‖ = 1 / 20 := by
  constructor
  · rintro (⟨e, he, hq⟩ | ⟨k, hq⟩)
    · exact Or.inl (h.lift_of_rim he hq).2
    · exact Or.inr ⟨k, (h.lift_of_slit hq).2⟩
  set b := side tri i
  set z := point (position c) tri i q
  rintro (hb | ⟨k, hk⟩)
  · have h1 : hexSize n (push c b z - mid n) = 1 := (norm_straighten_add_nine_le_iff n _).2.1 hb
    have hfar : ∀ k, 1 / 10 ≤ ‖push c b z - c k‖ := fun k => by
      by_contra hlt
      exact (mem_hexagon_of_near h.isCentres (not_le.1 hlt).le).2 h1
    rw [show push c b z = z from
      ((collapse_push h.isCentres b z).symm.trans (collapse_of_far hfar)).symm] at h1
    left
    by_contra hno
    push Not at hno
    refine ((hexSize_lt_one_iff c z).2 fun e he => ?_).ne h1
    exact ((mem_hexagon_iff c z).1 (h.isPositive.point_mem i q) e he).lt_of_ne fun h0 =>
      hno e he ((h.onEdge_rim_iff i q he).2 h0.symm)
  · right
    refine ⟨k, (h.onEdge_slit_iff i q k).1.2 ?_⟩
    have hk' : straighten n (push c b z) = push c b z := by
      rcases norm_straighten_sub h.isCentres k (push c b z) with e | e
      · exact e
      · exact absurd hk (ne_of_gt (by unfold lift; linarith [e.1]))
    rw [lift, hk'] at hk
    exact (norm_push_sub h.isCentres b z k).2.1 hk

/-- The points inside a triangle go inside. -/
theorem not_isBound_of_pos {i : Fin N} {q : stdSimplex ℝ (Fin 3)} (hq : ∀ l, 0 < q l) :
    ¬ IsBound tri i q := by
  have key : ∀ u v, u ≠ v → ¬ OnEdge tri i q u v := fun u v huv he => by
    have hinj := h.tri_injective i
    have h₀₁ := hinj.ne (show (0 : Fin 3) ≠ 1 by decide)
    have h₀₂ := hinj.ne (show (0 : Fin 3) ≠ 2 by decide)
    have h₁₂ := hinj.ne (show (1 : Fin 3) ≠ 2 by decide)
    rcases he.corner_eq huv (hq 0).ne' with a | a <;>
      rcases he.corner_eq huv (hq 1).ne' with b | b <;>
      rcases he.corner_eq huv (hq 2).ne' with d | d <;> simp [a, b, d] at h₀₁ h₀₂ h₁₂
  rintro (⟨e, he, hq'⟩ | ⟨k, hq'⟩)
  · exact key _ _ (ne_of_mem_rimEdges he) hq'
  · exact key _ _ (by simp) hq'

end Triangulates

/-- **Continuity in the point and the centres.** -/
theorem continuous_lift {S : Type*} [TopologicalSpace S] {c : S → Fin n → ℂ} (hc : Continuous c)
    (h : ∀ s, Triangulates (c s) tri) (i : Fin N) :
    Continuous fun x : S × stdSimplex ℝ (Fin 3) => lift (c x.1) tri i x.2 := by
  have hpos : ∀ v, Continuous fun s => position (c s) v := fun v => by
    cases v <;> simp only [position]
    all_goals fun_prop
  have hz : Continuous fun x : S × stdSimplex ℝ (Fin 3) =>
      point (position (c x.1)) tri i x.2 :=
    continuous_finsetSum _ fun l _ => (((continuous_apply l).comp continuous_subtype_val).comp
      continuous_snd).smul ((hpos _).comp continuous_fst)
  have hc' : Continuous fun x : S × stdSimplex ℝ (Fin 3) => c x.1 := hc.comp continuous_fst
  simp only [lift]
  refine Continuous.comp' (continuous_straighten n) (continuous_push hc' hz _ fun k => ?_)
  by_cases hup : ∃ l, tri i (l + 1) = .leftEnd k ∧ tri i (l + 2) = .rightEnd k
  · obtain ⟨l, e₁, e₂⟩ := hup
    refine Or.inl ⟨decide_eq_true ⟨l, e₁, e₂⟩, fun ⟨s, q⟩ => ?_⟩
    have := edgeCross_point (position (c s)) tri i l q
    rw [edgeCross, e₁, e₂, Triangulates.cross_slit] at this
    have hq : 0 ≤ q l * area (position (c s)) tri i :=
      mul_nonneg (q.2.1 l) ((h s).area_pos i).le
    dsimp only
    linarith
  by_cases hdown : ∃ l, tri i (l + 1) = .rightEnd k ∧ tri i (l + 2) = .leftEnd k
  · obtain ⟨l, e₁, e₂⟩ := hdown
    refine Or.inr (Or.inl ⟨decide_eq_false hup, fun ⟨s, q⟩ => ?_⟩)
    have := edgeCross_point (position (c s)) tri i l q
    rw [edgeCross, e₁, e₂, cross_swap, Triangulates.cross_slit] at this
    have hq : 0 ≤ q l * area (position (c s)) tri i :=
      mul_nonneg (q.2.1 l) ((h s).area_pos i).le
    dsimp only
    linarith
  refine Or.inr (Or.inr fun ⟨s, q⟩ h₀ => ?_)
  by_contra hlt
  push Not at hlt
  have hs := ((h s).onEdge_slit_iff i q k).2.2 ⟨h₀, hlt⟩
  obtain ⟨a, ha, -⟩ := exists_corner hs.2.1
  obtain ⟨b, hb, -⟩ := exists_corner hs.2.2
  have hab : a ≠ b := fun e => by rw [e, hb] at ha; simp at ha
  have key : ∀ a b : Fin 3, a ≠ b →
      ∃ l : Fin 3, (l + 1 = a ∧ l + 2 = b) ∨ (l + 1 = b ∧ l + 2 = a) := by decide
  obtain ⟨l, ⟨l₁, l₂⟩ | ⟨l₁, l₂⟩⟩ := key a b hab
  · exact hup ⟨l, by rw [l₁, ha], by rw [l₂, hb]⟩
  · exact hdown ⟨l, by rw [l₁, hb], by rw [l₂, ha]⟩

end DefectTQFT.SurgeryHQFT.OpenBook.Model

end
