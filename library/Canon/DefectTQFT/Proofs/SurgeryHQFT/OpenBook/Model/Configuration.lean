/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Model.Plane
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Turn
import Canon.Lemmas.Braid.Geometric

/-!
# The straight model of the page

A hexagon with a short slit at each centre: its vertices are six corners and the two ends of each
slit.  For centres that stay in the strip of the braid and apart, in particular for the places of
the strands at every time, positive triangles whose edges add up to the rim triangulate the
hexagon.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Model.Vertex`, `position`: the vertices and their places.
* `DefectTQFT.SurgeryHQFT.OpenBook.Model.hexagon`, `rimEdges`: the hexagon and its boundary.
* `DefectTQFT.SurgeryHQFT.OpenBook.Model.IsCentres`: the allowed centres.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Model.isCentres_strand`: the strands give centres.
* `DefectTQFT.SurgeryHQFT.OpenBook.Model.isPositive_position`: the triangulation.
-/

open Set
open Complex (I)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Model

variable {n : ℕ}

/-- The vertices of the straight model: the corners of the hexagon and the ends of the slits. -/
inductive Vertex (n : ℕ) where
  | top | bottom | leftUp | leftDown | rightUp | rightDown
  | leftEnd (k : Fin n) | rightEnd (k : Fin n)
  deriving DecidableEq

/-- The middle of the slots. -/
def mid (n : ℕ) : ℝ :=
  ((n : ℝ) - 1) / 2

/-- Half the width of the hexagon. -/
def halfWide (n : ℕ) : ℝ :=
  ((n : ℝ) + 3) / 2

/-- The height of the top of the hexagon. -/
def peak (n : ℕ) : ℝ :=
  1000 * ((n : ℝ) + 1)

theorem halfWide_pos (n : ℕ) : 0 < halfWide n := by
  unfold halfWide
  positivity

theorem one_lt_peak (n : ℕ) : 1 < peak n := by
  unfold peak
  linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

/-- The direction of the slits, rising a little. -/
def slitDir : ℂ :=
  ⟨9999 / 10001, 200 / 10001⟩

theorem norm_slitDir : ‖slitDir‖ = 1 := by
  rw [Complex.norm_def, Real.sqrt_eq_one]
  norm_num [slitDir, Complex.normSq_apply]

/-- The places of the vertices for the centres `c` of the slits. -/
def position (c : Fin n → ℂ) : Vertex n → ℂ
  | .top => ⟨mid n, peak n⟩
  | .bottom => ⟨mid n, -peak n⟩
  | .leftUp => ⟨mid n - halfWide n, 1⟩
  | .leftDown => ⟨mid n - halfWide n, -1⟩
  | .rightUp => ⟨mid n + halfWide n, 1⟩
  | .rightDown => ⟨mid n + halfWide n, -1⟩
  | .leftEnd k => c k - (1 / 20 : ℝ) • slitDir
  | .rightEnd k => c k + (1 / 20 : ℝ) • slitDir

/-- The boundary of the hexagon, anticlockwise. -/
def rimEdges (n : ℕ) : List (Vertex n × Vertex n) :=
  [(.top, .leftUp), (.leftUp, .leftDown), (.leftDown, .bottom), (.bottom, .rightDown),
    (.rightDown, .rightUp), (.rightUp, .top)]

/-- The measure of a point in the hexagon: one on the boundary. -/
def hexSize (n : ℕ) (z : ℂ) : ℝ :=
  max (|z.re| / halfWide n) (|z.im| / peak n + |z.re| * ((1 - 1 / peak n) / halfWide n))

/-- The closed hexagon. -/
def hexagon (n : ℕ) : Set ℂ :=
  {z | hexSize n (z - mid n) ≤ 1}

/-- Centres of slits: in the strip of the braid and apart. -/
structure IsCentres (c : Fin n → ℂ) : Prop where
  re_mem : ∀ k, 0 ≤ (c k).re ∧ (c k).re ≤ (n : ℝ) - 1
  abs_im_le : ∀ k, |(c k).im| ≤ 1 / 2
  apart : ∀ j k, j ≠ k → 1 / 5 < ‖c j - c k‖

/-- The strands of a word are centres at every depth. -/
theorem isCentres_strand (w : List (Fin (n - 1) × Bool)) (s : ℝ) :
    IsCentres fun k => Braid.strand w k s where
  re_mem k := Braid.strand_re_mem w k s
  abs_im_le k := Braid.strand_abs_im_le w k s
  apart j k hjk := by
    by_contra h
    push Not at h
    set d := Braid.strand w j s - Braid.strand w k s with hd
    have h₂ : ‖d / 2‖ ≤ 1 / 10 := by rw [norm_div]; norm_num; linarith
    have e := turn_injective w s (show turn w s (j.val + -(d / 2)) = turn w s (k.val + d / 2) by
      rw [turn_near w j s (by rwa [norm_neg]), turn_near w k s h₂, hd]; ring)
    have := one_le_norm_natCast_sub' (fun h' : j.val = k.val => hjk (Fin.ext h'))
    rw [show (j.val : ℂ) - k.val = d by linear_combination e] at this
    linarith
where
  one_le_norm_natCast_sub' {j k : ℕ} (h : j ≠ k) : 1 ≤ ‖(j : ℂ) - k‖ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, le_abs]
    rcases Nat.lt_or_gt_of_ne h with hlt | hlt
    · exact Or.inr (by linarith [(by exact_mod_cast hlt : (j : ℝ) + 1 ≤ k)])
    · exact Or.inl (by linarith [(by exact_mod_cast hlt : (k : ℝ) + 1 ≤ j)])

/-- The ends of the slits lie strictly between the levels `-1` and `1`. -/
theorem IsCentres.abs_im_end_lt {c : Fin n → ℂ} (hc : IsCentres c) (k : Fin n) :
    |(position c (.leftEnd k)).im| < 1 ∧ |(position c (.rightEnd k)).im| < 1 := by
  have := abs_le.1 (hc.abs_im_le k)
  constructor <;> rw [abs_lt] <;> simp [position, slitDir] <;> constructor <;> linarith

theorem IsCentres.position_injective {c : Fin n → ℂ} (hc : IsCentres c) :
    Function.Injective (position c) := by
  have hpk := one_lt_peak n
  have hw := halfWide_pos n
  have key : ∀ (j k : Fin n) (a b : ℝ), |a| ≤ 1 / 20 → |b| ≤ 1 / 20 →
      c j + a • slitDir = c k + b • slitDir → j = k := by
    intro j k a b ha hb e
    by_contra h
    have h₁ := hc.apart j k h
    rw [show c j - c k = (b - a) • slitDir by linear_combination (norm := module) e, norm_smul,
      norm_slitDir, mul_one, Real.norm_eq_abs] at h₁
    linarith [abs_sub b a]
  have hends : ∀ k, |(position c (.leftEnd k)).im| < 1 ∧ |(position c (.rightEnd k)).im| < 1 :=
    hc.abs_im_end_lt
  intro u v e
  have eim := congrArg Complex.im e
  have ere := congrArg Complex.re e
  cases u <;> cases v <;>
    first
    | rfl
    | (exfalso; simp [position] at eim ere; linarith)
    | (rename_i k; exfalso
       have h₁ := abs_lt.1 (hends k).1
       have h₂ := abs_lt.1 (hends k).2
       simp [position] at eim h₁ h₂
       linarith)
    | skip
  all_goals rename_i j k
  · rw [key j k (-(1 / 20)) (-(1 / 20)) (by norm_num) (by norm_num)
      (by simpa [position, sub_eq_add_neg] using e)]
  · exfalso
    obtain rfl := key j k (-(1 / 20)) (1 / 20) (by norm_num) (by norm_num)
      (by simpa [position, sub_eq_add_neg] using e)
    simp [position, slitDir] at eim
    linarith
  · exfalso
    obtain rfl := key j k (1 / 20) (-(1 / 20)) (by norm_num) (by norm_num)
      (by simpa [position, sub_eq_add_neg] using e)
    simp [position, slitDir] at eim
    linarith
  · rw [key j k (1 / 20) (1 / 20) (by norm_num) (by norm_num) (by simpa [position] using e)]

theorem continuous_hexSize (n : ℕ) : Continuous (hexSize n) := by
  unfold hexSize
  fun_prop

theorem hexSize_smul (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (z : ℂ) :
    hexSize n (a • z) = a * hexSize n z := by
  simp only [hexSize, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul,
    abs_of_nonneg ha, mul_max_of_nonneg _ _ ha]
  congr 1 <;> ring

theorem isClosed_hexagon (n : ℕ) : IsClosed (hexagon n) :=
  isClosed_le ((continuous_hexSize n).comp (by fun_prop)) continuous_const

theorem hexagon_subset_closure (n : ℕ) : hexagon n ⊆ closure (interior (hexagon n)) := by
  intro z hz
  refine closure_mono (interior_maximal (t := {y | hexSize n (y - mid n) < 1})
    (fun y hy => (show hexSize n (y - mid n) ≤ 1 from le_of_lt hy))
    (isOpen_lt ((continuous_hexSize n).comp (by fun_prop)) continuous_const)) ?_
  refine mem_closure_of_tendsto
    (f := fun m : ℕ => (mid n : ℂ) + (1 - 1 / (m + 1 : ℝ)) • (z - mid n)) (b := Filter.atTop) ?_
    (Filter.Eventually.of_forall fun m => ?_)
  · simpa using (tendsto_const_nhds (x := (mid n : ℂ))).add
      (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1).smul_const (z - mid n))
  · have h₁ : 0 < 1 / (m + 1 : ℝ) := by positivity
    have h₂ : 1 / (m + 1 : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by
      linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
    show hexSize n ((mid n : ℂ) + (1 - 1 / (m + 1 : ℝ)) • (z - mid n) - mid n) < 1
    rw [add_sub_cancel_left, hexSize_smul n (by linarith)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by linarith) hz) (by linarith)

/-- The sides of the edges of the rim, by linear forms. -/
theorem cross_rim (c : Fin n → ℂ) (z : ℂ) :
    cross (position c .top) (position c .leftUp) z =
        (peak n - 1) * (z.re - mid n) + halfWide n * (peak n - z.im) ∧
      cross (position c .leftUp) (position c .leftDown) z =
        2 * (z.re - mid n + halfWide n) ∧
      cross (position c .leftDown) (position c .bottom) z =
        (peak n - 1) * (z.re - mid n) + halfWide n * (z.im + peak n) ∧
      cross (position c .bottom) (position c .rightDown) z =
        -((peak n - 1) * (z.re - mid n)) + halfWide n * (z.im + peak n) ∧
      cross (position c .rightDown) (position c .rightUp) z =
        2 * (halfWide n - (z.re - mid n)) ∧
      cross (position c .rightUp) (position c .top) z =
        -((peak n - 1) * (z.re - mid n)) + halfWide n * (peak n - z.im) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> · simp only [cross, position]; ring

theorem mem_hexagon_iff (c : Fin n → ℂ) (z : ℂ) :
    z ∈ hexagon n ↔ ∀ e ∈ rimEdges n, 0 ≤ cross (position c e.1) (position c e.2) z := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := cross_rim c z
  simp only [rimEdges, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, h₁, h₂, h₃, h₄, h₅, h₆, hexagon, mem_ofPred_eq, hexSize, max_le_iff,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  have hH := one_lt_peak n
  have ha := halfWide_pos n
  set H := peak n
  set a := halfWide n
  set x := z.re - mid n
  have hb : (1 - 1 / H) / a = (H - 1) / (H * a) := by field_simp
  rw [hb, div_le_one ha, show |z.im| / H + |x| * ((H - 1) / (H * a)) =
    (a * |z.im| + (H - 1) * |x|) / (H * a) by field_simp, div_le_one (by positivity)]
  constructor
  · rintro ⟨g₁, g₂⟩
    have := le_abs_self x
    have := neg_abs_le x
    have := le_abs_self z.im
    have := neg_abs_le z.im
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨g₁, g₂, g₃, g₄, g₅, g₆⟩
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    rcases abs_choice x with hx | hx <;> rcases abs_choice z.im with hy | hy <;> rw [hx, hy] <;>
      nlinarith

/-- Above the level `1` the two upper sides of the hexagon decide. -/
theorem band_top {H a x y : ℝ} (hH : 1 < H) (ha : 0 < a) (hy : 1 ≤ y)
    (h₁ : 0 ≤ (H - 1) * x + a * (H - y)) (h₂ : 0 ≤ -((H - 1) * x) + a * (H - y)) :
    0 ≤ 2 * (x + a) ∧ 0 ≤ (H - 1) * x + a * (y + H) ∧ 0 ≤ -((H - 1) * x) + a * (y + H) ∧
      0 ≤ 2 * (a - x) := by
  have h := mul_le_mul_of_nonneg_left hy ha.le
  have e₁ : 0 ≤ x + a := nonneg_of_mul_nonneg_right (a := H - 1) (by linarith) (by linarith)
  have e₂ : 0 ≤ a - x := nonneg_of_mul_nonneg_right (a := H - 1) (by linarith) (by linarith)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Between the levels `-1` and `1` the two upright sides decide. -/
theorem band_middle {H a x y : ℝ} (hH : 1 < H) (ha : 0 < a) (hy : -1 ≤ y) (hy' : y ≤ 1)
    (h₁ : 0 ≤ 2 * (x + a)) (h₂ : 0 ≤ 2 * (a - x)) :
    0 ≤ (H - 1) * x + a * (H - y) ∧ 0 ≤ (H - 1) * x + a * (y + H) ∧
      0 ≤ -((H - 1) * x) + a * (y + H) ∧ 0 ≤ -((H - 1) * x) + a * (H - y) := by
  have e₁ : 0 ≤ (H - 1) * (x + a) := mul_nonneg (by linarith) (by linarith)
  have e₂ : 0 ≤ (H - 1) * (a - x) := mul_nonneg (by linarith) (by linarith)
  have h := mul_le_mul_of_nonneg_left hy ha.le
  have h' := mul_le_mul_of_nonneg_left hy' ha.le
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The rim winds once about the points of the hexagon. -/
theorem sum_crossing_rimEdges (c : Fin n → ℂ) {z : ℂ}
    (h : ∀ e ∈ rimEdges n, cross (position c e.1) (position c e.2) z ≠ 0) :
    ((rimEdges n).map fun e => crossing (position c e.1) (position c e.2) z).sum =
      (hexagon n).indicator (fun _ => (1 : ℤ)) z := by
  classical
  rw [indicator_apply, if_congr (mem_hexagon_iff c z) rfl rfl]
  simp only [rimEdges, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true] at h ⊢
  obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆⟩ := h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    crossing_eq g₁, crossing_eq g₂, crossing_eq g₃, crossing_eq g₄, crossing_eq g₅, crossing_eq g₆]
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := cross_rim c z
  rw [h₁] at g₁ ⊢; rw [h₂] at g₂ ⊢; rw [h₃] at g₃ ⊢; rw [h₄] at g₄ ⊢; rw [h₅] at g₅ ⊢
  rw [h₆] at g₆ ⊢
  simp only [show (position c .top).im = peak n from rfl,
    show (position c .leftUp).im = 1 from rfl, show (position c .leftDown).im = -1 from rfl,
    show (position c .bottom).im = -peak n from rfl,
    show (position c .rightDown).im = -1 from rfl, show (position c .rightUp).im = 1 from rfl]
  have hH := one_lt_peak n
  have ha := halfWide_pos n
  set H := peak n
  set a := halfWide n
  set x := z.re - mid n
  set G₁ := (H - 1) * x + a * (H - z.im) with hG₁
  set G₂ := 2 * (x + a) with hG₂
  set G₃ := (H - 1) * x + a * (z.im + H) with hG₃
  set G₄ := -((H - 1) * x) + a * (z.im + H) with hG₄
  set G₅ := 2 * (a - x) with hG₅
  set G₆ := -((H - 1) * x) + a * (H - z.im) with hG₆
  rcases le_or_gt H z.im with y₁ | y₁
  · have e₁ : ¬z.im < 1 := by linarith
    have e₂ : ¬z.im < -1 := by linarith
    have e₃ : ¬z.im < -H := by linarith
    simp only [y₁.not_gt, e₁, e₂, e₃, if_false]
    rw [if_neg fun h => ?_]
    · norm_num
    obtain ⟨i₁, -, -, -, -, i₆⟩ := h
    have := lt_of_le_of_ne i₁ g₁.symm
    linarith [mul_nonneg ha.le (sub_nonneg.2 y₁)]
  rcases le_or_gt 1 z.im with y₂ | y₂
  · have e₂ : ¬z.im < -1 := by linarith
    have e₃ : ¬z.im < -H := by linarith
    have hsum : 0 < G₁ + G₆ := by rw [hG₁, hG₆]; linarith [mul_pos ha (sub_pos.2 y₁)]
    have hrest : 0 ≤ G₁ → 0 ≤ G₆ → 0 ≤ G₂ ∧ 0 ≤ G₃ ∧ 0 ≤ G₄ ∧ 0 ≤ G₅ := fun i j =>
      band_top hH ha y₂ i j
    simp only [y₁, y₂.not_gt, e₂, e₃, if_true, if_false]
    rcases g₁.lt_or_gt with i | i <;> rcases g₆.lt_or_gt with j | j
    · linarith
    · rw [if_neg i.not_gt, if_pos j, if_neg fun h => by linarith [h.1]]; norm_num
    · rw [if_pos i, if_neg j.not_gt, if_neg fun h => by linarith [h.2.2.2.2.2]]; norm_num
    · obtain ⟨a₂, a₃, a₄, a₅⟩ := hrest i.le j.le
      rw [if_pos i, if_pos j, if_pos ⟨i.le, a₂, a₃, a₄, a₅, j.le⟩]; norm_num
  rcases le_or_gt (-1) z.im with y₃ | y₃
  · have e₃ : ¬z.im < -H := by linarith
    have hsum : 0 < G₂ + G₅ := by rw [hG₂, hG₅]; linarith
    have hrest : 0 ≤ G₂ → 0 ≤ G₅ → 0 ≤ G₁ ∧ 0 ≤ G₃ ∧ 0 ≤ G₄ ∧ 0 ≤ G₆ := fun i j =>
      band_middle hH ha y₃ y₂.le i j
    simp only [y₁, y₂, y₃.not_gt, e₃, if_true, if_false]
    rcases g₂.lt_or_gt with i | i <;> rcases g₅.lt_or_gt with j | j
    · linarith
    · rw [if_neg i.not_gt, if_pos j, if_neg fun h => by linarith [h.2.1]]; norm_num
    · rw [if_pos i, if_neg j.not_gt, if_neg fun h => by linarith [h.2.2.2.2.1]]; norm_num
    · obtain ⟨a₁, a₃, a₄, a₆⟩ := hrest i.le j.le
      rw [if_pos i, if_pos j, if_pos ⟨a₁, i.le, a₃, a₄, j.le, a₆⟩]; norm_num
  rcases le_or_gt (-H) z.im with y₄ | y₄
  · simp only [y₁, y₂, y₃, y₄.not_gt, if_true, if_false]
    have hsum : 0 ≤ G₃ + G₄ := by
      rw [hG₃, hG₄]; linarith [mul_nonneg ha.le (show 0 ≤ z.im + H by linarith)]
    have hrest : 0 ≤ G₃ → 0 ≤ G₄ → 0 ≤ G₁ ∧ 0 ≤ G₂ ∧ 0 ≤ G₅ ∧ 0 ≤ G₆ := fun i j => by
      obtain ⟨b₂, b₁, b₆, b₅⟩ := band_top (y := -z.im) hH ha (by linarith) (x := x)
        (by rw [hG₃] at i; linarith) (by rw [hG₄] at j; linarith)
      refine ⟨?_, b₂, b₅, ?_⟩
      · rw [hG₁]; linarith
      · rw [hG₆]; linarith
    rcases g₃.lt_or_gt with i | i <;> rcases g₄.lt_or_gt with j | j
    · linarith
    · rw [if_neg i.not_gt, if_pos j, if_neg fun h => by linarith [h.2.2.1]]; norm_num
    · rw [if_pos i, if_neg j.not_gt, if_neg fun h => by linarith [h.2.2.2.1]]; norm_num
    · obtain ⟨a₁, a₂, a₅, a₆⟩ := hrest i.le j.le
      rw [if_pos i, if_pos j, if_pos ⟨a₁, a₂, i.le, j.le, a₅, a₆⟩]; norm_num
  · simp only [y₁, y₂, y₃, y₄, if_true]
    rw [if_neg fun h => ?_]
    · norm_num
    obtain ⟨-, -, i₃, i₄, -, -⟩ := h
    have := lt_of_le_of_ne i₃ g₃.symm
    linarith [mul_nonneg ha.le (show 0 ≤ -H - z.im by linarith)]

/-- **Positive triangles with the rim as boundary triangulate the hexagon with the slits.** -/
theorem isPositive_position {c : Fin n → ℂ} (hc : IsCentres c) {N : ℕ}
    {tri : Fin N → Fin 3 → Vertex n} (harea : ∀ i, 0 < area (position c) tri i)
    (hchain : ∀ f : Vertex n → Vertex n → ℤ, (∀ u v, f v u = -f u v) →
      ∑ i, (f (tri i 0) (tri i 1) + f (tri i 1) (tri i 2) + f (tri i 2) (tri i 0)) =
        ((rimEdges n).map fun e => f e.1 e.2).sum) :
    IsPositive (position c) tri (hexagon n) (rimEdges n) where
  injective := hc.position_injective
  area_pos := harea
  chain := hchain
  isClosed := isClosed_hexagon n
  subset_closure := hexagon_subset_closure n
  left e he x hx := (mem_hexagon_iff c x).1 hx e he
  winding x hx := sum_crossing_rimEdges c fun e he hzero => by
    classical
    let f : Vertex n → Vertex n → ℤ := fun a b =>
      (if a = e.1 ∧ b = e.2 then 1 else 0) - if b = e.1 ∧ a = e.2 then 1 else 0
    have hf := hchain f fun u v => (neg_sub _ _).symm
    have h1 : ((rimEdges n).map fun e' => f e'.1 e'.2).sum = 1 := by
      simp only [rimEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [rimEdges, f]
    rw [h1] at hf
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hf.trans_ne one_ne_zero)
    have hedge : ∀ l, f (tri i (l + 1)) (tri i (l + 2)) ≠ 0 → False := fun l hl => by
      simp only [f] at hl
      by_cases ha : tri i (l + 1) = e.1 ∧ tri i (l + 2) = e.2
      · exact hx i l (by rw [edgeCross, ha.1, ha.2]; exact hzero)
      by_cases hb : tri i (l + 2) = e.1 ∧ tri i (l + 1) = e.2
      · exact hx i l (by rw [edgeCross, hb.1, hb.2, cross_swap, hzero, neg_zero])
      exact hl (by rw [if_neg ha, if_neg hb, sub_zero])
    rcases ne_or_eq (f (tri i 0) (tri i 1)) 0 with h | h
    · exact hedge 2 h
    rcases ne_or_eq (f (tri i 1) (tri i 2)) 0 with h' | h'
    · exact hedge 0 h'
    exact hedge 1 fun h'' => hi (by
      rw [h, h', show f (tri i 2) (tri i 0) = 0 from h'']; norm_num)

end DefectTQFT.SurgeryHQFT.OpenBook.Model

end
