/-
Rectangles over half discs from a shear, a bend and the coordinates of a half disc.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.Column
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.Bend
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.FoldRegion
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.HalfGraphs

/-!
# Charts of half discs

A chart of a half disc is the bend, after an affine change of the first coordinate, followed by a
shear which is the identity right of the line and by the coordinates of the half disc.  It is an
embedding of a neighbourhood of the rectangle of a column; left of the vertical over the line it
shows the half disc, right of it the band below the line, and near the bottom the perpendicular
through the centre is a vertical.

## Main definitions

* `DefectTQFT.FRS.HalfChart c r σ`: the data, with `DefectTQFT.FRS.HalfChart.toFun` and
  `DefectTQFT.FRS.HalfChart.dom`.

## Main results

* `DefectTQFT.FRS.HalfChart.injOn`, `DefectTQFT.FRS.HalfChart.area_pos`: the embedding.
* `DefectTQFT.FRS.HalfChart.exists_eq`: the points below the line which are covered.
-/

open Set Filter Metric RibbonGraphB Function
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

open Net (Plane dir)

/-- The data of a chart of the half disc of radius `r` about `c`. -/
structure HalfChart (c : Plane) (r σ : ℝ) where
  /-- The reach to the left. -/
  left : ℝ
  /-- A bound for the reach to the right. -/
  reach : ℝ
  /-- The end of the weight of the fractional linear map. -/
  v₁ : ℝ
  /-- The end of the step of the shift. -/
  v₂ : ℝ
  /-- The place of the perpendicular at the bottom. -/
  w : ℝ
  /-- The room right of it. -/
  room : ℝ
  /-- The slope of the bottom edge. -/
  slope : ℝ
  /-- The size of the shifts. -/
  shift : ℝ
  /-- The shear. -/
  shear : ℝ → ℝ → ℝ
  centre : c 0 = 0
  radius_pos : 0 < r
  sign : σ ^ 2 = 1
  bend : IsRectangleBend v₁ v₂ w slope shift
  left_pos : 0 < left
  shift_lt : shift < room
  slope_room : slope * room ≤ 1 / 8
  lt_reach : w + 2 * room + 3 * shift < reach
  shear_contDiff : ContDiff ℝ ∞ (uncurry shear)
  shear_deriv : ∀ t, StrictMono (fun y => shear y t) ∧
    ∀ y, ∃ d > (0 : ℝ), HasDerivAt (fun y => shear y t) d y
  shear_nonneg : ∀ y t, 0 ≤ y → shear y t = y

namespace HalfChart

variable {c : Plane} {r σ : ℝ} (H : HalfChart c r σ)

/-- The length of the interval of the first coordinate. -/
def width : ℝ := H.left + (H.w + H.room)

/-- The affine first coordinate. -/
def place (x : ℝ) : ℝ := H.width * x - H.left

/-- The vertical over the line. -/
def line : ℝ := H.left / H.width

/-- The vertical over the perpendicular at the bottom. -/
def leg : ℝ := (H.left + H.w) / H.width

/-- The bent coordinates. -/
def coord (q : ℝ × ℝ) : ℝ × ℝ :=
  bendMap H.v₁ H.v₂ H.w H.slope H.shift (H.place q.1, q.2)

/-- The chart. -/
def toFun (q : ℝ × ℝ) : Plane :=
  halfMap c r σ H.v₁ (H.shear (H.coord q).1 (H.coord q).2, (H.coord q).2)

/-- Its domain. -/
def dom : Set (ℝ × ℝ) :=
  {q | (H.place q.1, q.2) ∈ bendDom H.w H.slope ∧ H.place q.1 < H.w + 2 * H.room}

include H in
/-- The sign is not zero. -/
theorem sign_ne_zero : σ ≠ 0 := fun h => by simpa [h] using H.sign

include H in
/-- The sign has absolute value `1`. -/
theorem abs_sign : |σ| = 1 := by
  rcases sq_eq_one_iff.1 H.sign with rfl | rfl <;> simp

/-- The room is positive. -/
theorem room_pos : 0 < H.room :=
  H.bend.δ_pos.trans H.shift_lt

/-- The place of the perpendicular is positive. -/
theorem w_pos : 0 < H.w :=
  H.bend.v₁_pos.trans (H.bend.v₁_lt.trans H.bend.v₂_lt)

/-- The width is positive. -/
theorem width_pos : 0 < H.width := by
  simp only [width]
  linarith [H.left_pos, H.w_pos, H.room_pos]

/-- The affine coordinate increases. -/
theorem strictMono_place : StrictMono H.place := fun x y h => by
  simp only [place]
  linarith [mul_lt_mul_of_pos_left h H.width_pos]

/-- The place over a given point. -/
theorem place_div (v : ℝ) : H.place ((H.left + v) / H.width) = v := by
  rw [place, mul_div_cancel₀ _ H.width_pos.ne', add_sub_cancel_left]

/-- The ends of the interval. -/
theorem place_ends : H.place 0 = -H.left ∧ H.place 1 = H.w + H.room := by
  simp [place, width]

/-- The sides of the vertical over the line. -/
theorem place_sign (x : ℝ) : (H.place x < 0 ↔ x < H.line) ∧ (H.place x = 0 ↔ x = H.line) ∧
    (0 < H.place x ↔ H.line < x) := by
  have h : H.place H.line = 0 := by
    simpa [line] using H.place_div 0
  exact ⟨h ▸ H.strictMono_place.lt_iff_lt, h ▸ H.strictMono_place.injective.eq_iff,
    h ▸ H.strictMono_place.lt_iff_lt⟩

/-- The vertical over the perpendicular is right of that over the line, in the interval. -/
theorem leg_mem : H.leg ∈ Ioo H.line 1 := by
  refine ⟨(H.place_sign _).2.2.1 (by rw [leg, H.place_div]; exact H.w_pos), ?_⟩
  rw [leg, div_lt_one H.width_pos, width]
  linarith [H.room_pos]

/-- The vertical over the line is in the interval. -/
theorem line_mem : H.line ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos H.left_pos H.width_pos, H.leg_mem.1.trans H.leg_mem.2⟩

/-- The domain is open. -/
theorem isOpen_dom : IsOpen H.dom := by
  have h : Continuous fun q : ℝ × ℝ => H.place q.1 := by unfold place; fun_prop
  have h' : Continuous fun q : ℝ × ℝ => H.slope * (H.place q.1 - H.w) :=
    continuous_const.mul (h.sub continuous_const)
  exact ((isOpen_lt h' continuous_const).inter
    (isOpen_Ioo.preimage continuous_snd)).inter (isOpen_lt h continuous_const)

/-- The rectangle lies in the domain. -/
theorem columnRect_subset : columnRect ⊆ H.dom := fun q hq => by
  have h : H.place q.1 ≤ H.w + H.room :=
    H.place_ends.2 ▸ H.strictMono_place.monotone hq.1.2
  refine ⟨⟨?_, by linarith [hq.2.1], by linarith [hq.2.2]⟩, by linarith [H.room_pos]⟩
  show H.slope * (H.place q.1 - H.w) < 1 / 2
  linarith [mul_le_mul_of_nonneg_left (show H.place q.1 - H.w ≤ H.room by linarith)
    H.bend.a_pos.le, H.slope_room]

variable {q : ℝ × ℝ}

/-- The heights on the domain. -/
theorem height_lt (hq : q ∈ H.dom) : (H.coord q).2 ≤ 2 * H.shift ∧ (H.coord q).2 < 1 ∧
    (q.2 ≤ 1 → (H.coord q).2 ≤ 0) ∧ (q.2 < 1 → (H.coord q).2 < 0) := by
  obtain ⟨h1, h2, h3⟩ := H.bend.snd_lt hq.1
  exact ⟨h1, show (bendMap _ _ _ _ _ _).2 < 1 by linarith [H.bend.δ_le], h2, h3⟩

/-- Left of the line only the height changes before the shear. -/
theorem coord_left (hx : q.1 ≤ H.line) : (H.coord q).1 = H.place q.1 := by
  refine H.bend.fst_of_le (p := (H.place q.1, q.2)) ?_
  show H.place q.1 ≤ H.v₁
  rcases hx.lt_or_eq with h | h
  · linarith [(H.place_sign q.1).1.2 h, H.bend.v₁_pos]
  · linarith [(H.place_sign q.1).2.1.2 h, H.bend.v₁_pos]

/-- Left of the line the chart is the fractional linear map. -/
theorem apply_left (hq : q ∈ H.dom) (hx : q.1 ≤ H.line) :
    H.shear (H.place q.1) (H.coord q).2 ≤ 0 ∧
      (q.1 < H.line → H.shear (H.place q.1) (H.coord q).2 < 0) ∧
      H.toFun q = discMap c r (σ * (Real.pi / 2)) σ
        ((1 - (H.coord q).2) ^ 2 * H.shear (H.place q.1) (H.coord q).2, (H.coord q).2) := by
  have h0 := H.shear_nonneg 0 (H.coord q).2 le_rfl
  have hlt : q.1 < H.line → H.shear (H.place q.1) (H.coord q).2 < 0 := fun h =>
    ((H.shear_deriv _).1 ((H.place_sign q.1).1.2 h)).trans_eq h0
  have hle : H.shear (H.place q.1) (H.coord q).2 ≤ 0 := by
    rcases hx.lt_or_eq with h | h
    · exact (hlt h).le
    · rw [(H.place_sign q.1).2.1.2 h, h0]
  refine ⟨hle, hlt, ?_⟩
  rw [toFun, H.coord_left hx]
  exact halfMap_of_nonpos H.bend.v₁_pos H.sign hle (H.height_lt hq).2.1

/-- Right of the line there is no shear. -/
theorem apply_right (hq : q ∈ H.dom) (hx : H.line ≤ q.1) :
    0 ≤ (H.coord q).1 ∧ (H.line < q.1 → 0 < (H.coord q).1) ∧
      H.toFun q = halfMap c r σ H.v₁ (H.coord q) := by
  obtain ⟨-, s2, s3⟩ := H.bend.fst_sign (p := (H.place q.1, q.2)) ⟨hq.1.2.1.le, hq.1.2.2.le⟩
  have h : 0 ≤ (H.coord q).1 := by
    rcases hx.lt_or_eq with h | h
    · exact (s3 ((H.place_sign q.1).2.2.2 h)).le
    · exact (s2 ((H.place_sign q.1).2.1.2 h.symm)).ge
  exact ⟨h, fun h' => s3 ((H.place_sign q.1).2.2.2 h'), by rw [toFun, H.shear_nonneg _ _ h]⟩

/-- Right of the line the first coordinate is within the reach. -/
theorem coord_lt_reach (hq : q ∈ H.dom) : (H.coord q).1 < H.reach := by
  have := (H.bend.fst_mem (p := (H.place q.1, q.2)) ⟨hq.1.2.1.le, hq.1.2.2.le⟩).1.2
  show (bendMap _ _ _ _ _ _).1 < H.reach
  linarith [H.lt_reach, hq.2]

/-- The first coordinate of the plane at a point of the chart right of the line. -/
theorem apply_right_zero (hq : q ∈ H.dom) (hx : H.line ≤ q.1) :
    H.toFun q 0 = -(2 * r * (halfShape H.v₁ (H.coord q)).1) := by
  rw [← halfMap_zero (c := c) (σ := σ) (r := r), (H.apply_right hq hx).2.2]
  simp [H.centre]

/-- The second coordinate of the plane at a point of the chart right of the line. -/
theorem apply_right_one (hq : q ∈ H.dom) (hx : H.line ≤ q.1) :
    H.toFun q 1 - c 1 = σ * r * (1 - 2 * (halfShape H.v₁ (H.coord q)).2) := by
  rw [← halfMap_one (c := c) (σ := σ) (r := r), (H.apply_right hq hx).2.2]
  simp

/-- The sides of the vertical over the line go to the sides of the line. -/
theorem apply_sides (hq : q ∈ H.dom) : (q.1 < H.line → 0 < H.toFun q 0) ∧
    (q.1 = H.line → H.toFun q 0 = 0) ∧ (H.line < q.1 → H.toFun q 0 < 0) := by
  refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨-, hlt, he⟩ := H.apply_left hq hx.le
    have h := discMap_half_zero (c := c) (r := r) H.sign
      ((1 - (H.coord q).2) ^ 2 * H.shear (H.place q.1) (H.coord q).2, (H.coord q).2)
    rw [← he] at h
    have h' : H.toFun q 0 = (H.toFun q - c) 0 := by simp [H.centre]
    rw [h', h, neg_pos]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos two_pos H.radius_pos)
      (mul_neg_of_pos_of_neg (pow_pos (sub_pos.2 (H.height_lt hq).2.1) 2) (hlt hx)))
      (discDenom_pos (H.height_lt hq).2.1)
  · obtain ⟨s1, s2, -⟩ := halfShape_sign (v₁ := H.v₁) (H.coord q)
    have h0 : (H.coord q).1 = 0 := by
      rw [H.coord_left hx.le]
      exact (H.place_sign q.1).2.1.2 hx
    rw [H.apply_right_zero hq hx.ge, s2.2 h0, mul_zero, neg_zero]
  · rw [H.apply_right_zero hq hx.le, neg_neg_iff_pos]
    exact mul_pos (mul_pos two_pos H.radius_pos)
      ((halfShape_sign _).2.2.2 ((H.apply_right hq hx.le).2.1 hx))

/-- The chart is smooth. -/
theorem contDiffOn : ContDiffOn ℝ ∞ H.toFun H.dom := fun q hq => by
  have h0 : ContDiff ℝ ∞ H.coord := contDiff_bendMap.comp (by unfold place; fun_prop)
  exact ((halfMap_area H.radius_pos.ne' H.bend.v₁_pos
    (p := (H.shear (H.coord q).1 (H.coord q).2, (H.coord q).2)) (H.height_lt hq).2.1).1.comp q
    ((H.shear_contDiff.comp ((contDiff_fst.comp h0).prodMk (contDiff_snd.comp h0))).prodMk
      (contDiff_snd.comp h0)).contDiffAt).contDiffWithinAt

/-- The chart separates points. -/
theorem injOn : InjOn H.toFun H.dom := fun q hq q' hq' e => by
  have e' := injOn_halfMap H.radius_pos.ne' H.sign_ne_zero H.bend.v₁_pos
    (x₁ := (H.shear (H.coord q).1 (H.coord q).2, (H.coord q).2)) (H.height_lt hq).2.1
    (x₂ := (H.shear (H.coord q').1 (H.coord q').2, (H.coord q').2)) (H.height_lt hq').2.1 e
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e'
  simp only at e1 e2
  rw [← e2] at e1
  have e3 := H.bend.injOn hq.1 hq'.1 (Prod.ext ((H.shear_deriv _).1.injective e1) e2)
  obtain ⟨e4, e5⟩ := Prod.ext_iff.1 e3
  exact Prod.ext (H.strictMono_place.injective e4) e5

/-- The chart has the orientation of the sign. -/
theorem area_pos (hq : q ∈ H.dom) :
    0 < σ * area (fderiv ℝ H.toFun q (1, 0)) (fderiv ℝ H.toFun q (0, 1)) := by
  set g : ℝ × ℝ → ℝ × ℝ := fun p => (H.shear p.1 p.2, p.2) with hg
  have hgs : ContDiff ℝ ∞ g := H.shear_contDiff.prodMk contDiff_snd
  have haff : HasFDerivAt (fun p : ℝ × ℝ => (H.place p.1, p.2))
      ((H.width • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    ((hasFDerivAt_fst.const_mul H.width).sub_const H.left).prodMk hasFDerivAt_snd
  have hb := ((contDiff_bendMap (v₁ := H.v₁) (v₂ := H.v₂) (w := H.w) (a := H.slope)
    (δ := H.shift)).differentiable (by simp) (H.place q.1, q.2)).hasFDerivAt
  have hcoord : HasFDerivAt H.coord _ q := hb.comp q haff
  have hgd := (hgs.differentiable (by simp) (H.coord q)).hasFDerivAt
  obtain ⟨hs, M, hM, harea⟩ := halfMap_area (c := c) (σ := σ) H.radius_pos.ne' H.bend.v₁_pos
    (p := g (H.coord q)) (H.height_lt hq).2.1
  have hQ : HasFDerivAt H.toFun _ q :=
    (hs.differentiableAt (by simp)).hasFDerivAt.comp q (hgd.comp q hcoord)
  rw [hQ.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  rw [harea, pairDet_map (fderiv ℝ g (H.coord q)),
    pairDet_map (fderiv ℝ (bendMap H.v₁ H.v₂ H.w H.slope H.shift) (H.place q.1, q.2))]
  have hdet : 0 < pairDet (fderiv ℝ g (H.coord q) (1, 0)) (fderiv ℝ g (H.coord q) (0, 1)) := by
    obtain ⟨dS, hdS, hdS'⟩ := (H.shear_deriv (H.coord q).2).2 (H.coord q).1
    have g1 : HasDerivAt (fun y => g (y, (H.coord q).2)) (fderiv ℝ g (H.coord q) (1, 0))
        (H.coord q).1 :=
      hgd.comp_hasDerivAt (H.coord q).1 (f := fun y => (y, (H.coord q).2))
        (HasDerivAt.prodMk (hasDerivAt_id _) (hasDerivAt_const _ _))
    have g2 : HasDerivAt (fun y => g ((H.coord q).1, y)) (fderiv ℝ g (H.coord q) (0, 1))
        (H.coord q).2 :=
      hgd.comp_hasDerivAt (H.coord q).2 (f := fun y => ((H.coord q).1, y))
        (HasDerivAt.prodMk (hasDerivAt_const _ _) (hasDerivAt_id _))
    have f1 : HasDerivAt (fun y => H.shear y (H.coord q).2) (fderiv ℝ g (H.coord q) (1, 0)).1
        (H.coord q).1 :=
      (g1.hasFDerivAt.fst).hasDerivAt.congr_deriv (by simp)
    have f2 : HasDerivAt (fun _ : ℝ => (H.coord q).2) (fderiv ℝ g (H.coord q) (1, 0)).2
        (H.coord q).1 :=
      (g1.hasFDerivAt.snd).hasDerivAt.congr_deriv (by simp)
    have f3 : HasDerivAt (fun y : ℝ => y) (fderiv ℝ g (H.coord q) (0, 1)).2 (H.coord q).2 :=
      (g2.hasFDerivAt.snd).hasDerivAt.congr_deriv (by simp)
    have e11 := f1.unique hdS'
    have e12 := f2.unique (hasDerivAt_const (H.coord q).1 (H.coord q).2)
    have e22 := f3.unique (hasDerivAt_id' (H.coord q).2)
    simp only [pairDet, e11, e12, e22]
    linarith
  have hone : pairDet
      (((H.width • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (1, 0))
      (((H.width • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 1)) =
        H.width := by simp [pairDet]
  rw [hone, ← mul_assoc σ, ← mul_assoc σ, ← sq, H.sign, one_mul]
  exact mul_pos hM (mul_pos hdet (mul_pos (H.bend.det_pos hq.1) H.width_pos))

/-- Left of the line the top is on the circle and what is below it in the disc. -/
theorem dist_left (hq : q ∈ H.dom) (hx : q.1 ≤ H.line) :
    (q.2 ≤ 1 → dist (H.toFun q) c ≤ r) ∧ (q.2 < 1 → dist (H.toFun q) c < r) ∧
      (q.2 = 1 → dist (H.toFun q) c = r) := by
  obtain ⟨-, -, h2, h3⟩ := H.height_lt hq
  have := fun h => dist_discMap_le (c := c) (φ := σ * (Real.pi / 2)) H.radius_pos H.sign
    (w := ((1 - (H.coord q).2) ^ 2 * H.shear (H.place q.1) (H.coord q).2, (H.coord q).2)) h
  rw [(H.apply_left hq hx).2.2]
  refine ⟨fun h => (this (h2 h)).1, fun h => (this (h2 h.le)).2.1 (h3 h), fun h => ?_⟩
  refine (this (h2 h.le)).2.2 ?_
  show (bendMap H.v₁ H.v₂ H.w H.slope H.shift (H.place q.1, q.2)).2 = 0
  rw [bendMap_snd_of_ge (p := (H.place q.1, q.2)) (show 3 / 4 ≤ q.2 by linarith), h, sub_self,
    mul_zero]

/-- The chart lies over the depths less than `τ` in a ball. -/
theorem mapsTo_foldDomain {R τ : ℝ} (hτ : 0 < τ) (hτr : 2 * r * H.reach ≤ τ) (hR : 0 < R)
    (hball : τ ^ 2 + r ^ 2 * (1 + 8 * H.shift) ^ 2 + 32 * H.shift * r ^ 2 < R ^ 2) :
    MapsTo H.toFun H.dom (foldDomain c R τ) := by
  intro q hq
  obtain ⟨hT2, hT1, -, -⟩ := H.height_lt hq
  have hδ := H.bend.δ_pos
  have hr := H.radius_pos
  rcases le_or_gt q.1 H.line with hx | hx
  · refine ⟨?_, lt_of_lt_of_le (neg_neg_of_pos hτ) ?_⟩
    · rw [mem_ball, (H.apply_left hq hx).2.2]
      refine (pow_lt_pow_iff_left₀ dist_nonneg hR.le two_ne_zero).1 ?_
      rcases le_or_gt (H.coord q).2 0 with h0 | h0
      · have h := (dist_discMap_le (c := c) (φ := σ * (Real.pi / 2)) hr H.sign
          (w := ((1 - (H.coord q).2) ^ 2 * H.shear (H.place q.1) (H.coord q).2,
            (H.coord q).2)) h0).1
        have h' := pow_le_pow_left₀ dist_nonneg h 2
        nlinarith [sq_nonneg τ, sq_nonneg r, mul_pos hδ (pow_pos hr 2)]
      · have h3 := (dist_sq_discMap_mem (c := c) (r := r) (φ := σ * (Real.pi / 2)) H.sign
          (w := ((1 - (H.coord q).2) ^ 2 * H.shear (H.place q.1) (H.coord q).2, (H.coord q).2))
          (by rw [abs_of_pos h0]; linarith [H.bend.δ_le])).2
        rw [abs_of_pos h0] at h3
        nlinarith [sq_nonneg τ, sq_nonneg r, mul_pos hδ (pow_pos hr 2)]
    · rcases hx.lt_or_eq with h | h
      · exact ((H.apply_sides hq).1 h).le
      · exact ((H.apply_sides hq).2.1 h).ge
  · obtain ⟨h0, hp, -⟩ := H.apply_right hq hx.le
    obtain ⟨g0, g1⟩ := halfScale_mem (v₁ := H.v₁) (H.coord q)
    set a := (halfShape H.v₁ (H.coord q)).1 with ha
    set b := (halfShape H.v₁ (H.coord q)).2 with hb
    have hA : a < H.reach := (mul_le_of_le_one_right h0 g1).trans_lt (H.coord_lt_reach hq)
    have hA0 : 0 ≤ a := mul_nonneg h0 g0.le
    have hb0 : 0 ≤ b := mul_nonneg g0.le (inv_nonneg.2 (by linarith))
    have hb1 : b ≤ 1 + 4 * H.shift := by
      refine (mul_le_of_le_one_left (inv_nonneg.2 (by linarith)) g1).trans ?_
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith [H.bend.δ_le]
    refine ⟨?_, show -τ < H.toFun q 0 by
      rw [H.apply_right_zero hq hx.le, ← ha]
      nlinarith [mul_pos two_pos hr]⟩
    rw [mem_ball]
    refine (pow_lt_pow_iff_left₀ dist_nonneg hR.le two_ne_zero).1 ?_
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, (H.apply_right hq hx.le).2.2,
      halfMap_zero, halfMap_one, ← ha, ← hb, neg_sq,
      show (σ * r * (1 - 2 * b)) ^ 2 = σ ^ 2 * (r ^ 2 * (1 - 2 * b) ^ 2) by ring, H.sign, one_mul]
    have h1 : (1 - 2 * b) ^ 2 ≤ (1 + 8 * H.shift) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have h2 : (2 * r * a) ^ 2 ≤ τ ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      nlinarith
    nlinarith [sq_nonneg r, mul_le_mul_of_nonneg_left h1 (sq_nonneg r), mul_pos hδ (pow_pos hr 2)]

/-- Where the perpendicular through the centre is. -/
theorem axis (hq : q ∈ H.dom) (hx : H.line < q.1) (hq2 : -1 ≤ q.2) (hz : H.toFun q 1 = c 1) :
    -1 ≤ (H.coord q).2 ∧ H.place q.1 ≤ H.w := by
  have e := H.apply_right_one hq hx.le
  rw [hz, sub_self, eq_comm, mul_eq_zero,
    or_iff_right (mul_ne_zero H.sign_ne_zero H.radius_pos.ne')] at e
  have ht1 : 0 < 1 - (H.coord q).2 := sub_pos.2 (H.height_lt hq).2.1
  have e' : 2 * halfScale H.v₁ (H.coord q) = 1 - (H.coord q).2 := by
    have e0 : 1 - 2 * (halfScale H.v₁ (H.coord q) * (1 - (H.coord q).2)⁻¹) = 0 := e
    field_simp at e0
    linarith
  refine ⟨by linarith [(halfScale_mem (v₁ := H.v₁) (H.coord q)).2], not_lt.1 fun hw => ?_⟩
  have h1 := (H.bend.fst_mem (p := (H.place q.1, q.2)) ⟨hq.1.2.1.le, hq.1.2.2.le⟩).1.1
  have hv : H.v₁ ≤ (H.coord q).1 := by
    show H.v₁ ≤ (bendMap _ _ _ _ _ _).1
    linarith [H.bend.v₁_lt, H.bend.v₂_lt, H.bend.δ_small, H.bend.δ_pos]
  have : halfScale H.v₁ (H.coord q) = 1 := by
    simp [halfScale, halfWeight_of_ge H.bend.v₁_pos hv]
  have hlt : -1 < (H.coord q).2 := H.bend.neg_one_lt_snd hq.1 hw hq2
  linarith

/-- The vertical at the bottom runs along the perpendicular. -/
theorem apply_leg {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) (1 / 4)) :
    H.toFun (H.leg, t) 1 = c 1 ∧
      H.toFun (H.leg, t) 0 = -(2 * r * (H.w + H.shift * (1 - t))) := by
  have hB := H.bend
  have hpl : H.place H.leg = H.w := H.place_div H.w
  have hU : (H.leg, t) ∈ H.dom := H.columnRect_subset
    ⟨⟨H.line_mem.1.le.trans H.leg_mem.1.le, H.leg_mem.2.le⟩, ht.1, by linarith [ht.2]⟩
  have hM : H.coord (H.leg, t) = (H.w + H.shift * (1 - t), -1) := by
    refine Prod.ext ?_ ?_
    · simp [coord, hpl, bendMap, hB.step_of_ge hB.v₂_lt.le]
    · show (bendMap _ _ _ _ _ (H.place H.leg, t)).2 = -1
      rw [hpl, (hB.snd_of_le (p := (H.w, t)) ht.2).2 hB.v₂_lt.le]
      ring
  have hge : H.v₁ ≤ H.w + H.shift * (1 - t) := by
    nlinarith [hB.v₁_lt, hB.v₂_lt, hB.δ_pos, ht.2]
  have hs := halfShape_of_ge hB.v₁_pos (p := (H.w + H.shift * (1 - t), (-1 : ℝ))) hge
  refine ⟨?_, ?_⟩
  · have h := H.apply_right_one hU H.leg_mem.1.le
    rw [hM, hs] at h
    norm_num at h
    linarith
  · rw [H.apply_right_zero hU H.leg_mem.1.le, hM, hs]

/-- **The points below the line which are covered**, in the coordinates `a`, `b`. -/
theorem exists_eq {z : Plane} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hza : z 0 = -(2 * r * a))
    (hzb : z 1 - c 1 = σ * r * (1 - 2 * b)) (hup : b * (1 + (a / b) ^ 2) < 1)
    (hcase : (a * (1 + (a / b) ^ 2) < H.v₁ ∧ b⁻¹ < 2 + H.slope * (H.w - H.v₁)) ∨
      (b = 1 / 2 ∧ a < H.w + H.shift)) :
    ∃ q, q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧ H.toFun q = z ∧
      (a = 0 → q.1 = H.line) ∧ (0 < a → H.line < q.1) := by
  have hB := H.bend
  obtain ⟨⟨V, t⟩, hshape, hV, hT, hVa⟩ := exists_halfShape_eq hB.v₁_pos ha hb
  have ht0 : 0 < 1 - t := inv_pos.1 (hb.trans_le hT.1)
  have ht1 : t < 0 := by linarith [(inv_lt_one₀ ht0).1 (hT.2.trans_lt hup)]
  have hVlt : V < H.w + H.shift := by
    rcases lt_or_ge V H.v₁ with h | h
    · linarith [hB.v₁_lt, hB.v₂_lt, hB.δ_pos]
    · rw [show V = a from hVa h]
      rcases hcase with ⟨h', -⟩ | ⟨-, h'⟩
      · linarith [hV.2, show V = a from hVa h]
      · exact h'
  have hbot : ∀ v, v + H.shift * Real.smoothStep H.v₁ H.v₂ v = V →
      -(1 + H.slope * (H.w - v)) < t := by
    intro v hv
    have hvV : v ≤ V := by
      linarith [mul_nonneg hB.δ_pos.le (bendStep_mem H.v₁ H.v₂ v).1]
    have h2 : 1 - t ≤ b⁻¹ := (le_inv_comm₀ hb ht0).1 hT.1
    rcases hcase with ⟨h, h'⟩ | ⟨h, -⟩
    · have h1 : H.slope * (H.w - H.v₁) ≤ H.slope * (H.w - v) :=
        mul_le_mul_of_nonneg_left (by linarith [hV.2]) hB.a_pos.le
      linarith
    · have hvw : v < H.w := not_le.1 fun hge => by
        rw [hB.step_of_ge (hB.v₂_lt.le.trans hge), mul_one] at hv
        linarith
      rw [h, show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num] at h2
      nlinarith [mul_pos hB.a_pos (sub_pos.2 hvw)]
  obtain ⟨⟨v, s⟩, hbend, hvI, hsI, hslt⟩ := hB.exists_eq ht1.le hbot
  have hV0 : 0 ≤ V := ha.trans hV.1
  have hv0 : 0 ≤ v := not_lt.1 fun hneg => by
    have h := hB.fst_of_le (p := (v, s)) (show v ≤ H.v₁ by linarith [hB.v₁_pos])
    rw [hbend] at h
    linarith [show V = v from h]
  set x := (H.left + v) / H.width with hx
  have hpx : H.place x = v := H.place_div v
  have hxI : x ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (by linarith [H.left_pos]) H.width_pos, ?_⟩
    rw [hx, div_lt_one H.width_pos, width]
    linarith [hvI.2, H.shift_lt]
  have hU : (x, s) ∈ H.dom :=
    H.columnRect_subset ⟨⟨hxI.1.le, hxI.2.le⟩, by linarith [hsI.1], by linarith [hsI.2]⟩
  have hM : H.coord (x, s) = (V, t) := by rw [coord, hpx]; exact hbend
  have hℓx : H.line ≤ x := not_lt.1 fun h => by
    linarith [(H.place_sign x).1.2 h]
  have hQ : H.toFun (x, s) = z := by
    refine PiLp.ext fun i => ?_
    fin_cases i
    · show H.toFun (x, s) 0 = z 0
      rw [H.apply_right_zero hU hℓx, hM, hshape, hza]
    · show H.toFun (x, s) 1 = z 1
      have h := H.apply_right_one hU hℓx
      rw [hM, hshape] at h
      linarith
  refine ⟨(x, s), ⟨hxI, hsI.1, hslt ht1⟩, hQ, fun h0 => ?_, fun h0 => ?_⟩
  · rcases hℓx.lt_or_eq with h | h
    · have h' := (H.apply_sides hU).2.2 h
      rw [hQ, hza, h0, mul_zero, neg_zero] at h'
      exact absurd h' (lt_irrefl 0)
    · exact h.symm
  · refine lt_of_le_of_ne hℓx fun h => ?_
    have h' := (H.apply_sides hU).2.1 h.symm
    rw [hQ, hza, neg_eq_zero, mul_eq_zero] at h'
    rcases h' with h' | h'
    · linarith [H.radius_pos]
    · linarith

/-- Near the top the chart keeps off the band below the line. -/
theorem notMem_foldBand_top {rb θ τ : ℝ} (hq : q ∈ columnRect) (hx : H.line < q.1)
    (hq2 : 3 / 4 ≤ q.2) (hrb : (1 + rb / r) * (1 + 16 * H.reach ^ 2) * (1 + H.shift) < 2)
    (hrb0 : 0 < rb) : H.toFun q ∉ foldBand c rb θ τ := fun hband => by
  have hU := H.columnRect_subset hq
  have hδ := H.bend.δ_pos
  have hT : (H.coord q).2 = H.shift * (q.2 - 1) := bendMap_snd_of_ge hq2
  obtain ⟨h0, hp, -⟩ := H.apply_right hU hx.le
  have hk := H.coord_lt_reach hU
  have hT1 : 0 < 1 - (H.coord q).2 := sub_pos.2 (H.height_lt hU).2.1
  have hT2 : 1 - (H.coord q).2 ≤ 1 + H.shift := by
    rw [hT]
    nlinarith
  have hg : (1 + 16 * H.reach ^ 2)⁻¹ ≤ halfScale H.v₁ (H.coord q) := by
    obtain ⟨hw0, hw1⟩ := halfWeight_mem (v₁ := H.v₁) (H.coord q).1
    refine inv_anti₀ ?_ ?_
    · have := mul_nonneg hw0 (sq_nonneg ((H.coord q).1 * (1 - (H.coord q).2)))
      linarith
    · have h4 : (H.coord q).1 * (1 - (H.coord q).2) ≤ 4 * H.reach := by
        nlinarith [H.bend.δ_le]
      have := pow_le_pow_left₀ (mul_nonneg h0 hT1.le) h4 2
      have := mul_le_of_le_one_left (sq_nonneg ((H.coord q).1 * (1 - (H.coord q).2))) hw1
      nlinarith
  set b := (halfShape H.v₁ (H.coord q)).2 with hb
  have hbig : (1 + rb / r) / 2 < b := by
    refine lt_of_lt_of_le ?_ (show (1 + 16 * H.reach ^ 2)⁻¹ * (1 + H.shift)⁻¹ ≤ b from
      mul_le_mul hg ((inv_le_inv₀ (by linarith) hT1).2 hT2) (by positivity) (halfScale_mem _).1.le)
    rw [← mul_inv, inv_eq_one_div, lt_div_iff₀ (by positivity)]
    linarith
  have habs : rb < |H.toFun q 1 - c 1| := by
    rw [H.apply_right_one hU hx.le, abs_mul, abs_mul, abs_of_pos H.radius_pos, H.abs_sign, one_mul,
      ← hb, abs_sub_comm, mul_comm, ← div_lt_iff₀ H.radius_pos]
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  rcases hband.2 with hz | ⟨-, hz⟩
  · rw [hz, sub_self, abs_zero] at habs
    linarith
  · linarith

/-- Near the bottom only the perpendicular of the band figure is met, on its vertical. -/
theorem eq_leg_of_mem_foldBand {rb θ τ : ℝ} (hq : q ∈ columnRect) (hx : H.line < q.1)
    (hq2 : q.2 ≤ 1 / 4) (hθτ : θ * τ < 2 * r * H.v₁) (hrb : rb < r)
    (hdeep : 2 * r ≤ (r - rb) * (2 + H.slope * (H.w - H.v₁)))
    (hband : H.toFun q ∈ foldBand c rb θ τ) : q.1 = H.leg := by
  have hU := H.columnRect_subset hq
  have hT := (H.bend.snd_of_le (p := (H.place q.1, q.2)) hq2).1
  rcases hband.2 with hz | ⟨hz, hzw⟩
  · obtain ⟨h1, h2⟩ := H.axis hU hx hq.2.1 hz
    refine H.strictMono_place.injective ?_
    rw [leg, H.place_div]
    refine le_antisymm h2 (not_lt.1 fun hlt => ?_)
    have : (H.coord q).2 ≤ -(1 + H.slope * (H.w - H.place q.1)) := hT
    linarith [mul_pos H.bend.a_pos (sub_pos.2 hlt)]
  · exfalso
    obtain ⟨h0, -, -⟩ := H.apply_right hU hx.le
    obtain ⟨g0, g1⟩ := halfScale_mem (v₁ := H.v₁) (H.coord q)
    rw [H.apply_right_zero hU hx.le] at hz
    have hr := H.radius_pos
    have hV : (H.coord q).1 < H.v₁ := not_le.1 fun hge => by
      rw [halfShape_of_ge H.bend.v₁_pos hge] at hz
      nlinarith
    have hvV := (H.bend.fst_mem (p := (H.place q.1, q.2)) ⟨hU.1.2.1.le, hU.1.2.2.le⟩).2.1
      (show q.2 ≤ 1 by linarith)
    have hpl : H.place q.1 < H.v₁ := lt_of_le_of_lt hvV hV
    set A := 2 + H.slope * (H.w - H.v₁) with hA
    have hA0 : 0 < A := by
      nlinarith [H.bend.a_pos, H.bend.v₁_lt, H.bend.v₂_lt]
    have hT3 : A < 1 - (H.coord q).2 := by
      have : (H.coord q).2 ≤ -(1 + H.slope * (H.w - H.place q.1)) := hT
      nlinarith [mul_lt_mul_of_pos_left hpl H.bend.a_pos]
    set b := (halfShape H.v₁ (H.coord q)).2 with hb
    have hbA : b * A < 1 := by
      have hb1 : b ≤ (1 - (H.coord q).2)⁻¹ :=
        mul_le_of_le_one_left (inv_nonneg.2 (hA0.le.trans hT3.le)) g1
      calc b * A ≤ (1 - (H.coord q).2)⁻¹ * A := by gcongr
        _ < 1 := by rw [inv_mul_lt_iff₀ (hA0.trans hT3)]; linarith
    rw [H.apply_right_one hU hx.le, abs_mul, abs_mul, abs_of_pos hr, H.abs_sign, one_mul,
      ← hb] at hzw
    have h7 := mul_le_mul_of_nonneg_left (le_abs_self (1 - 2 * b)) hr.le
    nlinarith [mul_lt_mul_of_pos_left hbA (mul_pos two_pos hr)]

end HalfChart

end DefectTQFT.FRS

end
