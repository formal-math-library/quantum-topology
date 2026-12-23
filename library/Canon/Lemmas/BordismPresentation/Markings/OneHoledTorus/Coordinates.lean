/-
Coordinates which close the standard pair of pants up to the one-holed torus.
-/
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Straighten
import Canon.Lemmas.Surface.PantsSurface

/-!
# From the pair of pants to the one-holed torus

The Möbius map with fixed points `± √3 / 2` carries the two holes of the standard pair of pants
to concentric circles, symmetric under the inversion of the unit circle.  The two polar
coordinates of the image, the radius rescaled so that both holes lie over `-1`, give a map to
the torus which closes the pair of pants up to the one-holed torus, lowest point to lowest
point.  After the straightening the seam between the holes is the circle `w = i`.

## Main definitions

* `BordismPresentation.OneHoledTorus.chart`: the map.
* `BordismPresentation.OneHoledTorus.back`: its inverse off the curve.

## Main results

* `BordismPresentation.OneHoledTorus.level_chart`, `chart_fst_eq_iff`: the boundary and the
  curve.
* `BordismPresentation.OneHoledTorus.back_chart`, `chart_back`: the bijection off the curve.
* `BordismPresentation.OneHoledTorus.image_chart_seam`: the seam between the holes.
-/

open Set Function Metric Surface Surface.Planar

noncomputable section

namespace BordismPresentation.OneHoledTorus

/-- `|z|² + 3/4`. -/
def weight (z : ℂ) : ℝ :=
  z.re ^ 2 + z.im ^ 2 + 3 / 4

/-- `|z² - 3/4|`, the product of the distances to the two fixed points. -/
def spread (z : ℂ) : ℝ :=
  √(weight z ^ 2 - 3 * z.re ^ 2)

theorem mem_holedDisc_iff {z : ℂ} :
    z ∈ holedDisc 2 pantsHoles ↔ weight z ≤ 19 / 4 ∧ 2 * |z.re| ≤ weight z := by
  have e : 2 * |z.re| ≤ weight z ↔ 2 * z.re ≤ weight z ∧ -(2 * z.re) ≤ weight z := by
    rcases abs_choice z.re with h | h <;> rw [h] <;> unfold weight <;>
      exact ⟨fun h' => ⟨by nlinarith [le_abs_self z.re, neg_abs_le z.re],
        by nlinarith [le_abs_self z.re, neg_abs_le z.re]⟩, fun h' => by linarith [h'.1, h'.2]⟩
  have hs : ∀ (c : ℂ) (r : ℝ), 0 ≤ r → (dist z c ≤ r ↔
      (z.re - c.re) * (z.re - c.re) + (z.im - c.im) * (z.im - c.im) ≤ r ^ 2) := fun c r hr => by
    rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr, Complex.sq_norm, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im]
  have hs' : ∀ (c : ℂ) (r : ℝ), 0 ≤ r → (dist z c < r ↔
      (z.re - c.re) * (z.re - c.re) + (z.im - c.im) * (z.im - c.im) < r ^ 2) := fun c r hr => by
    rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hr, Complex.sq_norm, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im]
  simp only [holedDisc, mem_sdiff, mem_closedBall, pantsHoles, Finset.mem_insert,
    Finset.mem_singleton, mem_iUnion, mem_ball, exists_prop, not_exists, not_and, forall_eq_or_imp,
    forall_eq, e]
  rw [hs 0 2 (by norm_num), hs' _ _ (by norm_num), hs' _ _ (by norm_num)]
  simp [weight]
  constructor
  · rintro ⟨h, hl, hr⟩
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨h, hr, hl⟩
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- The points of the closed model. -/
theorem weight_bounds {z : ℂ} (hz : z ∈ holedDisc 2 pantsHoles) :
    3 / 4 ≤ weight z ∧ weight z ≤ 19 / 4 ∧ 2 * |z.re| ≤ weight z :=
  ⟨by unfold weight; nlinarith, (mem_holedDisc_iff.1 hz).1, (mem_holedDisc_iff.1 hz).2⟩

theorem spread_sq {z : ℂ} (hz : z ∈ holedDisc 2 pantsHoles) :
    spread z ^ 2 = weight z ^ 2 - 3 * z.re ^ 2 := by
  obtain ⟨h0, -, h⟩ := weight_bounds hz
  refine Real.sq_sqrt ?_
  nlinarith [sq_abs z.re, abs_nonneg z.re]

theorem weight_le_spread {z : ℂ} (hz : z ∈ holedDisc 2 pantsHoles) :
    weight z ≤ 2 * spread z := by
  obtain ⟨h0, -, h⟩ := weight_bounds hz
  have h' := spread_sq hz
  have hn : 0 ≤ spread z := Real.sqrt_nonneg _
  nlinarith [sq_abs z.re, abs_nonneg z.re]

theorem spread_pos {z : ℂ} (hz : z ∈ holedDisc 2 pantsHoles) : 0 < spread z := by
  have := weight_le_spread hz
  have := (weight_bounds hz).1
  linarith

theorem spread_le_weight {z : ℂ} (hz : z ∈ holedDisc 2 pantsHoles) : spread z ≤ weight z := by
  have h' := spread_sq hz
  have := (weight_bounds hz).1
  nlinarith [spread_pos hz, sq_nonneg z.re]

/-- The rescaled radius of the image, between `2` and `4`, with `4` on the holes. -/
def radial (z : ℂ) : ℝ :=
  2 * weight z / spread z

theorem radial_bounds {z : ℂ} (hz : z ∈ holedDisc 2 pantsHoles) :
    2 ≤ radial z ∧ radial z ≤ 4 := by
  have h := spread_pos hz
  rw [radial, le_div_iff₀ h, div_le_iff₀ h]
  constructor <;> linarith [weight_le_spread hz, spread_le_weight hz]

/-- The first coordinate before the straightening. -/
def rawU (z : ℂ) : ℂ :=
  ⟨3 - radial z, 2 * √3 * z.re * √(4 - radial z) / (spread z * √(radial z + 2))⟩

/-- The second coordinate before the straightening. -/
def rawW (z : ℂ) : ℂ :=
  ⟨(weight z - 3 / 2) / spread z, -(√3 * z.im) / spread z⟩

theorem norm_raw {z : ℂ} (hz : z ∈ holedDisc 2 pantsHoles) : ‖rawU z‖ = 1 ∧ ‖rawW z‖ = 1 := by
  have hN := spread_pos hz
  obtain ⟨h2, h4⟩ := radial_bounds hz
  have hsq := spread_sq hz
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor <;> rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
  · simp only [rawU]
    have e1 : √(4 - radial z) ^ 2 = 4 - radial z := Real.sq_sqrt (by linarith)
    have e2 : √(radial z + 2) ^ 2 = radial z + 2 := Real.sq_sqrt (by linarith)
    have hq : 12 * z.re ^ 2 = spread z ^ 2 * (radial z ^ 2 - 4) := by
      rw [radial]
      field_simp
      linear_combination 4 * hsq
    have hne : spread z * √(radial z + 2) ≠ 0 :=
      mul_ne_zero hN.ne' (Real.sqrt_pos.2 (by linarith)).ne'
    rw [← sq, ← sq, div_pow, mul_pow, mul_pow, mul_pow, mul_pow, h3, e1, e2]
    field_simp [show radial z + 2 ≠ 0 by linarith]
    linear_combination (4 - radial z) * hq
  · simp only [rawW]
    field_simp
    rw [h3]
    unfold weight at hsq ⊢
    linear_combination (-4) * hsq

/-- A point of the torus from two complex numbers, the base point if they are not on the unit
circle. -/
def toPair (u w : ℂ) : Circle × Circle :=
  open Classical in
  if h : ‖u‖ = 1 ∧ ‖w‖ = 1 then
    (⟨u, mem_sphere_zero_iff_norm.2 h.1⟩, ⟨w, mem_sphere_zero_iff_norm.2 h.2⟩) else 1

theorem coords_toPair {u w : ℂ} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    coords (toPair u w) = (u, w) := by
  rw [toPair, dif_pos ⟨hu, hw⟩]
  rfl

/-- The coordinates of a point of the pair of pants in the torus, before the straightening. -/
def raw (z : ℂ) : Circle × Circle :=
  toPair (rawU z) (rawW z)

theorem coords_raw {z : ℂ} (hz : z ∈ holedDisc 2 pantsHoles) : coords (raw z) = (rawU z, rawW z) :=
  coords_toPair (norm_raw hz).1 (norm_raw hz).2

theorem level_raw {z : ℂ} (hz : z ∈ holedDisc 2 pantsHoles) :
    level (coords (raw z)) = 12 * (19 / 4 - weight z) / spread z := by
  have hN := spread_pos hz
  rw [coords_raw hz]
  simp only [level, rawU, rawW, radial]
  field_simp
  ring

theorem straighten_level_iff (p : Circle × Circle) :
    (0 ≤ level (coords p) → 0 ≤ level (coords (straighten p))) ∧
      (level (coords (straighten p)) = 0 ↔ level (coords p) = 0) := by
  rcases straighten_level p with h | ⟨h1, h2⟩
  · rw [h]; exact ⟨id, Iff.rfl⟩
  · exact ⟨fun _ => h2.le, ⟨fun h => absurd h h2.ne', fun h => absurd h h1.ne'⟩⟩

/-- The base point of the surface. -/
def basePoint : Body :=
  ⟨(-1, Complex.I), torusEqn_eq_zero.2 ⟨by simp, by simp⟩, by norm_num [level]⟩

/-- The point of the surface over a point of the torus, the base point off the surface. -/
def ofTorus (p : Circle × Circle) : Body :=
  open Classical in
  if h : 0 ≤ level (coords p) then
    ⟨coords p, torusEqn_eq_zero.2 ⟨Circle.norm_coe _, Circle.norm_coe _⟩, h⟩
  else basePoint

theorem toTorus_ofTorus {p : Circle × Circle} (h : 0 ≤ level (coords p)) :
    toTorus (ofTorus p) = p := by
  rw [ofTorus, dif_pos h]
  rfl

/-- The map of the closed pair of pants onto the one-holed torus. -/
def chart (z : ℂ) : Body :=
  ofTorus (straighten (raw z))

theorem level_straighten_raw_nonneg {z : ℂ} (hz : z ∈ holedDisc 2 pantsHoles) :
    0 ≤ level (coords (straighten (raw z))) := by
  refine (straighten_level_iff _).1 ?_
  rw [level_raw hz]
  have := (weight_bounds hz).2.1
  exact div_nonneg (by linarith) (spread_pos hz).le

theorem toTorus_chart {z : ℂ} (hz : z ∈ holedDisc 2 pantsHoles) :
    toTorus (chart z) = straighten (raw z) :=
  toTorus_ofTorus (level_straighten_raw_nonneg hz)

/-- The boundary is the image of the outer circle. -/
theorem level_chart {z : ℂ} (hz : z ∈ holedDisc 2 pantsHoles) :
    level (chart z : ℂ × ℂ) = 0 ↔ weight z = 19 / 4 := by
  rw [← coords_toTorus, toTorus_chart hz, (straighten_level_iff _).2, level_raw hz,
    div_eq_zero_iff, or_iff_left (spread_pos hz).ne', mul_eq_zero, or_iff_right (by norm_num),
    sub_eq_zero, eq_comm]

theorem chart_fst {z : ℂ} (hz : z ∈ holedDisc 2 pantsHoles) :
    (chart z : ℂ × ℂ).1 = rawU z := by
  rw [← coords_toTorus, toTorus_chart hz]
  show ((straighten (raw z)).1 : ℂ) = _
  rw [straighten_fst]
  exact congrArg Prod.fst (coords_raw hz)

/-- The holes are the part over `-1`. -/
theorem chart_fst_eq_iff {z : ℂ} (hz : z ∈ holedDisc 2 pantsHoles) :
    (chart z : ℂ × ℂ).1 = -1 ↔ weight z = 2 * |z.re| := by
  rw [chart_fst hz]
  have hN := spread_pos hz
  have h4 : radial z = 4 ↔ weight z = 2 * |z.re| := by
    rw [radial, div_eq_iff hN.ne']
    have hsq := spread_sq hz
    have ha := sq_abs z.re
    have := (weight_bounds hz).1
    constructor <;> intro h
    · nlinarith [abs_nonneg z.re]
    · nlinarith
  refine ⟨fun h => h4.1 ?_, fun h => ?_⟩
  · have := congrArg Complex.re h
    simp [rawU] at this
    linarith
  · apply Complex.ext <;> simp [rawU, h4.2 h]; norm_num

/-- The inverse off the curve. -/
def back (p : Circle × Circle) : ℂ :=
  let o := straighten.symm p
  let q := 3 - (o.1 : ℂ).re
  let N := 3 / (q - 2 * (o.2 : ℂ).re)
  ⟨(o.1 : ℂ).im * N * √(q + 2) / (2 * √3 * √(4 - q)), -(N * (o.2 : ℂ).im) / √3⟩

theorem back_chart {z : ℂ} (hz : z ∈ holedDisc 2 pantsHoles) (hne : weight z ≠ 2 * |z.re|) :
    back (toTorus (chart z)) = z := by
  have hN := spread_pos hz
  obtain ⟨h2, h4⟩ := radial_bounds hz
  have hlt : radial z < 4 := by
    refine lt_of_le_of_ne h4 fun e => hne ((chart_fst_eq_iff hz).1 ?_)
    rw [chart_fst hz]
    apply Complex.ext <;> simp [rawU, e] <;> norm_num
  have hs4 : 0 < √(4 - radial z) := Real.sqrt_pos.2 (by linarith)
  have hs2 : 0 < √(radial z + 2) := Real.sqrt_pos.2 (by linarith)
  have hs3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hb : 3 / (radial z - 2 * ((weight z - 3 / 2) / spread z)) = spread z := by
    rw [radial]
    field_simp
    ring
  have hc := coords_raw hz
  simp only [coords, Prod.mk.injEq] at hc
  simp only [back, toTorus_chart hz, Homeomorph.symm_apply_apply, hc.1, hc.2, rawU, rawW,
    sub_sub_cancel, hb]
  apply Complex.ext
  · show _ / _ = z.re
    field_simp
  · show _ / _ = z.im
    field_simp

/-- The data of the inverse. -/
theorem back_spec {p : Circle × Circle} (hl : 0 ≤ level (coords p)) (hne : (p.1 : ℂ) ≠ -1) :
    back p ∈ holedDisc 2 pantsHoles ∧ weight (back p) ≠ 2 * |(back p).re| ∧
      raw (back p) = straighten.symm p := by
  set o := straighten.symm p with ho
  have hl' : 0 ≤ level (coords o) := by
    rcases straighten_level o with h | ⟨h, -⟩
    · rw [ho, Homeomorph.apply_symm_apply] at h
      rw [ho, ← h]
      exact hl
    · exact h.le
  have hu := circle_re_im o.1
  have hw := circle_re_im o.2
  obtain ⟨hr1, hr2⟩ := abs_le.1 (abs_circle_re_le o.1)
  obtain ⟨hR1, hR2⟩ := abs_le.1 (abs_circle_re_le o.2)
  have hr : -1 < (o.1 : ℂ).re := by
    refine lt_of_le_of_ne hr1 fun e => hne ?_
    rw [← straighten_symm_fst p, ← ho]
    rw [← e] at hu
    apply Complex.ext
    · simpa using e.symm
    · have : (o.1 : ℂ).im * (o.1 : ℂ).im = 0 := by linarith
      simpa using this
  unfold level coords at hl'
  simp only at hl'
  set q := 3 - (o.1 : ℂ).re with hq
  set R := (o.2 : ℂ).re with hR
  have hd : 0 < q - 2 * R := by linarith
  set N := 3 / (q - 2 * R) with hNdef
  have hN : 0 < N := div_pos (by norm_num) hd
  have hNd : N * (q - 2 * R) = 3 := div_mul_cancel₀ _ hd.ne'
  have h4 : 0 < 4 - q := by linarith
  have hs4 : 0 < √(4 - q) := Real.sqrt_pos.2 h4
  have hs2 : 0 < √(q + 2) := Real.sqrt_pos.2 (by linarith)
  have hs3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have e3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set x := (o.1 : ℂ).im * N * √(q + 2) / (2 * √3 * √(4 - q)) with hx
  set y := -(N * (o.2 : ℂ).im) / √3 with hy
  have hb : back p = ⟨x, y⟩ := rfl
  have hx2 : 12 * x ^ 2 = N ^ 2 * (q ^ 2 - 4) := by
    rw [hx, div_pow, mul_pow, mul_pow, mul_pow, mul_pow, e3, Real.sq_sqrt h4.le,
      Real.sq_sqrt (show (0 : ℝ) ≤ q + 2 by linarith)]
    field_simp
    linear_combination 12 * (q + 2) * hu
  have hy2 : 3 * y ^ 2 = N ^ 2 * (1 - R ^ 2) := by
    rw [hy, div_pow, e3]
    field_simp
    linear_combination hw
  have hA : weight ⟨x, y⟩ = N * q / 2 := by
    show x ^ 2 + y ^ 2 + 3 / 4 = _
    linear_combination hx2 / 12 + hy2 / 3 + (N * (q + 2 * R) / 12 + (-1 / 4)) * hNd
  have hmem : (⟨x, y⟩ : ℂ) ∈ holedDisc 2 pantsHoles := by
    refine mem_holedDisc_iff.2 ⟨?_, ?_⟩ <;> rw [hA]
    · rw [hNdef, div_mul_eq_mul_div, div_div, div_le_iff₀ (by linarith)]
      linarith
    · show 2 * |x| ≤ _
      refine (sq_le_sq₀ (by positivity) ?_).1 ?_
      · exact div_nonneg (mul_nonneg hN.le (by linarith)) (by norm_num)
      · rw [mul_pow, sq_abs]
        nlinarith [mul_pos (mul_pos hN hN) (mul_pos h4 (show (0 : ℝ) < 4 + q by linarith))]
  have hsp : spread ⟨x, y⟩ = N := by
    refine (sq_eq_sq₀ (spread_pos hmem).le hN.le).1 ?_
    rw [spread_sq hmem, hA]
    linear_combination -hx2 / 4
  have hrad : radial ⟨x, y⟩ = q := by
    rw [radial, hA, hsp]
    field_simp
  rw [hb]
  refine ⟨hmem, fun e => ?_, ?_⟩
  · rw [hA] at e
    have h2 : (N * q / 2) ^ 2 = (2 * |x|) ^ 2 := congrArg (· ^ 2) e
    rw [mul_pow _ |x|, sq_abs] at h2
    nlinarith [mul_pos (mul_pos hN hN) (mul_pos h4 (show (0 : ℝ) < 4 + q by linarith))]
  · refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show (coords (raw ⟨x, y⟩)).1 = _
      rw [coords_raw hmem]
      apply Complex.ext
      · show 3 - radial _ = _
        rw [hrad, hq]
        ring
      · show _ / _ = _
        rw [hrad, hsp]
        show 2 * √3 * x * √(4 - q) / (N * √(q + 2)) = _
        rw [hx]
        field_simp
    · show (coords (raw ⟨x, y⟩)).2 = _
      rw [coords_raw hmem]
      apply Complex.ext
      · show (weight _ - 3 / 2) / spread _ = _
        rw [hA, hsp, div_eq_iff hN.ne']
        linear_combination hNd / 2
      · show -(√3 * y) / spread _ = _
        rw [hsp, hy]
        field_simp

theorem chart_back {x : Body} (hne : (x : ℂ × ℂ).1 ≠ -1) : chart (back (toTorus x)) = x := by
  obtain ⟨h1, -, h3⟩ := back_spec (p := toTorus x) x.2.2 hne
  refine injective_toTorus ?_
  rw [toTorus_chart h1, h3, Homeomorph.apply_symm_apply]

theorem mem_seamSegment {z : ℂ} : z ∈ segment ℝ leftPoint rightPoint ↔
    z.im = -(1 / 2) ∧ |z.re| ≤ 1 := by
  rw [segment_eq_image_lineMap]
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    simp [AffineMap.lineMap_apply_module, leftPoint, rightPoint, abs_le]
    refine ⟨by ring, by linarith, by linarith⟩
  · rintro ⟨hy, hx⟩
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    refine ⟨(z.re + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext <;> simp [AffineMap.lineMap_apply_module, leftPoint, rightPoint]
    · ring
    · linarith

theorem seamSegment_subset : segment ℝ leftPoint rightPoint ⊆ holedDisc 2 pantsHoles := by
  intro z hz
  obtain ⟨hy, hx⟩ := mem_seamSegment.1 hz
  refine mem_holedDisc_iff.2 ⟨?_, ?_⟩ <;> unfold weight <;> rw [hy] <;>
    nlinarith [sq_abs z.re, abs_nonneg z.re]

theorem chart_seam {z : ℂ} (hz : z ∈ segment ℝ leftPoint rightPoint) :
    (chart z : ℂ × ℂ).2 = Complex.I := by
  have hmem := seamSegment_subset hz
  obtain ⟨hy, hx⟩ := mem_seamSegment.1 hz
  have hN := spread_pos hmem
  have hsq := spread_sq hmem
  have hX : z.re ^ 2 ≤ 1 := by nlinarith [sq_abs z.re, abs_nonneg z.re]
  have hA : weight z = z.re ^ 2 + 1 := by unfold weight; rw [hy]; ring
  rw [← coords_toTorus, toTorus_chart hmem]
  have hc := coords_raw hmem
  simp only [coords, Prod.mk.injEq] at hc
  refine straighten_graph ?_ ?_
  · rw [hc.1, hc.2]
    simp only [rawU, rawW, tilt, sub_sub_cancel]
    have hroot : √(48 - 3 * radial z ^ 2) = 6 * (1 - z.re ^ 2) / spread z := by
      rw [Real.sqrt_eq_iff_eq_sq ?_ (div_nonneg (by linarith) hN.le)]
      · rw [radial]
        field_simp
        rw [hA] at hsq ⊢
        linear_combination 48 * hsq
      · have := (radial_bounds hmem).1
        have := (radial_bounds hmem).2
        nlinarith
    rw [hroot, radial, hA]
    field_simp
    ring
  · rw [hc.2]
    exact div_pos (by rw [hy]; nlinarith [Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)]) hN

theorem leftPoint_mem : leftPoint ∈ segment ℝ leftPoint rightPoint := left_mem_segment ℝ _ _

theorem rightPoint_mem : rightPoint ∈ segment ℝ leftPoint rightPoint := right_mem_segment ℝ _ _

/-- Both ends of the seam go to the point of the curve. -/
theorem chart_ends : chart leftPoint = basePoint ∧ chart rightPoint = basePoint := by
  have key : ∀ z ∈ segment ℝ leftPoint rightPoint, weight z = 2 * |z.re| → chart z = basePoint :=
    fun z hz h =>
    Subtype.ext (Prod.ext ((chart_fst_eq_iff (seamSegment_subset hz)).2 h) (chart_seam hz))
  refine ⟨key _ leftPoint_mem ?_, key _ rightPoint_mem ?_⟩ <;>
    simp [weight, leftPoint, rightPoint] <;> norm_num

/-- The seam closes up to the circle `w = i`. -/
theorem image_chart_seam : chart '' segment ℝ leftPoint rightPoint =
    {x : Body | (x : ℂ × ℂ).2 = Complex.I} := by
  ext x
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨z, hz, rfl⟩
    exact chart_seam hz
  by_cases hne : (x : ℂ × ℂ).1 = -1
  · exact ⟨_, leftPoint_mem, chart_ends.1.trans (Subtype.ext (Prod.ext hne.symm hx.symm))⟩
  refine ⟨_, mem_seamSegment.2 ?_, chart_back hne⟩
  obtain ⟨h1, -, -⟩ := back_spec (p := toTorus x) x.2.2 hne
  -- the point before the straightening lies on the graph
  obtain ⟨g, hg, hge, hgi⟩ : ∃ g : Circle × Circle, straighten g = toTorus x ∧
      (g.2 : ℂ).re = tilt (g.1 : ℂ).re ∧ 0 < (g.2 : ℂ).im := by
    obtain ⟨ha, hb⟩ := abs_le.1 (abs_circle_re_le (toTorus x).1)
    obtain ⟨hc, hd⟩ := abs_le.1 (abs_tilt_le ha hb)
    set t := tilt ((toTorus x).1 : ℂ).re with ht
    have hn : ‖(⟨t, √(1 - t ^ 2)⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk,
        Real.mul_self_sqrt (by nlinarith)]
      ring
    refine ⟨((toTorus x).1, ⟨_, mem_sphere_zero_iff_norm.2 hn⟩), ?_, rfl,
      Real.sqrt_pos.2 (by nlinarith)⟩
    refine Prod.ext rfl (Subtype.ext ?_)
    rw [straighten_graph (p := ((toTorus x).1, ⟨_, mem_sphere_zero_iff_norm.2 hn⟩)) rfl
      (Real.sqrt_pos.2 (by nlinarith))]
    exact hx.symm
  have hb : straighten.symm (toTorus x) = g := by rw [← hg, Homeomorph.symm_apply_apply]
  have hu := circle_re_im g.1
  have hw := circle_re_im g.2
  obtain ⟨ha, hb'⟩ := abs_le.1 (abs_circle_re_le g.1)
  obtain ⟨hc, hd⟩ := abs_le.1 (hge ▸ abs_tilt_le ha hb' : |(g.2 : ℂ).re| ≤ 1 / 2)
  have hspec : ((3 - (g.1 : ℂ).re) / 2 - (g.2 : ℂ).re) ^ 2 = 3 * (g.2 : ℂ).im ^ 2 := by
    rw [hge, tilt_spec ha hb', ← hge]
    linear_combination -3 * hw
  set q := 3 - (g.1 : ℂ).re with hq
  have e3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hlin : q / 2 - (g.2 : ℂ).re = √3 * (g.2 : ℂ).im :=
    (sq_eq_sq₀ (by linarith) (by positivity)).1 (by rw [hspec, mul_pow, e3])
  have hN : 3 / (q - 2 * (g.2 : ℂ).re) = √3 / (2 * (g.2 : ℂ).im) := by
    rw [div_eq_div_iff (by nlinarith [mul_pos hs3 hgi]) (by positivity)]
    linear_combination (-2 * √3) * hlin - 2 * (g.2 : ℂ).im * e3
  constructor
  · simp only [back, hb, ← hq, hN]
    field_simp
  · obtain ⟨h2, h4⟩ : 2 ≤ q ∧ q < 4 := by
      refine ⟨by linarith, ?_⟩
      by_contra h
      refine hne ?_
      have hr : (g.1 : ℂ).re = -1 := by linarith
      have hi : (g.1 : ℂ).im = 0 := by rw [hr] at hu; nlinarith
      show ((toTorus x).1 : ℂ) = -1
      rw [← straighten_symm_fst, hb]
      apply Complex.ext <;> simp [hr, hi]
    simp only [back, hb, ← hq, hN]
    rw [← sq_le_one_iff_abs_le_one, div_pow, div_le_one (by positivity), mul_pow, mul_pow,
      mul_pow, mul_pow, div_pow, mul_pow, e3, Real.sq_sqrt (by linarith),
      Real.sq_sqrt (by linarith),
      show (g.1 : ℂ).im ^ 2 = (q - 2) * (4 - q) by rw [hq]; linear_combination hu]
    field_simp
    nlinarith

end BordismPresentation.OneHoledTorus
