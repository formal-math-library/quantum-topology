/-
The strip around the cut interval in the collar of the uncut sheet.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.Unpush
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.StripPicture
import Canon.Lemmas.DefectTQFT.Manifold.InjOnPart

/-!
# The strip in the collar of the uncut sheet

Near the two ends of the cut interval the lines of the collar are the polar lines around its
middle, and no other line up to the depth `4` comes near the interval.  So in coordinates `(u, v)`
of a strip around the interval, scaled so that the line of depth `1` is `u = 10` and `u = 30`, the
points between these lines are the moved ones and the others are of smaller depth.  Discs of the
surface are read off plane coordinates of the moved points.

## Main definitions

* `DefectTQFT.FRS.stripDraw f b right`: the strip seen from one end, as a plane picture.
* `DefectTQFT.FRS.edgeHeightFrom e right`: the height of the edge seen from one end.

## Main results

* `DefectTQFT.FRS.IsChordCollar.exists_push_eq`: the moved points.
* `DefectTQFT.FRS.IsChordCollar.exists_pushedDisc`: discs from coordinates of the moved points.
-/

open CategoryTheory MonoidalCategory Set Filter Metric
open scoped Manifold ContDiff Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open FlatDisc
open Net (Plane Disc)
open CapModel (side_mul_self)
open BandProfile (radiusAt radiusAt_of_le strictAnti_radiusAt)

/-- The strip in coordinates centred at its middle, turned so that the end `right` is ahead. -/
def stripDraw {α : Type*} (f : ℝ × ℝ → α) (b : ℝ) (right : Bool) (z : Plane) : α :=
  f (stripPoint b (20 + side right * z 0, 20 + side right * z 1))

/-- The open window of the coordinates. -/
def stripWindow : Set Plane := {z | |z 0| < 13 ∧ |z 1| < 81}

theorem isOpen_stripWindow : IsOpen stripWindow :=
  (isOpen_lt (PiLp.continuous_apply 2 _ (0 : Fin 2)).abs continuous_const).inter
    (isOpen_lt (PiLp.continuous_apply 2 _ (1 : Fin 2)).abs continuous_const)

theorem convex_stripWindow : Convex ℝ stripWindow := by
  have key : ∀ i : Fin 2, ∀ M, Convex ℝ {z : Plane | |z i| < M} := fun i M => by
    simp only [abs_lt]
    exact (convex_Ioo (-M) M).linear_preimage (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i).toLinearMap
  exact (key 0 13).inter (key 1 81)

theorem abs_side (right : Bool) : |side right| = 1 := by cases right <;> simp [side]

/-- Seen from the other end the coordinates change sign. -/
theorem stripDraw_eq_true {α : Type*} (f : ℝ × ℝ → α) (b : ℝ) (right : Bool) (z : Plane) :
    stripDraw f b right z = stripDraw f b true (side right • z) := by
  cases right <;> simp [stripDraw, side]

theorem stripDraw_apply {α : Type*} (f : ℝ × ℝ → α) (b : ℝ) (right : Bool) (z : Plane) :
    stripDraw f b right z = f (side right * z 0 / 25, -(side right * (b * z 1) / 40)) := by
  simp only [stripDraw, stripPoint]
  congr 2 <;> ring

/-- The height of the edge seen from one end, in coordinates centred at the middle. -/
def edgeHeightFrom (e : ℝ → ℝ) (right : Bool) (t : ℝ) : ℝ :=
  side right * (e (20 + side right * t) - 20)

/-- The width of the rectangle at one end. -/
def footWidth (right : Bool) : ℝ := if right then 6 else 3

theorem footWidth_mem (right : Bool) : footWidth right ∈ Icc (3 : ℝ) 6 := by
  cases right <;> norm_num [footWidth]

namespace IsEdgeHeight

variable {e : ℝ → ℝ} (he : IsEdgeHeight e) (right : Bool)

include he

theorem contDiff_from : ContDiff ℝ ∞ (edgeHeightFrom e right) :=
  contDiff_const.mul ((he.smooth.comp (contDiff_const.add
    (contDiff_const.mul contDiff_id))).sub contDiff_const)

theorem hasDerivAt_from (t : ℝ) :
    HasDerivAt (edgeHeightFrom e right) (deriv e (20 + side right * t)) t := by
  have h := ((he.smooth.differentiable (by simp) (20 + side right * t)).hasDerivAt.comp t
    (((hasDerivAt_id t).const_mul (side right)).const_add 20)).sub_const 20 |>.const_mul
      (side right)
  refine h.congr_deriv ?_
  rw [mul_one, ← mul_assoc, mul_comm (side right) (deriv e _), mul_assoc, side_mul_self, mul_one]

theorem abs_from_lt (t : ℝ) : |edgeHeightFrom e right t| < 19 := by
  obtain ⟨h1, h2⟩ := he.mem (20 + side right * t)
  rw [edgeHeightFrom, abs_mul, abs_side, one_mul, abs_lt]
  constructor <;> linarith

theorem from_ten : edgeHeightFrom e right 10 = 0 := by
  cases right <;> norm_num [edgeHeightFrom, side, he.ends.1, he.ends.2]

/-- **The edge at an end**: it enters the rectangle across the upper side, at one third. -/
theorem foot :
    edgeHeightFrom e right (10 - footWidth right / 3) = 1 ∧
      deriv e (20 + side right * (10 - footWidth right / 3)) < 0 ∧
      (∀ t ∈ Ioc (10 - footWidth right / 3) 10, edgeHeightFrom e right t ∈ Ioo (-1 : ℝ) 1) ∧
      ∀ t ∈ Ico (10 - 2 * footWidth right / 3) (10 - footWidth right / 3),
        1 < edgeHeightFrom e right t := by
  cases right
  · norm_num only [edgeHeightFrom, footWidth, side, Bool.false_eq_true, if_false]
    obtain ⟨h1, h2, h3, h4⟩ := he.atM
    refine ⟨by rw [h1]; norm_num, h2, fun t ht => ?_, fun t ht => ?_⟩
    · have := h3 (20 + -1 * t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      constructor <;> linarith [this.1, this.2]
    · have := h4 (20 + -1 * t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      linarith
  · norm_num only [edgeHeightFrom, footWidth, side, if_true]
    obtain ⟨h1, h2, h3, h4⟩ := he.atN
    refine ⟨by rw [h1]; norm_num, h2, fun t ht => ?_, fun t ht => ?_⟩
    · have := h3 (20 + 1 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      constructor <;> linarith [this.1, this.2]
    · have := h4 (20 + 1 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      linarith

end IsEdgeHeight

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier} {ε : ℝ} {M N : Mod C A}

/-- A point off the middle line is a polar point from the end on its side. -/
theorem exists_endPolar_eq {z : ℝ × ℝ} (hz : z.1 ≠ 0) :
    ∃ s ρ φ, 0 < ρ ∧ |φ| ≤ |z.2| / |z.1| ∧ ρ ^ 2 = z.1 ^ 2 + z.2 ^ 2 ∧ z = endPolar s ρ φ := by
  set s : Bool := decide (0 < z.1) with hs
  have hx : z.1 = side s * |z.1| := by
    rcases lt_or_gt_of_ne hz with h | h
    · simp [hs, side, not_lt.2 h.le, abs_of_neg h]
    · simp [hs, side, h, abs_of_pos h]
  have hx0 : 0 < |z.1| := abs_pos.2 hz
  set t := z.2 / |z.1| with ht
  have hq : 0 < √(1 + t ^ 2) := by positivity
  have hat : |Real.arctan t| ≤ |t| := by
    have h := Real.tan_arctan t
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (Real.arctan_nonneg.2 h0)]
      exact (Real.le_tan (Real.arctan_nonneg.2 h0) (Real.arctan_lt_pi_div_two t)).trans_eq h
    · rw [abs_of_nonpos h0, abs_of_nonpos (Real.arctan_le_zero.2 h0), ← Real.arctan_neg]
      exact (Real.le_tan (Real.arctan_nonneg.2 (neg_nonneg.2 h0))
        (Real.arctan_lt_pi_div_two (-t))).trans_eq (Real.tan_arctan _)
  refine ⟨s, |z.1| * √(1 + t ^ 2), Real.arctan t, mul_pos hx0 hq,
    hat.trans_eq (by rw [ht, abs_div, abs_abs]), ?_, Prod.ext ?_ ?_⟩
  · rw [mul_pow, Real.sq_sqrt (by positivity), ht, mul_add, div_pow, mul_one, sq_abs,
      mul_div_cancel₀ _ (pow_ne_zero 2 hz)]
  · show z.1 = side s * (|z.1| * √(1 + t ^ 2) * Real.cos (Real.arctan t))
    rw [Real.cos_arctan, mul_assoc, mul_one_div_cancel hq.ne', mul_one, ← hx]
  · show z.2 = |z.1| * √(1 + t ^ 2) * Real.sin (Real.arctan t)
    rw [Real.sin_arctan, mul_assoc, mul_div_cancel₀ _ hq.ne', ht, mul_div_cancel₀ _ hx0.ne']

namespace IsChordCollar

variable {c : BoundaryCollar X.carrier} {r : ℝ → ℝ} {a φ₁ : ℝ}
  (hc : IsChordCollar f c r a φ₁) (hr : IsLineRadius r) (hφ₁ : φ₁ ∈ Ioo 0 ε)
  (hf : IsIntervalCollar X f ε M N)

include hr hφ₁ hf in
/-- The radius of depth `1` is that of the line `|x| = 2/5`. -/
theorem radius_mul_cos {φ : ℝ} (hφ : φ ∈ Icc (-φ₁) φ₁) :
    0 < Real.cos φ ∧ radiusAt (r φ) 1 * Real.cos φ = 2 / 5 := by
  have h1 : |φ| ≤ 1 := (abs_le.2 ⟨hφ.1, hφ.2⟩).trans (hφ₁.2.le.trans hf.width.2.le)
  have h2 := Real.one_sub_sq_div_two_le_cos (x := φ)
  have h3 : φ ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one φ).2 h1
  have hcos : 1 / 2 ≤ Real.cos φ := by linarith
  refine ⟨by linarith, ?_⟩
  rw [radiusAt_of_le (radius_mem hr φ) le_rfl, one_mul, sub_sub_cancel]
  have := hr.straight φ (hcos.trans (le_abs_self _))
  rwa [abs_of_nonneg (show (0 : ℝ) ≤ Real.cos φ by linarith)] at this

include hr hφ₁ hf in
/-- Along a line the side of the line of depth `1` is read off the first coordinate. -/
theorem abs_fst_endPolar {φ : ℝ} (hφ : φ ∈ Icc (-φ₁) φ₁) (s : Bool) {t : ℝ} (ht : 0 ≤ t) :
    (|(endPolar s (radiusAt (r φ) t) φ).1| = 2 / 5 ↔ t = 1) ∧
      (2 / 5 < |(endPolar s (radiusAt (r φ) t) φ).1| ↔ t < 1) := by
  obtain ⟨hcos, h1⟩ := radius_mul_cos hr hφ₁ hf hφ
  have hanti := strictAnti_radiusAt (radius_mem hr φ)
  have hR := (radiusAt_mem hr ht φ).1
  have hx : |(endPolar s (radiusAt (r φ) t) φ).1| = radiusAt (r φ) t * Real.cos φ := by
    show |side s * (_ * _)| = _
    rw [abs_mul, abs_side, one_mul, abs_of_nonneg (by positivity)]
  rw [hx, ← h1, mul_lt_mul_iff_left₀ hcos, hanti.lt_iff_gt, mul_left_inj' hcos.ne',
    hanti.injective.eq_iff]
  exact ⟨Iff.rfl, Iff.rfl⟩

include hc hr hφ₁ hf in
/-- **The lines near the ends**: through each point of the strip with `1/4 ≤ |x|` one, deeper as
the point is further inside. -/
theorem exists_line {z : ℝ × ℝ} (hz : z ∈ unitDisc) (hy : |z.2| ≤ φ₁ / 8)
    (hx : 1 / 4 ≤ |z.1|) :
    ∃ t ∈ Icc (0 : ℝ) a, ∃ m, c.point t m = f z ∧ (2 / 5 < |z.1| ↔ t < 1) ∧
      (|z.1| = 2 / 5 ↔ t = 1) ∧ c.point 1 m = f ((2 / 5 / |z.1|) • z) := by
  obtain ⟨bottom, hline, -⟩ := hc.lines
  obtain ⟨s, ρ, φ, hρ, hφ, hρ2, hzdef⟩ :=
    exists_endPolar_eq (z := z) (fun h => by rw [h, abs_zero] at hx; linarith)
  subst hzdef
  set z := endPolar s ρ φ with hzdef
  have hx0 : 0 < |z.1| := lt_of_lt_of_le (by norm_num) hx
  have hφ' : φ ∈ Icc (-φ₁) φ₁ := by
    refine ⟨(abs_le.1 (hφ.trans ?_)).1, (abs_le.1 (hφ.trans ?_)).2⟩ <;>
    · rw [div_le_iff₀ hx0]
      nlinarith [hφ₁.1]
  have hρ1 : ρ ≤ 1 := by nlinarith [show z.1 ^ 2 + z.2 ^ 2 ≤ 1 from hz]
  have hρx : |z.1| ≤ ρ := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg z.2]) hρ.le
  have ha0 : (0 : ℝ) ≤ a := by linarith [hc.depth.1.1]
  have hr01 := radius_mem hr φ
  have hcont : Continuous (radiusAt (r φ)) := continuous_iff_continuousAt.2 fun t =>
    (BandProfile.exists_hasDerivAt_radiusAt hr01 t).choose_spec.2.continuousAt
  obtain ⟨t, ht, hte⟩ := intermediate_value_Icc' ha0 hcont.continuousOn
    (show ρ ∈ Icc (radiusAt (r φ) a) (radiusAt (r φ) 0) by
      rw [radiusAt_of_le hr01 zero_le_one, zero_mul, sub_zero]
      exact ⟨(hc.depth.2 φ).trans (hx.trans hρx), hρ1⟩)
  obtain ⟨heq, hlt⟩ := abs_fst_endPolar hr hφ₁ hf hφ' s ht.1
  rw [hte] at heq hlt
  refine ⟨t, ht, bottom s φ, by rw [hline s t ht φ hφ', hte], hlt, heq, ?_⟩
  rw [hline s 1 ⟨zero_le_one, by linarith [hc.depth.1.1]⟩ φ hφ']
  obtain ⟨hcos, h1⟩ := radius_mul_cos hr hφ₁ hf hφ'
  have hsc : 2 / 5 / |z.1| * ρ = radiusAt (r φ) 1 := by
    have hzx : |z.1| = ρ * Real.cos φ := by
      show |side s * (ρ * Real.cos φ)| = _
      rw [abs_mul, abs_side, one_mul, abs_of_pos (mul_pos hρ hcos)]
    rw [hzx, ← h1]
    field_simp
  congr 1
  rw [← hsc]
  simp only [hzdef, endPolar, Prod.smul_mk, smul_eq_mul]
  congr 1 <;> ring

include hc hr hφ₁ hf in
/-- **The moved points**: those with `|x| ≤ 2/5`, from points near the interval. -/
theorem exists_push_eq {z : ℝ × ℝ} (hx : |z.1| ≤ 2 / 5) (hy : |z.2| ≤ φ₁ / 50) :
    ∃ y ∈ unitDisc, |y.2| ≤ φ₁ / 8 ∧ c.push (f y) = f z ∧
      (f y ∈ (𝓡∂ 2).boundary X.carrier ↔ |z.1| = 2 / 5) := by
  have hε := hf.width
  have hzd : z ∈ unitDisc := by
    have h1 := sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2
    have h2 := sq_le_sq' (abs_le.1 hy).1 (abs_le.1 hy).2
    show z.1 ^ 2 + z.2 ^ 2 ≤ 1
    nlinarith [hφ₁.1, hφ₁.2]
  have hy8 : |z.2| ≤ φ₁ / 8 := by linarith [hφ₁.1]
  obtain ⟨x, hxz⟩ := hc.mem_range_push hf hr hφ₁ hzd hy8 hx
  obtain ⟨y, hyd, hy2, rfl⟩ := hc.exists_eq_of_push_eq hf hr hφ₁ hzd hy8 hxz
  refine ⟨y, hyd, by linarith, hxz, fun hb => hc.abs_fst_of_push_boundary hf hr hφ₁ hb hzd hy8 hxz,
    fun h1 => ?_⟩
  obtain ⟨t, -, m, hm, -, heq, -⟩ := hc.exists_line hr hφ₁ hf hzd hy8 (by rw [h1]; norm_num)
  obtain rfl := heq.1 h1
  rw [← hm] at hxz
  refine c.mem_boundary_iff.2 ⟨m, c.injective_push ?_⟩
  rw [c.push_point_of_le le_rfl zero_le_one, _root_.zero_add, hxz]

/-! ### The strip in plane coordinates -/

variable {b : ℝ} (hb : b ∈ Ioc 0 (φ₁ / 100))

include hφ₁ hf hb in
theorem stripWindow_mem (right : Bool) {z : Plane} (hz : z ∈ stripWindow) :
    ((side right * z 0 / 25, -(side right * (b * z 1) / 40)) : ℝ × ℝ) ∈ discStrip ε ∧
      (side right * z 0 / 25) ^ 2 + (-(side right * (b * z 1) / 40)) ^ 2 < 1 := by
  have hbound : |-(side right * (b * z 1) / 40)| < φ₁ / 40 := by
    rw [abs_neg, abs_div, abs_mul, abs_side, one_mul, abs_mul, abs_of_pos hb.1,
      abs_of_pos (by norm_num : (0 : ℝ) < 40)]
    rw [div_lt_div_iff_of_pos_right (by norm_num)]
    nlinarith [hz.2, hb.1, hb.2, hφ₁.1, abs_nonneg (z 1)]
  have hsq : (side right * z 0 / 25) ^ 2 + (-(side right * (b * z 1) / 40)) ^ 2 < 1 := by
    have h1 : |side right * z 0 / 25| ≤ 13 / 25 := by
      rw [abs_div, abs_mul, abs_side, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 25)]
      linarith [hz.1]
    have h2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    have h3 := sq_le_sq' (abs_le.1 hbound.le).1 (abs_le.1 hbound.le).2
    nlinarith [hφ₁.1, hφ₁.2, hf.width.2]
  exact ⟨⟨hsq.le, hbound.trans_le (by linarith [hφ₁.1, hφ₁.2])⟩, hsq⟩

/-- The linear map of the coordinates. -/
private theorem hasFDerivAt_coordinates (b : ℝ) (right : Bool) (z : Plane) :
    ∃ L : Plane →L[ℝ] ℝ × ℝ, (∀ a, L a = (side right * a 0 / 25, -(side right * (b * a 1) / 40))) ∧
      HasFDerivAt (fun w : Plane => ((side right * w 0 / 25, -(side right * (b * w 1) / 40)) :
        ℝ × ℝ)) L z := by
  let L : Plane →L[ℝ] ℝ × ℝ := ((side right / 25) • PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0).prod
    ((-(side right * b / 40)) • PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1)
  have hL : ∀ a, L a = (side right * a 0 / 25, -(side right * (b * a 1) / 40)) := fun a => by
    show ((side right / 25) * a 0, (-(side right * b / 40)) * a 1) = _
    ext <;> dsimp <;> ring
  refine ⟨L, hL, ?_⟩
  rw [← funext hL]
  exact L.hasFDerivAt

include hφ₁ hf hb in
/-- **The strip is drawn positively.** -/
theorem stripDrawing (right : Bool) :
    IsDrawingMap (stripDraw f b right) stripWindow ∧
      ∀ z ∈ stripWindow, ∀ u v : Plane, IsPositivePair X.orientation (stripDraw f b right z)
        (drawDeriv (stripDraw f b right) stripWindow z u)
        (drawDeriv (stripDraw f b right) stripWindow z v) ↔ 0 < area u v := by
  set T : Plane → ℝ × ℝ :=
    fun w => (side right * w 0 / 25, -(side right * (b * w 1) / 40)) with hT
  have hΦ : stripDraw f b right = f ∘ T := funext (stripDraw_apply f b right)
  have hmaps : MapsTo T stripWindow (discStrip ε) := fun w hw =>
    (stripWindow_mem hφ₁ hf hb right hw).1
  have hTs : ContDiff ℝ ∞ T := by rw [hT]; fun_prop
  have hderiv : ∀ z ∈ stripWindow, ∀ u v : Plane, 0 < area u v →
      IsPositivePair X.orientation (stripDraw f b right z)
        (drawDeriv (stripDraw f b right) stripWindow z u)
        (drawDeriv (stripDraw f b right) stripWindow z v) := by
    intro z hz u v huv
    obtain ⟨L, hL, hLd⟩ := hasFDerivAt_coordinates b right z
    have hd := ((hf.contMDiffOn _ (hmaps hz)).mdifferentiableWithinAt
      (by simp)).hasMFDerivWithinAt.comp z hLd.hasMFDerivAt.hasMFDerivWithinAt hmaps
    have he := hd.mfderivWithin
      (isOpen_stripWindow.uniqueDiffOn z hz).uniqueMDiffWithinAt
    rw [hΦ]
    show IsPositivePair X.orientation (f (T z))
      (mfderivWithin 𝓘(ℝ, Plane) (𝓡∂ 2) (f ∘ T) stripWindow z u)
      (mfderivWithin 𝓘(ℝ, Plane) (𝓡∂ 2) (f ∘ T) stripWindow z v)
    rw [he]
    refine hf.positive _ (hmaps hz) (L u) (L v) ?_
    rw [hL, hL]
    have h : side right * u 0 / 25 * -(side right * (b * v 1) / 40) -
        -(side right * (b * u 1) / 40) * (side right * v 0 / 25) =
        -(side right * side right) * (b / 1000) * area u v := by
      simp only [area]
      ring
    show side right * u 0 / 25 * -(side right * (b * v 1) / 40) -
      -(side right * (b * u 1) / 40) * (side right * v 0 / 25) < 0
    rw [h, side_mul_self]
    nlinarith [hb.1]
  have hD : IsDrawingMap (stripDraw f b right) stripWindow :=
    { convex := convex_stripWindow
      nonempty_interior := by
        rw [isOpen_stripWindow.interior_eq]
        exact ⟨0, by simp [stripWindow]⟩
      smooth := hΦ ▸ hf.contMDiffOn.comp hTs.contMDiff.contMDiffOn hmaps
      injOn := fun w hw w' hw' e => by
        rw [stripDraw_apply, stripDraw_apply] at e
        obtain ⟨e1, e2⟩ := Prod.mk.inj (hf.injOn (hmaps hw) (hmaps hw') e)
        have hs : side right ≠ 0 := by cases right <;> simp [side]
        ext i
        fin_cases i
        · exact mul_left_cancel₀ hs (show side right * w 0 = side right * w' 0 by linarith)
        · exact mul_left_cancel₀ hb.1.ne' (mul_left_cancel₀ hs
            (show side right * (b * w 1) = side right * (b * w' 1) by linarith))
      injective_deriv := fun z hz => by
        refine (injective_iff_map_eq_zero _).2 fun (u : Plane) hu => by_contra fun hne => ?_
        obtain ⟨w, hw⟩ : ∃ w : Plane, 0 < area u w := by
          refine ⟨!₂[-(u 1), u 0], ?_⟩
          have : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
            by_contra h
            rw [not_or, not_ne_iff, not_ne_iff] at h
            exact hne (show (u : Plane) = (0 : Plane) by ext i; fin_cases i; exacts [h.1, h.2])
          simp [area]
          rcases this with h | h <;> nlinarith [mul_self_pos.2 h, mul_self_nonneg (u 0),
            mul_self_nonneg (u 1)]
        have h := hderiv z hz u w hw
        obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair X.orientation (stripDraw f b right z)
        have h' := (hσ _ _).1 h
        rw [show drawDeriv (stripDraw f b right) stripWindow z u = 0 from hu] at h'
        simp [area, tangentCoord] at h' }
  obtain ⟨σ, hσ, hsign⟩ := hD.exists_sign X.orientation
  have h0 : (0 : Plane) ∈ stripWindow := by simp [stripWindow]
  obtain rfl : σ = 1 := by
    refine hσ.resolve_right fun h => ?_
    have h1 := (hsign 0 h0 !₂[1, 0] !₂[0, 1]).1 (hderiv 0 h0 _ _ (by simp [area]))
    simp [area, h] at h1
    linarith
  exact ⟨hD, fun z hz u v => by rw [hsign z hz u v, one_mul]⟩

include hφ₁ hf hb in
/-- Open sets of the window go to open sets. -/
theorem isOpen_image_stripDraw (right : Bool) {V : Set Plane} (hV : IsOpen V)
    (hVw : V ⊆ stripWindow) : IsOpen (stripDraw f b right '' V) := by
  set S : Carrier → Plane := fun x =>
    !₂[25 * (side right * (flatCoord x).1), -(40 / b) * (side right * (flatCoord x).2)] with hS
  have hSc : Continuous S := by
    have hcf : Continuous flatCoord := contMDiff_flatCoord.continuous
    simp only [hS]
    fun_prop
  have hs := side_mul_self right
  have hb0 := hb.1.ne'
  have hinv : ∀ x, S x ∈ stripWindow → stripDraw f b right (S x) = f (flatCoord x) := fun x _ => by
    rw [stripDraw_apply]
    congr 1
    refine Prod.ext ?_ ?_
    · simp [hS]
      linear_combination (flatCoord x).1 * hs
    · simp [hS]
      field_simp
      linear_combination (flatCoord x).2 * hs
  have himg : stripDraw f b right '' V = (f ∘ flatCoord) '' (S ⁻¹' V) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨h1, -⟩ := stripWindow_mem hφ₁ hf hb right (hVw hz)
      have he : S (flatPt (side right * z 0 / 25, -(side right * (b * z 1) / 40))) = z := by
        simp only [hS, flatCoord_flatPt h1.1]
        ext i
        fin_cases i
        · simp
          linear_combination z 0 * hs
        · simp
          field_simp
          linear_combination z 1 * hs
      exact ⟨_, by rw [mem_preimage, he]; exact hz, by
        rw [Function.comp_apply, flatCoord_flatPt h1.1, stripDraw_apply]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨S x, hx, hinv x (hVw hx)⟩
  rw [himg]
  refine Manifold.isOpen_image_of_forall_isLocalDiffeomorphAt (hV.preimage hSc) fun x hx =>
    (hf.spec ?_).1
  have h := (stripWindow_mem hφ₁ hf hb right (hVw hx)).1.2
  have he : -(side right * (b * S x 1) / 40) = (flatCoord x).2 := by
    simp [hS]
    field_simp
    linear_combination (flatCoord x).2 * hs
  rwa [show ((side right * S x 0 / 25, -(side right * (b * S x 1) / 40)) : ℝ × ℝ).2 =
    (flatCoord x).2 from he] at h

include hc hr hφ₁ hf hb in
/-- **The depths in the strip**, between the lines of depth `1`. -/
theorem depth_stripDraw (right : Bool) {z : Plane} (h0 : |z 0| ≤ 10) (h1 : |z 1| ≤ 80) :
    1 ≤ c.depth (stripDraw f b right z) ∧ (c.depth (stripDraw f b right z) = 1 ↔ |z 0| = 10) ∧
      (∃ y ∈ unitDisc, |y.2| ≤ φ₁ / 8 ∧ f y = c.unpush (stripDraw f b right z)) ∧
      (c.unpush (stripDraw f b right z) ∈ (𝓡∂ 2).boundary X.carrier ↔ |z 0| = 10) := by
  have hx : |side right * z 0 / 25| = |z 0| / 25 := by
    rw [abs_div, abs_mul, abs_side, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 25)]
  obtain ⟨y, hy, hy2, hpush, hbd⟩ := hc.exists_push_eq hr hφ₁ hf
    (z := (side right * z 0 / 25, -(side right * (b * z 1) / 40)))
    (by rw [hx]; linarith) (by
      rw [abs_neg, abs_div, abs_mul, abs_side, one_mul, abs_mul, abs_of_pos hb.1,
        abs_of_pos (by norm_num : (0 : ℝ) < 40)]
      nlinarith [hb.2, hb.1, abs_nonneg (z 1)])
  rw [← stripDraw_apply f b right z] at hpush
  have hiff : |side right * z 0 / 25| = 2 / 5 ↔ |z 0| = 10 := by
    rw [hx]
    constructor <;> intro h <;> linarith
  rw [hiff] at hbd
  rw [← hpush, c.unpush_push]
  refine ⟨c.range_push.le (mem_range_self _), ?_, ⟨y, hy, hy2, rfl⟩, hbd⟩
  constructor
  · intro h
    exact hbd.1 (by_contra fun hn => (c.one_lt_depth_push hn).ne' h)
  · exact fun h => (c.push_boundary (hbd.2 h)).1

include hc hr hφ₁ hf hb in
/-- **The depths outside the lines of depth `1`**: below `1`, over the point which is pushed to
the same direction. -/
theorem depth_stripDraw_outside (right : Bool) {z : Plane} (h0 : |z 0| ∈ Ioc (10 : ℝ) 13)
    (h1 : |z 1| ≤ 80) :
    c.depth (stripDraw f b right z) < 1 ∧
      c.push (c.proj (stripDraw f b right z)) = stripDraw f b right ((10 / |z 0|) • z) := by
  have hx : |side right * z 0 / 25| = |z 0| / 25 := by
    rw [abs_div, abs_mul, abs_side, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 25)]
  have hy : |-(side right * (b * z 1) / 40)| ≤ φ₁ / 50 := by
    rw [abs_neg, abs_div, abs_mul, abs_side, one_mul, abs_mul, abs_of_pos hb.1,
      abs_of_pos (by norm_num : (0 : ℝ) < 40)]
    nlinarith [hb.2, hb.1, abs_nonneg (z 1)]
  set w : ℝ × ℝ := (side right * z 0 / 25, -(side right * (b * z 1) / 40)) with hw
  obtain ⟨t, ht, m, he, hlt, -, h1m⟩ := hc.exists_line hr hφ₁ hf (z := w) (by
      have h2 := sq_le_sq' (abs_le.1 hy).1 (abs_le.1 hy).2
      have h3 : |w.1| ≤ 13 / 25 := by rw [hw, hx]; linarith [h0.2]
      have h4 := sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2
      show w.1 ^ 2 + w.2 ^ 2 ≤ 1
      simp only [hw] at h2 h4 ⊢
      nlinarith [hφ₁.1, hφ₁.2, hf.width.2])
    (hy.trans (by linarith [hφ₁.1])) (by rw [hw, hx]; linarith [h0.1])
  have ht1 : t < 1 := hlt.1 (by rw [hw, hx]; linarith [h0.1])
  rw [stripDraw_apply, ← hw, ← he, c.depth_point ht.1 (by linarith), c.proj_point,
    c.push_point_of_le le_rfl zero_le_one, zero_add, h1m, stripDraw_apply]
  refine ⟨ht1, ?_⟩
  congr 1
  have hz0 : |z 0| ≠ 0 := by linarith [h0.1]
  simp only [hw, hx, Prod.smul_mk, smul_eq_mul, PiLp.smul_apply]
  congr 1 <;> field_simp <;> ring

/-! ### Discs of the moved points -/

include hc hr hφ₁ hf hb in
/-- **Discs from coordinates of the moved points**: coordinates of the strip between the lines of
depth `1`, those lines exactly on the edge of the half plane, give a disc of the surface. -/
theorem exists_pushedDisc (right : Bool) {H : Plane → Plane} (hH : ContDiff ℝ ∞ H)
    (hHi : Function.Injective H) (hHd : ∀ z, Function.Injective (fderiv ℝ H z)) {p : Plane}
    {R R' : ℝ} (hR : 0 < R) (hRR : R < R') (hp : p 0 = 0 ∨ R < p 0)
    (hmaps : ∀ z, dist z p < R' → 0 ≤ z 0 →
      |H z 0| ≤ 10 ∧ |H z 1| ≤ 80 ∧ (|H z 0| = 10 ↔ z 0 = 0)) :
    ∃ W : Disc X.carrier, W.centre = p ∧ W.radius = R ∧
      ∀ z ∈ closedBall p R ∩ Net.upper, W.coord.symm z = c.unpush (stripDraw f b right (H z)) := by
  set s : Set (EuclideanHalfSpace 2) := {z | dist z.1 p < R'} with hs
  have hso : IsOpen s :=
    isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
  obtain ⟨hD, -⟩ := stripDrawing hφ₁ hf hb right
  have hwin : ∀ z ∈ s, H z.1 ∈ stripWindow := fun z hz => by
    obtain ⟨h0, h1, -⟩ := hmaps z.1 hz z.2
    exact ⟨by linarith, by linarith⟩
  set g₀ : EuclideanHalfSpace 2 → X.carrier := fun z => stripDraw f b right (H z.1) with hg₀
  set g : EuclideanHalfSpace 2 → X.carrier := c.unpush ∘ g₀ with hg
  have hdep : ∀ z ∈ s, 1 ≤ c.depth (g₀ z) := fun z hz =>
    (hc.depth_stripDraw hr hφ₁ hf hb right (hmaps z.1 hz z.2).1 (hmaps z.1 hz z.2).2.1).1
  have hd₀ : ∀ z ∈ s, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ g₀ z ∧
      Function.Injective (mfderivWithin (𝓡∂ 2) (𝓡∂ 2) g₀ s z) := fun z hz => by
    have hn : stripWindow ∈ 𝓝 (H z.1) := isOpen_stripWindow.mem_nhds (hwin z hz)
    have hv : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Plane) ∞ (fun w : EuclideanHalfSpace 2 => H w.1) z :=
      (hH.contMDiff.comp (𝓡∂ 2).contMDiff).contMDiffAt
    refine ⟨ContMDiffAt.comp (g := stripDraw f b right) z ((hD.smooth _
      (hwin z hz)).contMDiffAt hn) hv, ?_⟩
    have h1 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, Plane) (fun w : EuclideanHalfSpace 2 => H w.1) z
        (fderiv ℝ H z.1) := by
      have := (hH.differentiable (by simp) z.1).hasFDerivAt.hasMFDerivAt.comp z
        (𝓡∂ 2).hasMFDerivAt
      exact this
    have h2 : HasMFDerivWithinAt (𝓡∂ 2) (𝓡∂ 2) g₀ s z
        ((drawDeriv (stripDraw f b right) stripWindow (H z.1)).comp (fderiv ℝ H z.1)) :=
      HasMFDerivWithinAt.comp (g := stripDraw f b right)
        (f := fun w : EuclideanHalfSpace 2 => H w.1) z
        (hD.hasMFDerivWithinAt (hwin z hz)) h1.hasMFDerivWithinAt hwin
    rw [h2.mfderivWithin (hso.uniqueMDiffOn z hz)]
    exact (hD.injective_drawDeriv (hwin z hz)).comp (hHd z.1)
  have hgs : ∀ z ∈ s, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ g z := fun z hz =>
    (c.contMDiffWithinAt_unpush (hd₀ z hz).1.contMDiffWithinAt hdep hz).contMDiffAt
      (hso.mem_nhds hz)
  have hbd : ∀ z ∈ s, g z ∈ (𝓡∂ 2).boundary X.carrier ↔ z.1 0 = 0 := fun z hz =>
    (hc.depth_stripDraw hr hφ₁ hf hb right (hmaps z.1 hz z.2).1
      (hmaps z.1 hz z.2).2.1).2.2.2.trans (hmaps z.1 hz z.2).2.2
  have hloc : ∀ z ∈ s, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ g z := fun z hz => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_on hso hz hgs ?_ fun w hw hwb =>
      (hbd w hw).2 ((Manifold.mem_boundary_euclideanHalfSpace_iff w).1 hwb)
    have h := c.injective_mfderivWithin_unpush (hd₀ z hz).1.contMDiffWithinAt hdep hz
      (hso.uniqueMDiffOn z hz) (hd₀ z hz).2
    rw [mfderivWithin_of_isOpen hso hz] at h
    let D : Plane →L[ℝ] Plane := mfderiv (𝓡∂ 2) (𝓡∂ 2) g z
    exact ⟨h, LinearMap.surjective_of_injective (f := D.toLinearMap) h⟩
  have hinj : InjOn g s := fun z hz z' hz' h => by
    have h' := congrArg c.push h
    simp only [hg, Function.comp_apply] at h'
    rw [c.push_unpush (hdep z hz), c.push_unpush (hdep z' hz')] at h'
    exact Subtype.ext (hHi (hD.injOn (hwin z hz) (hwin z' hz') h'))
  obtain ⟨φ, hsrc, -, hφ, hd, hd'⟩ :=
    DefectTQFT.exists_openPartialHomeomorph_of_injOn hso hloc hinj
  have hball : ∀ z ∈ closedBall p R ∩ Net.upper,
      ∃ h : 0 ≤ z 0, (⟨z, h⟩ : EuclideanHalfSpace 2) ∈ s := fun z hz =>
    ⟨hz.2, lt_of_le_of_lt (mem_closedBall.1 hz.1) hRR⟩
  have hp0 : 0 ≤ p 0 := hp.elim (fun h => h.ge) fun h => (hR.trans h).le
  let W : Disc X.carrier :=
    { chart := φ.symm
      chart_mem := φ.symm.mem_maximalAtlas_of_contMDiffOn hd' hd
      centre := p
      centre_mem := hp0
      radius := R
      radius_pos := hR
      subset_target := fun z hz => by
        obtain ⟨h, hzs⟩ := hball z hz
        rw [OpenPartialHomeomorph.extend_target, φ.symm_target, hsrc]
        refine ⟨?_, by rw [Net.range_model]; exact hz.2⟩
        show (𝓡∂ 2).symm z ∈ s
        rwa [show (𝓡∂ 2).symm z = (⟨z, h⟩ : EuclideanHalfSpace 2) from (𝓡∂ 2).left_inv ⟨z, h⟩]
      centred := hp }
  refine ⟨W, rfl, rfl, fun z hz => ?_⟩
  obtain ⟨h, -⟩ := hball z hz
  show φ ((𝓡∂ 2).symm z) = _
  rw [show (𝓡∂ 2).symm z = (⟨z, h⟩ : EuclideanHalfSpace 2) from (𝓡∂ 2).left_inv ⟨z, h⟩, hφ]
  rfl

end IsChordCollar

end DefectTQFT.FRS

end
