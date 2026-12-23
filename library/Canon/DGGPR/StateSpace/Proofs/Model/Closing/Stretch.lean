/-
The stretch of the cube of the closing over the row.
-/
import Canon.DGGPR.StateSpace.Proofs.Model.Closing.Bend
import Canon.Lemmas.RibbonGraph.DiagramMap

/-!
# The stretched frame of the closing

The coupon and the ribbons to the row are drawn in the lower half of the cube of a drawing, the
linking loops and the arches in the upper half.  A vertical stretch squeezes the lower half to the
bottom of the handlebody and lifts, in a band over the row, what is above to the other side of the
bend, so that the bottom of the stretch lands on the top sheet at the row.  Squeezed across near
the bottom, the stretched cube follows the collar of the outside over the row.

## Main definitions

* `FieldTheoryResults.DGGPR.stretchLevel`, `FieldTheoryResults.DGGPR.rowBand`: the squeeze of the height, the band.
* `FieldTheoryResults.DGGPR.closingFrame`: the frame of the whole closing.
* `FieldTheoryResults.DGGPR.cofillingFrame`: the frame of the part in the outside.

## Main results

* `FieldTheoryResults.DGGPR.cofillingFrame_eventuallyEq`: away from the bottom the two frames agree.
* `FieldTheoryResults.DGGPR.cofillingFrame_of_low`: at the bottom the second is vertical over the row.
-/

open scoped ContDiff Topology
open RibbonGraphB Set Filter Function Real
open DGGPR.StateSpace
open DefectTQFT.HandlebodyModel (closeMap layer layer_pos)

noncomputable section

namespace FieldTheoryResults.DGGPR

variable (g : ℕ) (s : Shrink)

/-! ### The height -/

/-- The squeeze of the lower heights into the bottom of the handlebody. -/
def stretchLevel (u : ℝ) : ℝ :=
  1 / 4 + u / 30 + smoothTransition ((u - 27 / 100) / (7 / 100)) * (29 / 30 * u - 1 / 4)

theorem stretchLevel_of_le {u : ℝ} (h : u ≤ 27 / 100) : stretchLevel u = 1 / 4 + u / 30 := by
  rw [stretchLevel, smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)), zero_mul, add_zero]

theorem stretchLevel_of_ge {u : ℝ} (h : 34 / 100 ≤ u) : stretchLevel u = u := by
  rw [stretchLevel, smoothTransition.one_of_one_le
    ((one_le_div (by norm_num)).2 (by linarith))]
  ring

theorem contDiff_stretchLevel : ContDiff ℝ ∞ stretchLevel := by
  unfold stretchLevel
  exact (contDiff_const.add (contDiff_id.div_const _)).add
    ((smoothTransition.contDiff.comp (by fun_prop)).mul (by fun_prop))

theorem deriv_stretchLevel_pos (u : ℝ) : 0 < deriv stretchLevel u := by
  have hs : HasDerivAt (fun u : ℝ => smoothTransition ((u - 27 / 100) / (7 / 100)))
      (deriv smoothTransition ((u - 27 / 100) / (7 / 100)) * (1 / (7 / 100))) u :=
    ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp u
      (((hasDerivAt_id u).sub_const (27 / 100 : ℝ)).div_const (7 / 100))
  have hl : HasDerivAt (fun u : ℝ => 29 / 30 * u - 1 / 4) (29 / 30) u := by
    simpa using ((hasDerivAt_id u).const_mul (29 / 30 : ℝ)).sub_const (1 / 4)
  have h : HasDerivAt stretchLevel _ u :=
    (((hasDerivAt_id u).div_const (30 : ℝ)).const_add (1 / 4)).add (hs.mul hl)
  rw [h.deriv]
  have h0 := smoothTransition.nonneg ((u - 27 / 100) / (7 / 100))
  rcases lt_or_ge u (27 / 100) with hu | hu
  · have e : smoothTransition =ᶠ[𝓝 ((u - 27 / 100) / (7 / 100))] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (div_neg_of_neg_of_pos (by linarith) (by norm_num))] with v hv
        using smoothTransition.zero_of_nonpos (le_of_lt hv)
    rw [e.deriv_eq, deriv_const, zero_mul, zero_mul, zero_add]
    positivity
  · have : 0 ≤ deriv smoothTransition ((u - 27 / 100) / (7 / 100)) *
        (1 / (7 / 100)) * (29 / 30 * u - 1 / 4) :=
      mul_nonneg (mul_nonneg smoothTransition.monotone.deriv_nonneg (by norm_num)) (by linarith)
    linarith

theorem strictMono_stretchLevel : StrictMono stretchLevel :=
  strictMono_of_deriv_pos deriv_stretchLevel_pos

/-- The lift across the bend. -/
def stretchLift (u : ℝ) : ℝ :=
  2 * smoothTransition (8 * u + 2)

theorem stretchLift_of_le {u : ℝ} (h : u ≤ -(1 / 4)) : stretchLift u = 0 := by
  rw [stretchLift, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem stretchLift_of_ge {u : ℝ} (h : -(1 / 8) ≤ u) : stretchLift u = 2 := by
  rw [stretchLift, smoothTransition.one_of_one_le (by linarith), mul_one]

theorem monotone_stretchLift : Monotone stretchLift := fun _ _ h =>
  mul_le_mul_of_nonneg_left (smoothTransition.monotone (by linarith)) zero_le_two

theorem contDiff_stretchLift : ContDiff ℝ ∞ stretchLift :=
  contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))

/-- The band over the row: left of the holes, about the middle plane. -/
def rowBand (p : ℝ × ℝ × ℝ) : ℝ :=
  leftCut (closeMap g p).1 * (smoothTransition (2 - 4 * (closeMap g p).2.2) *
    smoothTransition (2 + 4 * (closeMap g p).2.2))

theorem rowBand_nonneg (p : ℝ × ℝ × ℝ) : 0 ≤ rowBand g p :=
  mul_nonneg (smoothTransition.nonneg _)
    (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))

theorem rowBand_eq_one {p : ℝ × ℝ × ℝ} (hq : (closeMap g p).1 ≤ 1)
    (hz : |(closeMap g p).2.2| ≤ 1 / 4) : rowBand g p = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hz
  rw [rowBand, leftCut_of_le hq, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (by linarith), mul_one, mul_one]

theorem rowBand_eq_zero {p : ℝ × ℝ × ℝ}
    (h : 6 / 5 ≤ (closeMap g p).1 ∨ 1 / 2 ≤ |(closeMap g p).2.2|) : rowBand g p = 0 := by
  rcases h with h | h
  · rw [rowBand, leftCut_of_ge h, zero_mul]
  rcases le_abs.1 h with h | h
  · rw [rowBand, smoothTransition.zero_of_nonpos (by linarith), zero_mul, mul_zero]
  · rw [rowBand, smoothTransition.zero_of_nonpos (x := 2 + 4 * (closeMap g p).2.2) (by linarith),
      mul_zero, mul_zero]

theorem rowBand_height (x y u u' : ℝ) : rowBand g (x, y, u) = rowBand g (x, y, u') := rfl

theorem contDiff_rowBand : ContDiff ℝ ∞ (rowBand g) := by
  have hc := DefectTQFT.HandlebodyModel.contDiff_closeMap g
  exact (contDiff_leftCut.comp hc.fst).mul
    ((smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul hc.snd.snd))).mul
      (smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul hc.snd.snd))))

/-- The height of the foot of the stretch over the bottom. -/
def footLift : ℝ :=
  (collarHeightAt g 0 + 57 / 10) / 6 + 3 / 40 - stretchLevel (-1)

theorem collarHeightAt_le_one (u : ℝ) : collarHeightAt g u ≤ 1 := by
  rw [collarHeightAt, Real.sqrt_le_one]
  linarith [(Canon.DoubleModel.collarLevel_mem (g + 1) u).1,
    DefectTQFT.HandlebodyModel.edge_le_one, (Canon.StandardCollar.level_spec (g + 1)).1]

theorem footLift_mem : footLift g ∈ Icc 0 (3 / 2 : ℝ) := by
  have h1 := collarHeightAt_le_one g 0
  have h2 := collarHeightAt_pos g 0
  rw [footLift, stretchLevel_of_le (by norm_num)]
  constructor <;> linarith

/-- The share of the lift near the bottom. -/
def footShare (u : ℝ) : ℝ :=
  smoothTransition (2 * u + 3 / 2)

theorem contDiff_footShare : ContDiff ℝ ∞ footShare :=
  smoothTransition.contDiff.comp (by fun_prop)

/-! ### Vertical maps -/

/-- A map that moves points along the height. -/
theorem det3_fderiv_vertical {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (p : ℝ × ℝ × ℝ) :
    det3 (fderiv ℝ (fun p => (p.1, p.2.1, F p)) p (1, 0, 0))
      (fderiv ℝ (fun p => (p.1, p.2.1, F p)) p (0, 1, 0))
      (fderiv ℝ (fun p => (p.1, p.2.1, F p)) p (0, 0, 1)) =
      deriv (fun t => F (p.1, p.2.1, t)) p.2.2 := by
  obtain ⟨x, y, u⟩ := p
  have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, F p)) (x, y, u) :=
    (contDiff_fst.prodMk (contDiff_snd.fst.prodMk hF)).differentiable (by simp) _
  have hl : HasDerivAt (fun t => F (x, y, t)) (deriv (fun t => F (x, y, t)) u) u :=
    ((hF.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable
      (by simp) u).hasDerivAt
  have h1 : HasDerivAt (fun t => F (t, y, u)) (deriv (fun t => F (t, y, u)) x) x :=
    ((hF.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))).differentiable
      (by simp) x).hasDerivAt
  have h2 : HasDerivAt (fun t => F (x, t, u)) (deriv (fun t => F (x, t, u)) y) y :=
    ((hF.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).differentiable
      (by simp) y).hasDerivAt
  rw [fderiv_axis_fst hd ((hasDerivAt_id x).prodMk ((hasDerivAt_const x y).prodMk h1)),
    fderiv_axis_snd hd ((hasDerivAt_const y x).prodMk ((hasDerivAt_id y).prodMk h2)),
    fderiv_axis_thd hd ((hasDerivAt_const u x).prodMk ((hasDerivAt_const u y).prodMk hl))]
  simp [det3]

theorem injective_vertical {F : ℝ × ℝ × ℝ → ℝ}
    (hF : ∀ x y, StrictMono fun t => F (x, y, t)) :
    Injective fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, F p) := by
  rintro ⟨x, y, u⟩ ⟨x', y', u'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, h⟩ := h
  rw [(hF x y).injective h]

/-! ### The stretches -/

/-- The stretch of the cube. -/
def closingStretch (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, stretchLevel p.2.2 + rowBand g p * stretchLift p.2.2)

/-- The stretch near the bottom of the outside. -/
def footStretch (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, stretchLevel p.2.2 + rowBand g p *
    (footShare p.2.2 * 2 + (1 - footShare p.2.2) * (footLift g - (closeMap g p).2.2 / 3)))

theorem contDiff_closingStretch : ContDiff ℝ ∞ (closingStretch g) :=
  contDiff_fst.prodMk (contDiff_snd.fst.prodMk ((contDiff_stretchLevel.comp contDiff_snd.snd).add
    ((contDiff_rowBand g).mul (contDiff_stretchLift.comp contDiff_snd.snd))))

theorem contDiff_footStretch : ContDiff ℝ ∞ (footStretch g) := by
  have hs := contDiff_footShare.comp ((contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (n := ∞)).snd)
  have hc := DefectTQFT.HandlebodyModel.contDiff_closeMap g
  exact contDiff_fst.prodMk (contDiff_snd.fst.prodMk
    ((contDiff_stretchLevel.comp contDiff_snd.snd).add ((contDiff_rowBand g).mul
      ((hs.mul contDiff_const).add ((contDiff_const.sub hs).mul
        (contDiff_const.sub (hc.snd.snd.div_const _)))))))

theorem closingStretch_height_pos (x y u : ℝ) :
    0 < deriv (fun t => stretchLevel t + rowBand g (x, y, t) * stretchLift t) u := by
  have h2 := (contDiff_stretchLift.differentiable (by simp) u).hasDerivAt
  have h1 := (contDiff_stretchLevel.differentiable (by simp) u).hasDerivAt
  have e : (fun t => stretchLevel t + rowBand g (x, y, t) * stretchLift t) =
      fun t => stretchLevel t + rowBand g (x, y, 0) * stretchLift t :=
    funext fun t => by rw [rowBand_height g x y t 0]
  have hd : HasDerivAt (fun t => stretchLevel t + rowBand g (x, y, 0) * stretchLift t) _ u :=
    h1.add (h2.const_mul _)
  rw [e, hd.deriv]
  linarith [deriv_stretchLevel_pos u,
    mul_nonneg (rowBand_nonneg g (x, y, 0)) (monotone_stretchLift.deriv_nonneg (x := u))]

theorem footStretch_height_pos (x y u : ℝ) :
    0 < deriv (fun t => stretchLevel t + rowBand g (x, y, t) *
      (footShare t * 2 + (1 - footShare t) *
        (footLift g - (closeMap g (x, y, t)).2.2 / 3))) u := by
  set z := (closeMap g (x, y, 0)).2.2 with hz
  have h2 := (contDiff_footShare.differentiable (by simp) u).hasDerivAt
  have h1 := (contDiff_stretchLevel.differentiable (by simp) u).hasDerivAt
  have e : (fun t => stretchLevel t + rowBand g (x, y, t) *
      (footShare t * 2 + (1 - footShare t) *
        (footLift g - (closeMap g (x, y, t)).2.2 / 3))) =
      fun t => stretchLevel t + rowBand g (x, y, 0) *
        (footShare t * (2 - (footLift g - z / 3)) + (footLift g - z / 3)) :=
    funext fun t => by
      rw [rowBand_height g x y t 0, show (closeMap g (x, y, t)).2.2 = z from rfl]
      ring
  have hd : HasDerivAt (fun t => stretchLevel t + rowBand g (x, y, 0) *
      (footShare t * (2 - (footLift g - z / 3)) + (footLift g - z / 3))) _ u :=
    h1.add (((h2.mul_const _).add_const _).const_mul _)
  rw [e, hd.deriv]
  have hm : Monotone footShare := fun _ _ h => smoothTransition.monotone (by linarith)
  have hd : 0 ≤ deriv footShare u := hm.deriv_nonneg
  rcases lt_or_ge |z| (1 / 2) with h | h
  · have : 0 ≤ 2 - (footLift g - z / 3) := by linarith [(footLift_mem g).2, (abs_lt.1 h).1]
    linarith [deriv_stretchLevel_pos u,
      mul_nonneg (rowBand_nonneg g (x, y, 0)) (mul_nonneg hd this)]
  · rw [rowBand_eq_zero g (Or.inr h), zero_mul, add_zero]
    exact deriv_stretchLevel_pos u

theorem injective_closingStretch : Injective (closingStretch g) :=
  injective_vertical fun x y => strictMono_of_deriv_pos (closingStretch_height_pos g x y)

theorem injective_footStretch : Injective (footStretch g) :=
  injective_vertical fun x y => strictMono_of_deriv_pos (footStretch_height_pos g x y)

theorem det_closingStretch_pos (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (closingStretch g) p (1, 0, 0)) (fderiv ℝ (closingStretch g) p (0, 1, 0))
      (fderiv ℝ (closingStretch g) p (0, 0, 1)) :=
  lt_of_lt_of_eq (closingStretch_height_pos g p.1 p.2.1 p.2.2)
    (det3_fderiv_vertical (contDiff_closingStretch g).snd.snd p).symm

theorem det_footStretch_pos (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (footStretch g) p (1, 0, 0)) (fderiv ℝ (footStretch g) p (0, 1, 0))
      (fderiv ℝ (footStretch g) p (0, 0, 1)) :=
  lt_of_lt_of_eq (footStretch_height_pos g p.1 p.2.1 p.2.2)
    (det3_fderiv_vertical (contDiff_footStretch g).snd.snd p).symm

/-! ### The squeeze across -/

/-- The width of the cube near the bottom: the scale of the row. -/
def footWidth (u : ℝ) : ℝ :=
  rowScale g / (4 * g + 12) + smoothTransition (4 * u + 3) * (1 - rowScale g / (4 * g + 12))

theorem rowScale_le : rowScale g ≤ bendHeight g / 6 := by
  have h : layer ≤ 1 := by
    have := Real.sqrt_le_one.2 DefectTQFT.HandlebodyModel.edge_le_one
    unfold layer
    linarith
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (bendHeight_pos g).le h) (by norm_num)

theorem footWidth_pos (u : ℝ) : 0 < footWidth g u := by
  have hM : (1 : ℝ) ≤ 4 * g + 12 := by linarith [g.cast_nonneg (α := ℝ)]
  have h0 : 0 < rowScale g / (4 * g + 12) := div_pos (rowScale_pos g) (by linarith)
  have h1 : rowScale g / (4 * g + 12) ≤ 1 :=
    (div_le_one (by linarith)).2 (by linarith [rowScale_le g, bendHeight_le g])
  exact add_pos_of_pos_of_nonneg h0 (mul_nonneg (smoothTransition.nonneg _) (by linarith))

theorem footWidth_of_le {u : ℝ} (h : u ≤ -(3 / 4)) :
    footWidth g u = rowScale g / (4 * g + 12) := by
  rw [footWidth, smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

theorem footWidth_of_ge {u : ℝ} (h : -(1 / 2) ≤ u) : footWidth g u = 1 := by
  rw [footWidth, smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The squeeze across near the bottom. -/
def footSqueeze (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + footWidth g p.2.2 * (p.1 - 1 / 2), p.2.1, p.2.2)

theorem contDiff_footSqueeze : ContDiff ℝ ∞ (footSqueeze g) := by
  have hw : ContDiff ℝ ∞ (footWidth g) :=
    contDiff_const.add ((smoothTransition.contDiff.comp (by fun_prop)).mul contDiff_const)
  exact (contDiff_const.add ((hw.comp contDiff_snd.snd).mul
    (contDiff_fst.sub contDiff_const))).prodMk contDiff_snd

theorem injective_footSqueeze : Injective (footSqueeze g) := by
  rintro ⟨x, y, u⟩ ⟨x', y', u'⟩ h
  simp only [footSqueeze, Prod.mk.injEq, add_right_inj] at h
  obtain ⟨h, rfl, rfl⟩ := h
  rw [show x = x' by linarith [mul_left_cancel₀ (footWidth_pos g u).ne' h]]

theorem det_footSqueeze_pos (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (footSqueeze g) p (1, 0, 0)) (fderiv ℝ (footSqueeze g) p (0, 1, 0))
      (fderiv ℝ (footSqueeze g) p (0, 0, 1)) := by
  obtain ⟨x, y, u⟩ := p
  have hd := (contDiff_footSqueeze g).differentiable (by simp) (x, y, u)
  have hw : HasDerivAt (footWidth g) (deriv (footWidth g) u) u :=
    ((contDiff_const.add ((smoothTransition.contDiff.comp (by fun_prop)).mul contDiff_const) :
      ContDiff ℝ ∞ (footWidth g)).differentiable (by simp) u).hasDerivAt
  rw [fderiv_axis_fst hd ((((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).const_mul
      (footWidth g u)).const_add (1 / 2) |>.prodMk ((hasDerivAt_const x y).prodMk
        (hasDerivAt_const x u))),
    fderiv_axis_snd hd ((hasDerivAt_const y (1 / 2 + footWidth g u * (x - 1 / 2))).prodMk
      ((hasDerivAt_id y).prodMk (hasDerivAt_const y u))),
    fderiv_axis_thd hd (((hw.mul_const (x - 1 / 2)).const_add (1 / 2)).prodMk
      ((hasDerivAt_const u y).prodMk (hasDerivAt_id u)))]
  simpa [det3] using footWidth_pos g u

/-! ### The frames -/

/-- The double height, with the bottom of the cube at minus one. -/
def doubleHeight (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, 2 * p.2.2 - 1)

theorem contDiff_doubleHeight : ContDiff ℝ ∞ doubleHeight := by
  unfold doubleHeight
  fun_prop

theorem det_doubleHeight_pos (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ doubleHeight p (1, 0, 0)) (fderiv ℝ doubleHeight p (0, 1, 0))
      (fderiv ℝ doubleHeight p (0, 0, 1)) := by
  refine lt_of_lt_of_eq ?_ (det3_fderiv_vertical (F := fun p => 2 * p.2.2 - 1) (by fun_prop) p).symm
  simp

theorem det_comp_pos {f f' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ContDiff ℝ ∞ f') {p : ℝ × ℝ × ℝ}
    (h : 0 < det3 (fderiv ℝ f (f' p) (1, 0, 0)) (fderiv ℝ f (f' p) (0, 1, 0))
      (fderiv ℝ f (f' p) (0, 0, 1)))
    (h' : 0 < det3 (fderiv ℝ f' p (1, 0, 0)) (fderiv ℝ f' p (0, 1, 0))
      (fderiv ℝ f' p (0, 0, 1))) :
    0 < det3 (fderiv ℝ (f ∘ f') p (1, 0, 0)) (fderiv ℝ (f ∘ f') p (0, 1, 0))
      (fderiv ℝ (f ∘ f') p (0, 0, 1)) := by
  rw [fderiv_comp p (hf.differentiable (by simp) _) (hf'.differentiable (by simp) _)]
  simp only [ContinuousLinearMap.comp_apply]
  rw [det3_map]
  exact mul_pos h h'

/-- **The frame of the closing**: the stretched cube, bent. -/
def closingFrame : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  closingBend g s ∘ closingStretch g ∘ doubleHeight

/-- **The frame of the part in the outside.** -/
def cofillingFrame : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  closingBend g s ∘ footStretch g ∘ footSqueeze g ∘ doubleHeight

theorem contDiff_closingFrame : ContDiff ℝ ∞ (closingFrame g s) :=
  (contDiff_closingBend g s).comp ((contDiff_closingStretch g).comp contDiff_doubleHeight)

theorem contDiff_cofillingFrame : ContDiff ℝ ∞ (cofillingFrame g s) :=
  (contDiff_closingBend g s).comp ((contDiff_footStretch g).comp
    ((contDiff_footSqueeze g).comp contDiff_doubleHeight))

theorem injective_doubleHeight : Injective doubleHeight := fun p q h => by
  simp only [doubleHeight, Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 (by linarith [h.2.2]))

theorem injective_closingFrame : Injective (closingFrame g s) :=
  (injective_closingBend g s).comp ((injective_closingStretch g).comp injective_doubleHeight)

theorem injective_cofillingFrame : Injective (cofillingFrame g s) :=
  (injective_closingBend g s).comp ((injective_footStretch g).comp
    ((injective_footSqueeze g).comp injective_doubleHeight))

theorem det_closingFrame_pos (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (closingFrame g s) p (1, 0, 0)) (fderiv ℝ (closingFrame g s) p (0, 1, 0))
      (fderiv ℝ (closingFrame g s) p (0, 0, 1)) :=
  det_comp_pos (contDiff_closingBend g s)
    ((contDiff_closingStretch g).comp contDiff_doubleHeight) (det_closingBend_pos g s _)
    (det_comp_pos (contDiff_closingStretch g) contDiff_doubleHeight (det_closingStretch_pos g _)
      (det_doubleHeight_pos p))

theorem det_cofillingFrame_pos (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (cofillingFrame g s) p (1, 0, 0))
      (fderiv ℝ (cofillingFrame g s) p (0, 1, 0)) (fderiv ℝ (cofillingFrame g s) p (0, 0, 1)) :=
  det_comp_pos (contDiff_closingBend g s)
    ((contDiff_footStretch g).comp ((contDiff_footSqueeze g).comp contDiff_doubleHeight))
    (det_closingBend_pos g s _)
    (det_comp_pos (contDiff_footStretch g)
      ((contDiff_footSqueeze g).comp contDiff_doubleHeight) (det_footStretch_pos g _)
      (det_comp_pos (contDiff_footSqueeze g) contDiff_doubleHeight (det_footSqueeze_pos g _)
        (det_doubleHeight_pos p)))

/-- **Away from the bottom the two frames agree.** -/
theorem cofillingFrame_eventuallyEq {p : ℝ × ℝ × ℝ} (hp : 7 / 16 < p.2.2) :
    cofillingFrame g s =ᶠ[𝓝 p] closingFrame g s := by
  filter_upwards [(isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).mem_nhds hp]
    with r hr
  have h1 : -(1 / 8) ≤ 2 * r.2.2 - 1 := by
    change 7 / 16 < r.2.2 at hr
    linarith
  have h2 : footShare (2 * r.2.2 - 1) = 1 :=
    smoothTransition.one_of_one_le (by linarith)
  simp [cofillingFrame, closingFrame, footSqueeze, footStretch, closingStretch, doubleHeight,
    footWidth_of_ge g (show -(1 / 2) ≤ 2 * r.2.2 - 1 by linarith), h2, stretchLift_of_ge h1]

/-- **At the bottom the second frame is vertical over the row.** -/
theorem cofillingFrame_of_low {p : ℝ × ℝ × ℝ} (hτ : p.2.2 ∈ Icc 0 (1 / 8))
    (hx : |p.1 - 1 / 2| ≤ 1 / 2) (hq : (closeMap g p).1 ≤ 1) :
    cofillingFrame g s p = (s.extend (closeMap g p).1, 27 / 10 - rowScale g * (p.1 - 1 / 2),
      collarHeightAt g 0 + 2 / 5 * p.2.2) := by
  obtain ⟨x, y, τ⟩ := p
  have hM : (4 * (g : ℝ) + 12) ≠ 0 := by positivity
  have hq' : (3 * (g : ℝ) + 6) * (2 * y - 1) - 3 / 2 ≤ 1 := hq
  set c := rowScale g / (4 * g + 12) with hc
  set z := rowScale g * (x - 1 / 2) with hz
  have hcz : (4 * (g : ℝ) + 12) * (c * (x - 1 / 2)) = z := by
    rw [hc, hz]
    field_simp
  have hzle : |z| ≤ rowScale g / 2 := by
    rw [hz, abs_mul, abs_of_pos (rowScale_pos g)]
    nlinarith [rowScale_pos g]
  have hS := rowScale_le g
  have hH0 := bendHeight_le g
  have hw : footSqueeze g (doubleHeight (x, y, τ)) =
      (1 / 2 + c * (x - 1 / 2), y, 2 * τ - 1) := by
    simp [footSqueeze, doubleHeight, footWidth_of_le g (show 2 * τ - 1 ≤ -(3 / 4) by
      linarith [hτ.2]), hc]
  have hsh : footShare (2 * τ - 1) = 0 := smoothTransition.zero_of_nonpos (by linarith [hτ.2])
  have hb : rowBand g (1 / 2 + c * (x - 1 / 2), y, 2 * τ - 1) = 1 := by
    refine rowBand_eq_one g hq' ?_
    simp only [closeMap, add_sub_cancel_left, hcz]
    linarith
  have hv : bendHeight g / 20 ≤ collarHeightAt g 0 + 2 / 5 * τ - z := by
    have hH : bendHeight g ≤ collarHeightAt g 0 :=
      (min_le_right _ _).trans ((strictAnti_collarHeightAt g).antitone (by norm_num))
    linarith [(abs_le.1 hzle).2, hτ.1, bendHeight_pos g]
  show closingBend g s (footStretch g (footSqueeze g (doubleHeight (x, y, τ)))) = _
  simp only [hw, footStretch, hsh, hb, zero_mul, zero_add, one_mul, sub_zero,
    stretchLevel_of_le (show 2 * τ - 1 ≤ 27 / 100 by linarith [hτ.2])]
  simp only [closingBend, bendShear, closeMap, add_sub_cancel_left, hcz, leftCut_of_le hq',
    one_mul, footLift, stretchLevel_of_le (show (-1 : ℝ) ≤ 27 / 100 by norm_num)]
  rw [bendShift_of_ge g (by linarith)]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ring

end FieldTheoryResults.DGGPR

end
