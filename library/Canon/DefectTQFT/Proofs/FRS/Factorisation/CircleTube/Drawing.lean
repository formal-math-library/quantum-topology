/-
The drawing of the figures about the new core in the column of the chart.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.Horseshoe

/-!
# The drawing in the column

A figure of the tube about the upper arc of the core is drawn in the column of the chart after a
shear along the vertical, which makes the arc rise and gives the core one maximum, and with the
quarter turn about the middle of the arc left out.  The shear is given by two functions of the
place along the arc, one for the points near the core and below it, one for those above, and
raises the drawing by `ε / 4`, so that the slice at the lower pole lies where the bend is flat.
The upper one bends down towards the upper pole, so that the arc rises there where its place
stands still.

## Main definitions

* `DefectTQFT.FRS.Horseshoe.columnUndo ε`: the inverse of `columnCoord ε`.
* `DefectTQFT.FRS.Horseshoe.riseShift R`, `DefectTQFT.FRS.Horseshoe.peakShift R`,
  `DefectTQFT.FRS.Horseshoe.archShift R`: the functions of the place, at the radius `R` of the
  bent arc.
* `DefectTQFT.FRS.Horseshoe.shearWeight ε R`: the amount of the shear.
* `DefectTQFT.FRS.Horseshoe.risingPull ε R`: from the tube to the column.

## Main results

* `DefectTQFT.FRS.Horseshoe.shearWeight_slice`: the slice at the lower pole is raised by `ε / 4`.
-/

open Set Real RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.Horseshoe

/-- The inverse of the coordinates of the column. -/
def columnUndo (ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (5 / 12 * p.1 + 1 / 2,
    1 / 2 + artanh ((p.2.1 - π / 2) / (π / 2 + 1 / 8)) /
      (4 * artanh (π / 2 / (π / 2 + 1 / 8))),
    p.2.2 / (50 * ε) + 1 / 2)

/-- The place along the arc of a point of the slab after the bend: the angle of its shadow in the
plane of the slice after the turns across. -/
def sliceAngle (p : ℝ × ℝ × ℝ) : ℝ :=
  π - (spirals (p.1, p.2.1, 0)).2.1

/-- The rise along the arc: `0` at the lower pole, steep up to `1`, then a slope of nearly
`R / 100`. -/
def riseShift (R u : ℝ) : ℝ :=
  8 * R * tanh (2 * u) + R / 100 * u

/-- The rise along the core, with one maximum shortly after `π - 7 / 10`. -/
def peakShift (R u : ℝ) : ℝ :=
  riseShift R u -
    R / 50 * ((u - (π - 7 / 10)) * smoothTransition ((u - (π - 7 / 10)) * (20 / 3)))

/-- The rise of the upper side: less than that of the arc by `9 R / 20` times the square of the
distance to the upper pole, near that pole. -/
def archShift (R u : ℝ) : ℝ :=
  riseShift R u - 9 * R / 20 * ((π - u) ^ 2 * smoothTransition (20 * (9 / 50 - (π - u) ^ 2)))

/-- `1` up to the height `R / 4`, `0` from `R / 2` on: the side of the core. -/
def shearSide (R z : ℝ) : ℝ :=
  smoothTransition ((R / 2 - z) * (4 / R))

/-- `1` about the figures, `0` near the boundary of the column. -/
def shearCutoff (ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  smoothTransition ((400 * ε ^ 2 - p.2.2 ^ 2) / (384 * ε ^ 2)) *
    smoothTransition (2 * (1 - p.1 ^ 2)) *
    (smoothTransition ((p.2.1 + 1 / 10) * 20) * smoothTransition ((π + 1 / 10 - p.2.1) * 20))

/-- The amount of the shear at a point of the slab after the bend; none below the slice near the
lower verticals. -/
def shearWeight (ε R : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (1 - lowerWeight (p.1 / ε)) * shearCutoff ε p *
    (archShift R (sliceAngle p) + ε / 4 +
      shearSide R p.2.2 * (peakShift R (sliceAngle p) - archShift R (sliceAngle p)))

/-- The turns about the two verticals undone, the one in the middle left out. -/
def polesUndo (ε : ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  discTurn π (fun η => -poleTurn ε η) (poleRadius ε) ∘
    discTurn 0 (fun η => -poleTurn ε η) (poleRadius ε)

/-- The shear. -/
def risingShear (ε R : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, p.2.2 + shearWeight ε R p)

/-- From the tube to the column, in which the figures are drawn. -/
def risingPull (ε R : ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  columnUndo ε ∘ bendUndo ε ∘ risingShear ε R ∘ polesUndo ε ∘ spiralsUndo ∘ tubeUndo

variable {ε R : ℝ}

theorem contDiff_sliceAngle : ContDiff ℝ ∞ sliceAngle := by
  have hs : ContDiff ℝ ∞ spirals := (contDiff_spiral π 1).comp (contDiff_spiral 0 (-1))
  have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, (0 : ℝ)) := by fun_prop
  exact contDiff_const.sub (contDiff_fst.comp (contDiff_snd.comp (hs.comp hg)))

theorem contDiff_riseShift : ContDiff ℝ ∞ (riseShift R) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => tanh t := by
    rw [show (fun t : ℝ => tanh t) = fun t => sinh t / cosh t from funext tanh_eq_sinh_div_cosh]
    exact contDiff_sinh.div contDiff_cosh fun t => (cosh_pos t).ne'
  exact (contDiff_const.mul (h.comp (by fun_prop))).add (contDiff_const.mul contDiff_id)

theorem contDiff_archShift : ContDiff ℝ ∞ (archShift R) := by
  have h : ContDiff ℝ ∞ fun u : ℝ => (π - u) ^ 2 := by fun_prop
  exact contDiff_riseShift.sub (contDiff_const.mul
    (h.mul (smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub h)))))

theorem contDiff_peakShift : ContDiff ℝ ∞ (peakShift R) :=
  contDiff_riseShift.sub (contDiff_const.mul
    ((contDiff_id.sub contDiff_const).mul (smoothTransition.contDiff.comp (by fun_prop))))

theorem contDiff_shearCutoff : ContDiff ℝ ∞ (shearCutoff ε) :=
  ((smoothTransition.contDiff.comp (by fun_prop)).mul
    (smoothTransition.contDiff.comp (by fun_prop))).mul
    ((smoothTransition.contDiff.comp (by fun_prop)).mul
      (smoothTransition.contDiff.comp (by fun_prop)))

/-- The shear is smooth. -/
theorem contDiff_shearWeight : ContDiff ℝ ∞ (shearWeight ε R) := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => shearSide R p.2.2 :=
    smoothTransition.contDiff.comp (by fun_prop)
  exact ((contDiff_const.sub (contDiff_lowerWeight.comp (by fun_prop))).mul
    contDiff_shearCutoff).mul
      (((contDiff_archShift.comp contDiff_sliceAngle).add contDiff_const).add
      (hs.mul ((contDiff_peakShift.comp contDiff_sliceAngle).sub
        (contDiff_archShift.comp contDiff_sliceAngle))))

theorem contDiff_polesUndo : ContDiff ℝ ∞ (polesUndo ε) :=
  (contDiff_discTurn _ contDiff_poleTurn.neg contDiff_poleRadius).comp
    (contDiff_discTurn _ contDiff_poleTurn.neg contDiff_poleRadius)

/-- Points in front of the slice are not turned about the verticals. -/
theorem polesUndo_of_ge (hε : 0 < ε) {p : ℝ × ℝ × ℝ} (h : -(ε / 16) ≤ p.1) :
    polesUndo ε p = p := by
  have hd : ∀ c, discTurn c (fun η => -poleTurn ε η) (poleRadius ε) p = p := fun c =>
    discTurn_of_zero (by rw [poleTurn_of_ge hε h, neg_zero, zero_mul])
  rw [polesUndo, Function.comp_apply, hd, hd]

/-- Smooth as far as the slab after the bend. -/
theorem contDiff_risingShear : ContDiff ℝ ∞ (risingShear ε R) :=
  contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
    ((contDiff_snd.comp contDiff_snd).add contDiff_shearWeight))

/-- In the slice at the lower pole the place along the arc is `0`. -/
theorem sliceAngle_slice {x z : ℝ} (hx : |x - π| ≤ 1 / 4) : sliceAngle (0, x, z) = 0 := by
  have hπ := pi_gt_three
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have hq : (x - π) ^ 2 + (0 : ℝ) ^ 2 ≤ 49 / 400 := by nlinarith
  simp only [sliceAngle, spirals, Function.comp_apply]
  rw [spiral_of_far _ (c := 0) (p := (0, x, 0)) (by nlinarith)]
  simp only [spiral, one_mul, spiralTurn_of_le hq, planeSpin, cos_pi_div_two, sin_pi_div_two]
  ring

/-- **The slice at the lower pole is raised by `ε / 4`** where the cutoff is `1`. -/
theorem shearWeight_slice (hε : 0 < ε) {x z : ℝ} (hx : |x - π| ≤ 1 / 20) (hz : |z| ≤ 4 * ε) :
    shearWeight ε R (0, x, z) = ε / 4 := by
  have h : riseShift R 0 = 0 := by simp [riseShift]
  have ha : archShift R 0 = 0 := by
    rw [archShift, h, smoothTransition.zero_of_nonpos (by nlinarith [pi_gt_three])]
    ring
  have h' : peakShift R 0 = 0 := by
    rw [peakShift, h, smoothTransition.zero_of_nonpos (by nlinarith [pi_gt_three])]
    ring
  have hl : lowerWeight ((0 : ℝ) / ε) = 0 := lowerWeight_div_of_ge hε (by linarith)
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  have hc : shearCutoff ε (0, x, z) = 1 := by
    simp only [shearCutoff]
    rw [smoothTransition.one_of_one_le (x := (400 * ε ^ 2 - z ^ 2) / (384 * ε ^ 2)) (by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_abs z, abs_nonneg z]),
      smoothTransition.one_of_one_le (x := 2 * (1 - (0 : ℝ) ^ 2)) (by norm_num),
      smoothTransition.one_of_one_le (x := (x + 1 / 10) * 20) (by linarith [pi_gt_three]),
      smoothTransition.one_of_one_le (x := (π + 1 / 10 - x) * 20) (by linarith)]
    ring
  rw [shearWeight, hl, hc, sliceAngle_slice (hx.trans (by norm_num)), ha, h']
  ring

end DefectTQFT.FRS.Horseshoe

end
