/-
The crossing-free order of the loop of a side of the two-point sphere on its screen.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.SideCurve
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BallLoop.Lifted

/-!
# The loop of a side on its screen

On the screen of its side the loop has the crossing-free order of the loop of an arc ball: the
left ribbon rises from the square at the bottom, the turning one rises, turns running to the left
and comes down on the square on the diameter from above. It is framed so that it has the value of
that loop.

## Main definitions

* `DefectTQFT.FRS.SphereSketch.sideStrand`, `DefectTQFT.FRS.SphereSketch.sideFraming`.
* `DefectTQFT.FRS.SphereSketch.edgeAcross`, `DefectTQFT.FRS.SphereSketch.edgeHeight`: the squares.

## Main results

* `DefectTQFT.FRS.SphereSketch.isBallLoopOrdered_side`: the order.
-/

open Set Real Filter
open RibbonGraphB (openCube openSquare)
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.SphereSketch

/-- The places on the loop at which its two ribbons start and end. -/
def sideEnds (above : Bool) : Fin 2 → ℝ × ℝ :=
  ![(1 + outerRate true above, 51 / 100), (-(1 + outerRate false above), 49 / 100)]

/-- The place on the loop at a time of a ribbon. -/
def sideTime (above : Bool) (r : Fin 2) (s : ℝ) : ℝ :=
  (1 - s) * (sideEnds above r).1 + s * (sideEnds above r).2

/-- A ribbon on the screen. -/
def sideStrand (above : Bool) (r : Fin 2) (s : ℝ) : ℝ × ℝ × ℝ :=
  sideScreen above (sideCurve above (sideTime above r s))

/-- Its framing. -/
def sideFraming (above : Bool) (r : Fin 2) (s : ℝ) : ℝ × ℝ × ℝ :=
  fderiv ℝ (sideScreen above) (sideCurve above (sideTime above r s))
    (sideFrame above (sideTime above r s))

/-- The sideways coordinates of the two squares on the screen. -/
def edgeAcross (above : Bool) (δ : ℝ) : Fin 2 → ℝ → ℝ :=
  ![fun x => 1 / 2 + ((Rect.cap above).sides.1.1 +
      ((Rect.cap above).sides.1.2 - (Rect.cap above).sides.1.1) * x +
        3 / 2 * sideSlope above) / 40,
    fun x => 1 / 2 - sideSlope above * (1 - 2 * (δ * (x - 1 / 2))) / 4000]

/-- Their heights. -/
def edgeHeight (above : Bool) : Fin 2 → ℝ → ℝ :=
  ![fun t => ((Rect.cap above).sides.2.1 +
      ((Rect.cap above).sides.2.2 - (Rect.cap above).sides.2.1) * t -
        400 / sideSlope above + 260) / 300,
    fun t => (191 - (1 - 2 * t) / 5) / 300]

/-- The place on its square at which a ribbon starts or ends. -/
def edgeLeg (above : Bool) (r : Fin 2) (e : Bool) : ℝ :=
  if e then 1 / 2 else
    (bottomPlace (r == 0) above - (Rect.cap above).sides.1.1) /
      ((Rect.cap above).sides.1.2 - (Rect.cap above).sides.1.1)

theorem hasDerivAt_sideTime (above : Bool) (r : Fin 2) (s : ℝ) :
    HasDerivAt (sideTime above r) ((sideEnds above r).2 - (sideEnds above r).1) s :=
  ((((hasDerivAt_id' s).const_sub 1).mul_const (sideEnds above r).1).fun_add
    ((hasDerivAt_id' s).mul_const (sideEnds above r).2)).congr_deriv (by ring)

theorem sideTime_mem_left (above : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    sideTime above 0 s ∈ Icc (51 / 100) (1 + outerRate true above) := by
  have h := outerRate_pos true above
  simp only [sideTime, sideEnds, Matrix.cons_val_zero]
  constructor <;> nlinarith [hs.1, hs.2]

theorem sideTime_mem_right (above : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    sideTime above 1 s ∈ Icc (-(1 + outerRate false above)) (49 / 100) := by
  have h := outerRate_pos false above
  simp only [sideTime, sideEnds, Matrix.cons_val_one, Matrix.cons_val_zero]
  constructor <;> nlinarith [hs.1, hs.2]

theorem sideTime_right_mono (above : Bool) {s s' : ℝ} (h : s < s') :
    sideTime above 1 s < sideTime above 1 s' := by
  have := outerRate_pos false above
  simp only [sideTime, sideEnds, Matrix.cons_val_one, Matrix.cons_val_zero]
  nlinarith

theorem sideStrand_snd_snd (above : Bool) (r : Fin 2) (s : ℝ) :
    (sideStrand above r s).2.2 = (curveHeight above (sideTime above r s) + 260) / 300 :=
  rfl

theorem innerSlide_innerLevel_of_le {z : ℝ} (h : |z| ≤ 9 / 10) :
    innerSlide (innerLevel (innerRadius z)) = 0 ∧
      deriv innerSlide (innerLevel (innerRadius z)) = 0 := by
  have hr : innerRadius z ≤ 96 / 100 := by
    linarith [innerRadius_le_abs_add z, (innerPush_mem z).2]
  have hL : innerLevel (innerRadius z) < 39 / 40 := by
    refine (strictMono_innerLevel.monotone hr).trans_lt ?_
    rw [innerLevel_of_ge (by norm_num)]
    norm_num
  exact ⟨innerSlide_of_le hL.le, deriv_innerSlide_of_lt hL⟩

/-- Up to the middle the level of the diameter is not positive. -/
theorem innerZ_nonpos {z : ℝ} (h : z ∈ Icc (-1 : ℝ) 0) :
    innerPlace z + innerSlide (innerLevel (innerRadius z)) * scale ≤ 0 := by
  rcases le_or_gt (-(9 / 10)) z with h' | h'
  · rw [(innerSlide_innerLevel_of_le (abs_le.2 ⟨h', by linarith [h.2]⟩)).1, zero_mul, add_zero,
      ← innerPlace_zero]
    exact monotone_innerPlace h.2
  · obtain ⟨-, S2⟩ := innerSlide_mem
      (innerLevel_mem (abs_le.2 ⟨h.1, by linarith [h.2]⟩)).2
    rw [innerPlace_of_ge (by nlinarith), if_neg (by linarith), scale]
    linarith

theorem curveHeight_pole (above b : Bool) :
    curveHeight above (poleLevel b) = poleLevel b - 100 := by
  have h : |poleLevel b| = 1 := by cases b <;> norm_num [poleLevel]
  have h2 : 9 / 40 ≤ poleLevel b ^ 2 := by cases b <;> norm_num [poleLevel]
  rw [curveHeight_inner above h.le, innerRadius_of_ge h2, h, innerLevel_of_ge (by norm_num),
    innerPlace_of_ge h2]
  cases b <;> norm_num [innerSlide, poleLevel]

theorem curveHeight_fiftyone (above : Bool) : curveHeight above (51 / 100) = -(346 / 5) := by
  rw [curveHeight_inner above (abs_le.2 ⟨by norm_num, by norm_num⟩),
    (innerSlide_innerLevel_of_le (abs_le.2 ⟨by norm_num, by norm_num⟩)).1,
    innerRadius_of_ge (by norm_num), innerPlace_of_ge (by norm_num),
    innerLevel_of_le (by norm_num)]
  norm_num

theorem curveHeight_fortynine (above : Bool) : curveHeight above (49 / 100) = -(344 / 5) := by
  rw [curveHeight_inner above (abs_le.2 ⟨by norm_num, by norm_num⟩),
    (innerSlide_innerLevel_of_le (abs_le.2 ⟨by norm_num, by norm_num⟩)).1,
    innerRadius_of_ge (by norm_num), innerPlace_of_ge (by norm_num),
    innerLevel_of_le (by norm_num)]
  norm_num

/-- **Between the middle and the square the loop is above the top of the square.** -/
theorem curveHeight_turn (above : Bool) {z : ℝ} (h0 : 0 < z) (h1 : z < 49 / 100) :
    -(344 / 5) < curveHeight above z := by
  have habs : |z| ≤ 9 / 10 := abs_le.2 ⟨by linarith, by linarith⟩
  have hr1 := abs_le_innerRadius z
  rw [abs_of_pos h0] at hr1
  obtain ⟨p0, p1⟩ := innerPush_mem z
  rw [curveHeight_inner above (habs.trans (by norm_num)), (innerSlide_innerLevel_of_le habs).1,
    innerLevel_of_le (by linarith [innerRadius_le_abs_add z, abs_of_pos h0])]
  have hr2 := sq_sqrt (add_nonneg (sq_nonneg (innerPush z)) (sq_nonneg z))
  rw [show sqrt (innerPush z ^ 2 + z ^ 2) = innerRadius z from rfl] at hr2
  have hP : 0 ≤ innerPlace z := innerPlace_zero ▸ monotone_innerPlace h0.le
  rcases le_or_gt (9 / 40) (z ^ 2) with hz | hz
  · rw [innerPlace_of_ge hz, if_pos h0.le, innerRadius_of_ge hz, abs_of_pos h0]
    linarith
  rcases le_or_gt z (2 / 5) with hz' | hz'
  · have : innerRadius z ≤ 41 / 100 := by nlinarith [innerRadius_pos z]
    linarith
  · have hp : innerPush z ≤ 3 / 100 := by
      have := half_le_smoothStep (show (1 / 250 : ℝ) < 9 / 40 by norm_num)
        (show (1 / 250 + 9 / 40) / 2 ≤ z ^ 2 by nlinarith)
      simp only [innerPush]
      linarith
    have hr : innerRadius z ≤ 476 / 1000 := by nlinarith [innerRadius_pos z]
    have hP' : 3 / 4 ≤ innerPlace z := by
      rw [innerPlace, le_div_iff₀ (innerRadius_add_innerPush_pos z)]
      linarith
    linarith

theorem curveHeight_turn_le (above : Bool) {z : ℝ} (h0 : 0 < z) (h1 : z ≤ 49 / 100) :
    -(344 / 5) ≤ curveHeight above z := by
  rcases h1.eq_or_lt with rfl | h1
  exacts [(curveHeight_fortynine above).ge, (curveHeight_turn above h0 h1).le]

theorem curveHeight_south_le (above : Bool) {z : ℝ} (h : z ≤ -1) :
    curveHeight above z ≤ -101 := by
  have := (curveHeight_strictMonoOn above).monotoneOn (show z ∈ Iic 0 from h.trans (by norm_num))
    (show (-1 : ℝ) ∈ Iic 0 by norm_num) h
  have hp := curveHeight_pole above false
  simp only [poleLevel, Bool.false_eq_true, if_false] at hp
  linarith

theorem le_curveHeight_inner (above : Bool) {z : ℝ} (h : z ∈ Icc (-1 : ℝ) 0) :
    -101 ≤ curveHeight above z := by
  have := (curveHeight_strictMonoOn above).monotoneOn
    (show (-1 : ℝ) ∈ Iic 0 by norm_num) (show z ∈ Iic 0 from h.2) h.1
  have hp := curveHeight_pole above false
  simp only [poleLevel, Bool.false_eq_true, if_false] at hp
  linarith

theorem curveHeight_north_le (above : Bool) {z : ℝ} (h : 1 ≤ z) :
    curveHeight above z ≤ -99 := by
  have := (curveHeight_strictAntiOn above).antitoneOn
    (show (1 : ℝ) ∈ Ici (51 / 100) by norm_num)
    (show z ∈ Ici (51 / 100) from le_trans (by norm_num) h) h
  have hp := curveHeight_pole above true
  simp only [poleLevel, if_true] at hp
  linarith

/-- The sideways coordinate of the loop. -/
def curveAcross (above : Bool) (z : ℝ) : ℝ :=
  sideAcross above (sideCurve above z).2.1 (sideCurve above z).2.2

/-- **At one height the left ribbon is left of the turning one.** -/
theorem curveAcross_lt (above : Bool) {z z' : ℝ} (hz : 51 / 100 ≤ z) (hz' : z' ≤ 49 / 100)
    (e : curveHeight above z = curveHeight above z') :
    curveAcross above z < curveAcross above z' := by
  have hκ := sideSlope_pos above
  have h51 := (curveHeight_strictAntiOn above).antitoneOn
    (show (51 / 100 : ℝ) ∈ Ici (51 / 100) from self_mem_Ici) (show z ∈ Ici _ from hz) hz
  rw [curveHeight_fiftyone] at h51
  rcases lt_or_ge 0 z' with h0 | h0
  · linarith [curveHeight_turn_le above h0 hz']
  rcases le_or_gt z 1 with hin | hout
  · have hzabs : |z| ≤ 1 := abs_le.2 ⟨by linarith, hin⟩
    rcases le_or_gt (-1) z' with hin' | hout'
    · simp only [curveAcross]
      rw [sideAcross_inner above hzabs, sideAcross_inner above (abs_le.2 ⟨hin', by linarith⟩),
        innerPlace_of_ge (by nlinarith), if_pos (by linarith)]
      have := innerZ_nonpos ⟨hin', h0⟩
      have := mul_nonneg (innerSlide_mem (innerLevel_mem hzabs).2).1 scale_pos.le
      nlinarith
    · have h1 := (curveHeight_strictAntiOn above).antitoneOn (show z ∈ Ici _ from hz)
        (show (1 : ℝ) ∈ Ici (51 / 100) by norm_num) hin
      have hp := curveHeight_pole above true
      simp only [poleLevel, if_true] at hp
      linarith [curveHeight_south_le above hout'.le]
  have hN : sideCurve above z = columnPoint true above (poleRun true z) :=
    sideCurve_of_pole true above (by simp [poleLevel]; linarith)
  set Z := poleRun true z
  set X := columnPlace true above Z
  have hH : curveHeight above z = sideHeight above X Z := by rw [curveHeight, hN]; rfl
  obtain ⟨k1, k2⟩ := steep_mem above
  rcases le_or_gt (-1) z' with hin' | hout'
  · have hlow := le_curveHeight_inner above ⟨hin', h0⟩
    have hZ1 : Z ≤ 1 := by
      have := poleRun_le (b := true) (z := z) (by simp [poleLevel]; linarith)
      simpa [poleLevel] using this
    have hH' : -101 ≤ Z + 100 / sideSlope above * knee (-4) (-3) X := by
      rw [← sideHeight, ← hH, e]
      exact hlow
    have hX : -3 < X := by
      by_contra hc
      have := (monotone_knee (show (-4 : ℝ) < -3 by norm_num)) (not_lt.1 hc)
      rw [knee_of_ge (by norm_num) (le_refl (-3 : ℝ))] at this
      nlinarith
    have hZ : 49 / 50 < Z := by
      by_contra hc
      have h' := columnPlace_north_lt_south above (Z' := -(13 / 5)) (not_lt.1 hc)
      rw [columnPlace_of_le false above le_rfl] at h'
      have : bottomPlace false above ≤ -4 := (bottomPlace_mem false above).2
      linarith
    rw [knee_of_ge (by norm_num) hX.le] at hH'
    simp only [curveAcross]
    rw [sideAcross_inner above (abs_le.2 ⟨hin', by linarith⟩), hN, sideAcross, sideHeight]
    show X - sideSlope above / 100 *
      knee (-150) (-120) (Z + 100 / sideSlope above * knee (-4) (-3) X) < _
    rw [knee_of_ge (by norm_num) hX.le, knee_of_ge (by norm_num) (by linarith)]
    have := innerZ_nonpos ⟨hin', h0⟩
    field_simp
    nlinarith
  · have hS : sideCurve above z' = columnPoint false above (poleRun false z') :=
      sideCurve_of_pole false above (by simp [poleLevel]; linarith)
    set Z' := poleRun false z'
    set X' := columnPlace false above Z'
    have hH' : curveHeight above z' = sideHeight above X' Z' := by rw [curveHeight, hS]; rfl
    have hh : sideHeight above X Z = sideHeight above X' Z' := hH.symm.trans (e.trans hH')
    have hXX : X < X' := by
      by_contra hc
      have hk := mul_le_mul_of_nonneg_left
        (monotone_knee (show (-4 : ℝ) < -3 by norm_num) (not_lt.1 hc))
        (show (0 : ℝ) ≤ 100 / sideSlope above by linarith)
      have hZ' := poleRun_le (b := false) (z := z') (by simp [poleLevel]; linarith)
      simp only [poleLevel, Bool.false_eq_true, if_false] at hZ'
      simp only [sideHeight] at hh
      exact hc (columnPlace_north_lt_south above (by linarith))
    simp only [curveAcross, hN, hS]
    show sideAcross above X Z < sideAcross above X' Z'
    simp only [sideAcross, hh]
    linarith

/-- **Where the turning ribbon has one height twice it is further left the second time.** -/
theorem curveAcross_order (above : Bool) {z z' : ℝ} (h : z < z') (hz' : z' ≤ 49 / 100)
    (e : curveHeight above z = curveHeight above z') :
    curveAcross above z' < curveAcross above z := by
  have hκ := sideSlope_pos above
  rcases le_or_gt z' 0 with h0' | h0'
  · exact absurd e ((curveHeight_strictMonoOn above) (show z ∈ Iic 0 from h.le.trans h0') h0' h).ne
  have hS' := (innerSlide_innerLevel_of_le (abs_le.2 ⟨by linarith, by linarith⟩ :
    |z'| ≤ 9 / 10)).1
  have hpos : 0 < innerPlace z' := div_pos h0' (innerRadius_add_innerPush_pos z')
  have hc' : curveAcross above z' = -(sideSlope above / 100 * innerPlace z') := by
    rw [curveAcross, sideAcross_inner above (abs_le.2 ⟨by linarith, by linarith⟩), hS', zero_mul,
      add_zero]
  rcases lt_or_ge z (-1) with hout | hin
  · linarith [curveHeight_south_le above hout.le, curveHeight_turn_le above h0' hz']
  have hzabs : |z| ≤ 1 := abs_le.2 ⟨hin, by linarith⟩
  rw [hc', curveAcross, sideAcross_inner above hzabs]
  rcases le_or_gt z 0 with h0 | h0
  · have := innerZ_nonpos ⟨hin, h0⟩
    nlinarith
  · have hS := (innerSlide_innerLevel_of_le (abs_le.2 ⟨by linarith, by linarith⟩ :
      |z| ≤ 9 / 10)).1
    rw [hS, zero_mul, add_zero]
    have hlt : innerPlace z < innerPlace z' := by
      refine (monotone_innerPlace h.le).lt_of_ne fun heq => ?_
      rw [curveHeight_inner above hzabs,
        curveHeight_inner above (abs_le.2 ⟨by linarith, by linarith⟩), hS, hS', heq] at e
      have := strictMono_innerLevel (strictMonoOn_innerRadius (show z ∈ Ici 0 from h0.le)
        (show z' ∈ Ici 0 from h0'.le) h)
      linarith
    nlinarith

theorem differentiable_curveHeight (above : Bool) : Differentiable ℝ (curveHeight above) :=
  ((contDiff_sideCurve above).snd.snd.add (contDiff_const.mul
    ((contDiff_knee _ _).comp (contDiff_sideCurve above).snd.fst))).differentiable
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)

theorem hasDerivAt_sideStrand (above : Bool) (r : Fin 2) (s : ℝ) :
    HasDerivAt (sideStrand above r) (((sideEnds above r).2 - (sideEnds above r).1) •
      deriv (sideScreen above ∘ sideCurve above) (sideTime above r s)) s :=
  ((((contDiff_sideScreen above).comp (contDiff_sideCurve above)).differentiable (by simp)
    _).hasDerivAt).scomp s (hasDerivAt_sideTime above r s)

theorem deriv_sideStrand_snd_snd (above : Bool) (r : Fin 2) (s : ℝ) :
    (deriv (sideStrand above r) s).2.2 = ((sideEnds above r).2 - (sideEnds above r).1) *
      (deriv (curveHeight above) (sideTime above r s) / 300) := by
  have h1 : HasDerivAt (fun s => (sideStrand above r s).2.2) (deriv (sideStrand above r) s).2.2 s :=
    (hasDerivAt_sideStrand above r s).differentiableAt.hasDerivAt.hasFDerivAt.snd.snd.hasDerivAt
      |>.congr_deriv (by simp)
  have h2 : HasDerivAt (fun s => (sideStrand above r s).2.2) _ s :=
    (((differentiable_curveHeight above _).hasDerivAt.comp s
      (hasDerivAt_sideTime above r s)).add_const 260).div_const 300
  rw [h1.unique h2]
  ring

theorem edgeHeight_low (above : Bool) :
    edgeHeight above 1 0 = (curveHeight above (51 / 100) + 260) / 300 := by
  rw [curveHeight_fiftyone]
  norm_num [edgeHeight]

theorem edgeHeight_high (above : Bool) :
    edgeHeight above 1 1 = (curveHeight above (49 / 100) + 260) / 300 := by
  rw [curveHeight_fortynine]
  norm_num [edgeHeight]

theorem poleRun_capTime (b above : Bool) :
    poleRun b (poleLevel b * (1 + outerRate b above)) = (Ribbon.column b above).ends.1 := by
  have hp : poleLevel b * poleLevel b = 1 := by cases b <;> norm_num [poleLevel]
  rw [poleRun, ← mul_assoc, hp, one_mul, outerRate]
  field_simp [scale_pos.ne']
  ring

theorem sideCurve_capTime (b above : Bool) :
    sideCurve above (poleLevel b * (1 + outerRate b above)) =
      (side above * 2, bottomPlace b above, (Ribbon.column b above).ends.1) := by
  have hp : poleLevel b * poleLevel b = 1 := by cases b <;> norm_num [poleLevel]
  rw [sideCurve_of_pole b above
      (by rw [← mul_assoc, hp, one_mul]; linarith [outerRate_pos b above]),
    poleRun_capTime, columnPoint_bottom b above (column_start_lt_three b above)]

theorem curveHeight_capTime (b above : Bool) :
    (curveHeight above (poleLevel b * (1 + outerRate b above)) + 260) / 300 =
      edgeHeight above 0 1 := by
  rw [curveHeight, sideCurve_capTime, sideHeight,
    knee_of_le (by norm_num) (bottomPlace_mem b above).2]
  cases above <;> simp [edgeHeight, Rect.sides, Ribbon.ends] <;> ring

theorem sideTime_zero (above : Bool) (r : Fin 2) :
    sideTime above r 0 = poleLevel (r == 0) * (1 + outerRate (r == 0) above) := by
  fin_cases r <;> simp [sideTime, sideEnds, poleLevel]

theorem sideTime_one (above : Bool) (r : Fin 2) :
    sideTime above r 1 = if r == 0 then 51 / 100 else 49 / 100 := by
  fin_cases r <;> simp [sideTime, sideEnds]

/-- **The crossing-free order of the loop on the screen.** -/
theorem isBallLoopOrdered_side (above : Bool) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    IsBallLoopOrdered (sideStrand above) (edgeAcross above δ) (edgeHeight above) := by
  have hd : ∀ {x y : ℝ}, (x + 260) / 300 = (y + 260) / 300 ↔ x = y := fun {x y} =>
    ⟨fun h => by linarith, fun h => by rw [h]⟩
  have hl : ∀ {x y : ℝ}, x < y → (x + 260) / 300 < (y + 260) / 300 := fun h => by linarith
  have h0 : ∀ r : Fin 2, (sideStrand above r 0).2.2 = edgeHeight above 0 1 := fun r => by
    rw [sideStrand_snd_snd, sideTime_zero, curveHeight_capTime]
  have hzero : sideTime above 1 0 ≤ -1 := by
    rw [sideTime_zero]
    simp [poleLevel]
    linarith [outerRate_pos false above]
  refine ⟨⟨h0 0, h0 1⟩, ⟨?_, ?_⟩, fun s hs => ?_, fun s hs => ?_, ?_, fun s hs hband => ?_,
    fun s hs s' hs' e => ?_, fun s hs s' hs' hlt e => ?_, fun s hs hflat => ?_⟩
  · rw [sideStrand_snd_snd, sideTime_one, edgeHeight_low]
    rfl
  · rw [sideStrand_snd_snd, sideTime_one, edgeHeight_high]
    rfl
  · rw [deriv_sideStrand_snd_snd]
    refine mul_pos_of_neg_of_neg ?_ (div_neg_of_neg_of_pos
      (deriv_curveHeight_neg above (sideTime_mem_left above hs).1) (by norm_num))
    simp [sideEnds]
    linarith [outerRate_pos true above]
  · rw [← h0 1, sideStrand_snd_snd, sideStrand_snd_snd]
    refine hl ?_
    have hlt := sideTime_right_mono above hs.1
    rcases le_or_gt (sideTime above 1 s) 0 with hc | hc
    · exact curveHeight_strictMonoOn above (show sideTime above 1 0 ∈ Iic 0 from
        hlt.le.trans hc) hc hlt
    · linarith [curveHeight_south_le above hzero,
        curveHeight_turn_le above hc (sideTime_mem_right above (Ioc_subset_Icc_self hs)).2]
  · have hpos := outerRate_pos false above
    refine ⟨(1 + outerRate false above) / (49 / 100 + (1 + outerRate false above)), ?_,
      fun s hs => ?_⟩
    · rw [div_lt_one (by linarith)]
      linarith
    · rw [edgeHeight_high, sideStrand_snd_snd, curveHeight_fortynine]
      refine hl (curveHeight_turn above ?_ ?_)
      · have := (div_lt_iff₀ (by linarith)).1 hs.1
        simp [sideTime, sideEnds]
        nlinarith
      · have h1 := sideTime_right_mono above hs.2
        rw [sideTime_one] at h1
        simpa using h1
  · rw [edgeHeight_low, edgeHeight_high, sideStrand_snd_snd, curveHeight_fiftyone,
      curveHeight_fortynine] at hband
    have h1 := sideTime_right_mono above hs.2
    rw [sideTime_one] at h1
    simp only [Fin.isValue, show ((1 : Fin 2) == 0) = false from rfl, Bool.false_eq_true,
      if_false] at h1
    set z := sideTime above 1 s
    have hz0 : z ≤ 0 := not_lt.1 fun hc => by
      linarith [curveHeight_turn above hc h1, hband.2]
    have hz1 : -1 ≤ z := not_lt.1 fun hc => by
      linarith [curveHeight_south_le above hc.le, hband.1]
    show edgeAcross above δ 1 1 < 1 / 2 + curveAcross above z / 40
    rw [curveAcross, sideAcross_inner above (abs_le.2 ⟨hz1, by linarith⟩)]
    simp only [edgeAcross, Matrix.cons_val_one, Matrix.cons_val_zero]
    nlinarith [innerZ_nonpos ⟨hz1, hz0⟩, sideSlope_pos above, hδ.2, hδ.1]
  · have := curveAcross_lt above (sideTime_mem_left above hs).1
      (sideTime_mem_right above hs').2 (hd.1 (by simpa only [sideStrand_snd_snd] using e))
    show 1 / 2 + curveAcross above _ / 40 < 1 / 2 + curveAcross above _ / 40
    linarith
  · have := curveAcross_order above (sideTime_right_mono above hlt)
      (sideTime_mem_right above hs').2 (hd.1 (by simpa only [sideStrand_snd_snd] using e))
    show 1 / 2 + curveAcross above _ / 40 < 1 / 2 + curveAcross above _ / 40
    linarith
  · have hrate : 0 < (sideEnds above 1).2 - (sideEnds above 1).1 := by
      simp [sideEnds]
      linarith [outerRate_pos false above]
    rw [deriv_sideStrand_snd_snd] at hflat
    have hH := (mul_eq_zero.1 hflat).resolve_left hrate.ne'
    set z := sideTime above 1 s
    have hz : 0 < z := not_le.1 fun hc => by linarith [deriv_curveHeight_pos above hc]
    have hz' := (sideTime_mem_right above hs).2
    have habs : |z| ≤ 9 / 10 := abs_le.2 ⟨by linarith, by linarith⟩
    have hv := inner_velocity above (habs.trans (by norm_num) : |z| ≤ 1)
    rw [(hasDerivAt_sideStrand above 1 s).deriv, hv.deriv,
      (innerSlide_innerLevel_of_le habs).2]
    rw [(hasDerivAt_curveHeight_inner above (habs.trans (by norm_num))).deriv,
      (innerSlide_innerLevel_of_le habs).2] at hH
    simp only [Prod.smul_mk, smul_eq_mul, zero_mul, add_zero]
    have hb : 0 < deriv innerPlace z := by linarith [innerRise_pos hz]
    exact mul_neg_of_pos_of_neg hrate
      (neg_neg_of_pos (div_pos (mul_pos (sideSlope_pos above) hb) (by norm_num)))

end DefectTQFT.FRS.SphereSketch

end
