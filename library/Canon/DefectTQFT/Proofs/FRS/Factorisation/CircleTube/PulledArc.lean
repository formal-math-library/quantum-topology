/-
The bent arc pulled to the drawing.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.Pulled

/-!
# The bent arc in the drawing

The pull keeps the angle along the core, so beside the core it is the passage to the slab followed
by a raise which depends on that angle alone: near the upper pole the arc is above the side of the
core, and farther down the two rises agree.  This gives closed formulas for the pull near the arc
and hence its derivatives.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.Horseshoe.arcPulled_formula`: the pulled arc between the two lines.
* `DefectTQFT.FRS.Horseshoe.arcPulled_place`, `DefectTQFT.FRS.Horseshoe.arcPulled_depth`: its place
  and depth are those of the core at the same angle, but in the middle turn.
* `DefectTQFT.FRS.Horseshoe.risingPull_near_axis`: the pull near the arc.
-/

open Set Real Filter
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.Horseshoe

variable {ε R : ℝ}

/-! ### The steps before the shear -/

/-- The turns across forget the vertical. -/
theorem spiralsUndo_snd_snd (p : ℝ × ℝ × ℝ) : (spiralsUndo p).2.2 = p.2.2 :=
  rfl

/-- The place along the arc of a point of the tube, after the turns across, is its angle. -/
theorem sliceAngle_spiralsUndo_tubeUndo (q : ℝ × ℝ × ℝ) :
    sliceAngle (spiralsUndo (tubeUndo q)) = q.1 := by
  set p := tubeUndo q with hp
  have e : ((spiralsUndo p).1, (spiralsUndo p).2.1, (0 : ℝ)) = spiralsUndo (p.1, p.2.1, 0) := rfl
  rw [sliceAngle, e, spirals_spiralsUndo]
  exact sub_sub_cancel π q.1

/-- Between the two turns across there is none. -/
theorem spiralsUndo_middle {h x z : ℝ} (hx : x ∈ Icc (3 / 5) (π - 3 / 5)) :
    spiralsUndo (h, x, z) = (h, x, z) := by
  simp only [spiralsUndo, Function.comp_apply]
  rw [spiral_of_far _ (c := π) (p := (h, x, z)) (by nlinarith [sq_nonneg h, hx.2, hx.1]),
    spiral_of_far _ (c := 0) (p := (h, x, z)) (by nlinarith [sq_nonneg h, hx.1])]

theorem tubeTurn_mem (x : ℝ) : tubeTurn x ∈ Icc 0 π :=
  ⟨mul_nonneg pi_pos.le (smoothTransition.nonneg _),
    mul_le_of_le_one_right pi_pos.le (smoothTransition.le_one _)⟩

/-- Outside the middle turn the half turn is over or has not begun. -/
theorem sin_tubeTurn_eq_zero {v : ℝ} (h : v ∉ Ioo (4 / 5) (6 / 5)) : sin (tubeTurn v) = 0 := by
  rcases not_and_or.1 h with h | h <;> rw [not_lt] at h
  · rw [tubeTurn_of_le h, sin_pi]
  · rw [tubeTurn_of_ge h, sin_zero]

theorem sin_tubeTurn_pos {v : ℝ} (h : v ∈ Ioo (4 / 5) (6 / 5)) : 0 < sin (tubeTurn v) := by
  refine sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (smoothTransition.pos_of_pos ?_))
    (mul_lt_of_lt_one_right pi_pos (smoothTransition.lt_one_of_lt_one ?_))
  · linarith [h.2]
  · linarith [h.1]

/-- **The steps before the shear over the core**, on the side of the arc: the place is that of
the core at the same angle, and so is the depth outside the middle turn. -/
theorem axis_eq (u a : ℝ) :
    spiralsUndo (tubeUndo (u, a, 0)) =
      ((spiralsUndo (0, π - u, 0)).1 - a * sin (tubeTurn (π - u)),
        (spiralsUndo (0, π - u, 0)).2.1, a * cos (tubeTurn (π - u))) := by
  have hπ := pi_gt_three
  have e0 : tubeUndo (u, a, 0) =
      (-a * sin (tubeTurn (π - u)), π - u, a * cos (tubeTurn (π - u))) := by
    simp only [tubeUndo, planeSpin, cos_neg, sin_neg]
    refine Prod.ext ?_ (Prod.ext rfl ?_) <;> dsimp only <;> ring
  rw [e0]
  by_cases hm : π - u ∈ Ioo (4 / 5) (6 / 5)
  · have h1 : π - u ∈ Icc (3 / 5) (π - 3 / 5) := ⟨by linarith [hm.1], by linarith [hm.2]⟩
    simp only [spiralsUndo_middle h1, zero_sub, neg_mul]
  · rw [sin_tubeTurn_eq_zero hm, mul_zero, mul_zero, sub_zero]
    exact Prod.ext rfl (Prod.ext rfl (spiralsUndo_snd_snd _))

/-- Where the core and its side lie before the shear. -/
theorem axis_mem {u a : ℝ} (hu : u ∈ Icc 0 π) (ha : a ∈ Icc (-(3 / 5)) 0) :
    (spiralsUndo (tubeUndo (u, a, 0))).1 ∈ Icc 0 (3 / 5) ∧
      (spiralsUndo (tubeUndo (u, a, 0))).2.1 ∈ Icc 0 π := by
  obtain ⟨h, x, e, hh, hx⟩ := exists_corePlace hu
  rw [axis_eq, e]
  refine ⟨?_, hx⟩
  by_cases hm : π - u ∈ Ioo (4 / 5) (6 / 5)
  · have h0 : h = 0 := by
      rw [spiralsUndo_middle ⟨by linarith [hm.1], by linarith [hm.2, pi_gt_three]⟩] at e
      exact (congrArg Prod.fst e).symm
    have hs := sin_le_one (tubeTurn (π - u))
    have hs0 := (sin_tubeTurn_pos hm).le
    simp only [h0, zero_sub]
    exact ⟨by nlinarith [ha.2], by nlinarith [ha.1, ha.2]⟩
  · simpa [sin_tubeTurn_eq_zero hm] using hh

/-! ### The pull near the arc -/

/-- The pull where the steps before the shear end in the box on which the raise is in force. -/
theorem risingPull_of_mem (hε : 0 < ε) (hR : 0 < R) {u a b h x z : ℝ}
    (e : spiralsUndo (tubeUndo (u, a, b)) = (h, x, z)) (hh : h ∈ Icc (-(ε / 16)) (7 / 10))
    (hε1 : ε ≤ 1) (hx : x ∈ Icc (-(1 / 20)) (π + 1 / 20)) (hz : |z| ≤ 4 * ε)
    (hside : π - u > 7 / 10 ∨ R / 2 ≤ z) (hpos : 0 ≤ z + ε / 4 + archShift R u) :
    risingPull ε R (u, a, b) = columnUndo ε (h, x, z + ε / 4 + archShift R u) := by
  have hzero : shearSide R z * (peakShift R u - archShift R u) = 0 := by
    rcases hside with hs | hs
    · rw [archShift, peakShift, smoothTransition.zero_of_nonpos
          (x := 20 * (9 / 50 - (π - u) ^ 2)) (by nlinarith),
        smoothTransition.zero_of_nonpos (x := (u - (π - 7 / 10)) * (20 / 3)) (by linarith)]
      ring
    · rw [shearSide, smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), zero_mul]
  have hu : sliceAngle (h, x, z) = u := by rw [← e, sliceAngle_spiralsUndo_tubeUndo]
  have hw : z + shearWeight ε R (h, x, z) = z + ε / 4 + archShift R u := by
    rw [shearWeight, lowerWeight_div_of_ge hε hh.1,
      shearCutoff_eq_one hε (abs_le.2 ⟨by linarith [hh.1], hh.2⟩) hx hz, hu, hzero]
    ring
  simp only [risingPull, Function.comp_apply, e, polesUndo_of_ge hε (p := (h, x, z)) hh.1,
    risingShear, hw, bendUndo, lowerWeight_div_of_ge hε hh.1, mul_zero, zero_mul, add_zero,
    cubeDepth_of_nonneg (div_nonneg hpos hε.le)]

/-- The upper side keeps above the slice over the tube of radius `ε / 32`. -/
theorem zero_lt_level (hR : 0 < R) (hRε : R ≤ ε / 256) {u z : ℝ} (hu : 0 ≤ u)
    (hz : |z| ≤ ε / 16) : 0 < z + ε / 4 + archShift R u := by
  linarith [(archShift_mem hR u).1, riseShift_nonneg hR hu, (abs_le.1 hz).1]

/-- **The pull near the arc**: the turns, then the raise along the upper side. -/
theorem risingPull_near_axis (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRε : R ≤ ε / 256)
    {u a : ℝ} (hu : u ∈ Icc 0 π) (ha : a ∈ Icc (-(ε / 32)) 0)
    (hside : 7 / 10 < π - u ∨ R / 2 < a * cos (tubeTurn (π - u))) :
    risingPull ε R =ᶠ[𝓝 (u, a, 0)] fun q => columnUndo ε
      ((spiralsUndo (tubeUndo q)).1, (spiralsUndo (tubeUndo q)).2.1,
        (tubeUndo q).2.2 + ε / 4 + archShift R q.1) := by
  have hs : ContDiff ℝ ∞ spiralsUndo := (contDiff_spiral 0 1).comp (contDiff_spiral π (-1))
  have hc : Continuous fun q => spiralsUndo (tubeUndo q) :=
    hs.continuous.comp contDiff_tubeUndo.continuous
  obtain ⟨hh, hx⟩ := axis_mem hu (show a ∈ Icc (-(3 / 5)) 0 from ⟨by linarith [ha.1], ha.2⟩)
  have hz : (spiralsUndo (tubeUndo (u, a, 0))).2.2 = a * cos (tubeTurn (π - u)) := by
    rw [axis_eq]
  have hz1 : |a * cos (tubeTurn (π - u))| ≤ ε / 32 := by
    rw [abs_mul, abs_of_nonpos ha.2]
    exact (mul_le_of_le_one_right (neg_nonneg.2 ha.2) (abs_cos_le_one _)).trans (by linarith [ha.1])
  have h1 : ∀ᶠ q in 𝓝 (u, a, (0 : ℝ)), (spiralsUndo (tubeUndo q)).1 ∈ Ioo (-(ε / 16)) (7 / 10) :=
    (hc.fst.tendsto _).eventually (isOpen_Ioo.mem_nhds
      ⟨by linarith [hh.1], by linarith [hh.2]⟩)
  have h2 : ∀ᶠ q in 𝓝 (u, a, (0 : ℝ)),
      (spiralsUndo (tubeUndo q)).2.1 ∈ Ioo (-(1 / 20)) (π + 1 / 20) :=
    (hc.snd.fst.tendsto _).eventually (isOpen_Ioo.mem_nhds
      ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have h3 : ∀ᶠ q in 𝓝 (u, a, (0 : ℝ)), |(spiralsUndo (tubeUndo q)).2.2| < ε / 16 :=
    (hc.snd.snd.abs.tendsto _).eventually (isOpen_Iio.mem_nhds (by
      show |(spiralsUndo (tubeUndo (u, a, 0))).2.2| < ε / 16
      rw [hz]
      linarith))
  have h4 : ∀ᶠ q in 𝓝 (u, a, (0 : ℝ)),
      7 / 10 < π - q.1 ∨ R / 2 < (spiralsUndo (tubeUndo q)).2.2 := by
    rcases hside with h | h
    · exact ((((continuous_const.sub continuous_fst).tendsto _).eventually
        (isOpen_Ioi.mem_nhds (show π - u ∈ Ioi (7 / 10 : ℝ) from h))).mono fun q hq => Or.inl hq)
    · exact (((hc.snd.snd.tendsto _).eventually (isOpen_Ioi.mem_nhds (hz ▸ h))).mono
        fun q hq => Or.inr hq)
  have h5 : ∀ᶠ q in 𝓝 (u, a, (0 : ℝ)),
      0 < (spiralsUndo (tubeUndo q)).2.2 + ε / 4 + archShift R q.1 :=
    (((hc.snd.snd.add continuous_const).add
      (contDiff_archShift.continuous.comp continuous_fst)).tendsto _).eventually
        (isOpen_Ioi.mem_nhds (zero_lt_level hR hRε hu.1 (by dsimp only; rw [hz]; linarith)))
  filter_upwards [h1, h2, h3, h4, h5] with q q1 q2 q3 q4 q5
  obtain ⟨u', a', b'⟩ := q
  exact risingPull_of_mem hε hR (h := _) (x := _) (z := _) rfl (Ioo_subset_Icc_self q1)
    (by linarith) (Ioo_subset_Icc_self q2)
    (show |(spiralsUndo (tubeUndo (u', a', b'))).2.2| ≤ 4 * ε by linarith)
    (q4.imp id le_of_lt) q5.le

/-! ### The pulled arc -/

theorem arcPlace_fst_mem (hR : 0 < R) (x : ℝ) : (arcPlace R x).1 ∈ Icc 0 π :=
  ⟨Complex.arg_nonneg_iff.2 (bendHeight_mem hR x).1, Complex.arg_le_pi _⟩

/-- The arc stays in the tube of radius `ε / 32` between the lines. -/
theorem arcPlace_snd_mem (hR : 0 < R) (hRε : R ≤ ε / 256) {x : ℝ} (hx : |x| ≤ ε / 32) :
    (arcPlace R x).2.1 ∈ Icc (-(ε / 32)) (-(3 / 5 * R)) := by
  refine ⟨?_, neg_le_neg (le_norm_bendLine hR x)⟩
  rcases le_or_gt |x| (4 / 5 * R) with h | h
  · linarith [(neg_arcPlace_snd_mem hR h).2]
  · simp only [arcPlace, (norm_bendLine_of_le_abs hR h.le).2.2]
    linarith

/-- Near the upper pole the arc is above the side of the core. -/
theorem arcPlace_side (hR : 0 < R) (x : ℝ) :
    7 / 10 < π - (arcPlace R x).1 ∨
      R / 2 < (arcPlace R x).2.1 * cos (tubeTurn (π - (arcPlace R x).1)) := by
  refine or_iff_not_imp_left.2 fun h => ?_
  rw [tubeTurn_of_le (by linarith [not_lt.1 h]), cos_pi]
  have := le_norm_bendLine hR x
  simp only [arcPlace]
  linarith

/-- **The pulled arc between the lines.** -/
theorem arcPulled_formula (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRε : R ≤ ε / 256)
    {x : ℝ} (hx : |x| ≤ ε / 32) :
    let u := (arcPlace R x).1
    let a := (arcPlace R x).2.1
    arcPulled ε R x = columnUndo ε
      ((spiralsUndo (0, π - u, 0)).1 - a * sin (tubeTurn (π - u)),
        (spiralsUndo (0, π - u, 0)).2.1,
        a * cos (tubeTurn (π - u)) + ε / 4 + archShift R u) := by
  intro u a
  have hu := arcPlace_fst_mem hR x
  have ha := arcPlace_snd_mem hR hRε hx
  have hq : arcPlace R x = (u, a, 0) := rfl
  have h := (risingPull_near_axis hε hε1 hR hRε hu
    (show a ∈ Icc (-(ε / 32)) 0 from ⟨ha.1, by linarith [ha.2]⟩)
    (arcPlace_side hR x)).eq_of_nhds
  have hz : (tubeUndo (u, a, 0)).2.2 = a * cos (tubeTurn (π - u)) := by
    rw [← spiralsUndo_snd_snd, axis_eq]
  rw [arcPulled, hq, h, hz, axis_eq]

/-- Along the arc the steps before the shear end over the column. -/
theorem contDiffAt_risingPull_arc (hε : 0 < ε) (hR : 0 < R) (x : ℝ) :
    ContDiffAt ℝ ∞ (risingPull ε R) (arcPlace R x) := by
  refine contDiffAt_risingPull ?_
  have hu := arcPlace_fst_mem hR x
  obtain ⟨h, y, e, hh, hy⟩ := exists_corePlace hu
  rw [show arcPlace R x = ((arcPlace R x).1, (arcPlace R x).2.1, 0) from rfl, axis_eq, e,
    polesUndo_of_ge hε]
  · exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · have h1 : 0 ≤ sin (tubeTurn (π - (arcPlace R x).1)) :=
      sin_nonneg_of_mem_Icc (tubeTurn_mem _)
    have h2 : (arcPlace R x).2.1 ≤ 0 := neg_nonpos.2 (norm_nonneg _)
    dsimp only
    nlinarith [hh.1]

theorem contDiff_arcPulled (hε : 0 < ε) (hR : 0 < R) : ContDiff ℝ ∞ (arcPulled ε R) :=
  contDiff_iff_contDiffAt.2 fun x =>
    (contDiffAt_risingPull_arc hε hR x).comp x (contDiff_arcPlace hR).contDiffAt

/-- The core at an angle of the arc. -/
theorem corePulled_axis (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRε : R ≤ ε / 256)
    {u : ℝ} (hu : u ∈ Icc 0 π) :
    corePulled ε R u = columnUndo ε ((spiralsUndo (0, π - u, 0)).1,
      (spiralsUndo (0, π - u, 0)).2.1, ε / 4 + peakShift R u) := by
  obtain ⟨h, x, z, -, -, hz, e, -, hval⟩ := risingPull_axis hε hR (by linarith) hu
    (show (0 : ℝ) ∈ Icc (-(ε / 32)) 0 from ⟨by linarith, le_rfl⟩) (by linarith)
  rw [axis_eq, zero_mul, zero_mul, sub_zero, polesUndo_of_ge hε] at e
  · rw [zero_mul] at hz
    have hs : shearSide R 0 = 1 := smoothTransition.one_of_one_le (by
      rw [sub_zero, div_mul_div_comm, le_div_iff₀ (by positivity)]
      linarith)
    rw [corePulled, hval, hz, hs, congrArg Prod.fst e,
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e]
    refine congrArg _ (Prod.ext rfl (Prod.ext rfl ?_))
    dsimp only
    ring
  · obtain ⟨h', x', e', hh', -⟩ := exists_corePlace hu
    rw [e']
    linarith [hh'.1]

/-- Beside the arc it is the two verticals in the plane of the centres. -/
theorem arcPulled_line (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRε : R ≤ ε / 256) :
    (∀ x ∈ Icc (4 / 5 * R) (ε / 4), arcPulled ε R x = (1 / 2, 3 / 4, columnLevel ε (ε / 4 - x))) ∧
    ∀ x ≤ -(4 / 5 * R),
      arcPulled ε R x = (1 / 2, 1 / 4, columnLevel ε (-x + shearWeight ε R (0, 0, -x))) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hx0 : 0 < x := (by positivity : (0 : ℝ) < 4 / 5 * R).trans_le hx.1
    rw [arcPulled, (arcPlace_of_le hR hx.1).1, risingPull_lowerPole hε hε1
      (by rw [abs_neg, abs_of_pos hx0]; linarith [hx.2]) (by linarith [hx.2]) (by norm_num),
      add_zero, columnUndo_mk, columnAcross_pi]
    norm_num
    rw [show -x + ε / 4 = ε / 4 - x by ring]
  · rw [arcPulled, (arcPlace_of_ge hR hx).1, risingPull_upperPole hε hε1 hR (by linarith)
      (hx.trans (by linarith)) (by norm_num), columnUndo_mk, columnAcross_zero]
    norm_num

/-- Its place is that of the core at the same angle. -/
theorem arcPulled_place (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRε : R ≤ ε / 256)
    {x : ℝ} (hx : |x| ≤ ε / 32) :
    (arcPulled ε R x).2.1 = (corePulled ε R (arcPlace R x).1).2.1 := by
  rw [arcPulled_formula hε hε1 hR hRε hx,
    corePulled_axis hε hε1 hR hRε (arcPlace_fst_mem hR x)]
  rfl

/-- Its depth is that of the core at the same angle, but in front of it in the middle turn. -/
theorem arcPulled_depth (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R) (hRε : R ≤ ε / 256)
    {x : ℝ} (hx : |x| ≤ ε / 32) :
    let u := (arcPlace R x).1
    (u ∉ Ioo (π - 6 / 5) (π - 4 / 5) → (arcPulled ε R x).1 = (corePulled ε R u).1) ∧
    (u ∈ Ioo (π - 6 / 5) (π - 4 / 5) → 1 / 2 < (arcPulled ε R x).1) := by
  intro u
  have hu := arcPlace_fst_mem hR x
  rw [arcPulled_formula hε hε1 hR hRε hx, corePulled_axis hε hε1 hR hRε hu]
  simp only [columnUndo_mk]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [sin_tubeTurn_eq_zero fun h' => h ⟨by linarith [h'.2], by linarith [h'.1]⟩, mul_zero,
      sub_zero]
  · have hv : π - u ∈ Ioo (4 / 5) (6 / 5) := ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [spiralsUndo_middle ⟨by linarith [hv.1], by linarith [hv.2, pi_gt_three]⟩]
    have ha : (arcPlace R x).2.1 < 0 := by linarith [(arcPlace_snd_mem hR hRε hx).2]
    have := mul_neg_of_neg_of_pos ha (sin_tubeTurn_pos hv)
    dsimp only
    linarith

end DefectTQFT.FRS.Horseshoe

end
