/-
The columns of the two-point sphere below their poles.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.Chart
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.Network
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.OutsidePoints
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.Bounds

/-!
# The columns below their poles

Below its pole a column of the drawing runs at heights beyond `1`, so outside the shell, down to
the square that closes it.  Near the pole it runs along the collar of its side, and a framing in
the half plane of the direction out of the screen ends there as the framing of the mark.

## Main definitions

* `DefectTQFT.FRS.SphereSketch.outerCurve`, `DefectTQFT.FRS.SphereSketch.outerFrame`.
* `DefectTQFT.FRS.SphereSketch.capSquare`: the square at the bottom of a side.

## Main results

* `DefectTQFT.FRS.SphereSketch.exists_outerFrame_eq`: the half plane of the framing.
* `DefectTQFT.FRS.SphereSketch.outerCurve_eq_of_near`: the end at the pole.
* `DefectTQFT.FRS.SphereSketch.notMem_shellSet_drawingSpace`: outside the shell.
-/

open Set Function Real Filter
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.SphereSketch

/-- The level of a column below its pole at a time. -/
def outerLevel (b above : Bool) (s : ℝ) : ℝ :=
  (Ribbon.column b above).ends.1 + (poleLevel b - (Ribbon.column b above).ends.1) * s

/-- A column at a level, in the coordinates of the drawing. -/
def columnPoint (b above : Bool) (Z : ℝ) : ℝ × ℝ × ℝ :=
  ((Ribbon.column b above).elevation Z, (Ribbon.column b above).place Z, Z)

/-- A column below its pole. -/
def outerCurve (b above : Bool) : ℝ → ℝ × ℝ × ℝ :=
  columnPoint b above ∘ outerLevel b above

/-- The share of the framing of the mark. -/
def markShare (b : Bool) (Z : ℝ) : ℝ :=
  smoothStep (-(1 / 4)) (-(1 / 8)) (segment b Z)

/-- The framing of a column below its pole. -/
def outerFrame (b above : Bool) (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 - markShare b (outerLevel b above s)) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
    markShare b (outerLevel b above s) • ((0 : ℝ), side above / 2, side above * tilt / 2)

theorem column_start_lt (b above : Bool) : (Ribbon.column b above).ends.1 < poleLevel b := by
  cases b <;> cases above <;> norm_num [Ribbon.ends, poleLevel]

theorem outerLevel_mem (b above : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    outerLevel b above s ∈ Icc (Ribbon.column b above).ends.1 (poleLevel b) := by
  have h := sub_pos.2 (column_start_lt b above)
  have h1 := mul_le_of_le_one_right h.le hs.2
  have h2 := mul_nonneg h.le hs.1
  exact ⟨by simp only [outerLevel]; linarith, by simp only [outerLevel]; linarith⟩

theorem outerLevel_injective (b above : Bool) : Injective (outerLevel b above) := fun _ _ h =>
  mul_left_cancel₀ (sub_pos.2 (column_start_lt b above)).ne' (add_left_cancel h)

theorem hasDerivAt_outerLevel (b above : Bool) (s : ℝ) :
    HasDerivAt (outerLevel b above) (poleLevel b - (Ribbon.column b above).ends.1) s :=
  (((hasDerivAt_id s).const_mul _).const_add _).congr_deriv (mul_one _)

theorem contDiff_columnPoint (b above : Bool) : ContDiff ℝ ∞ (columnPoint b above) :=
  (Ribbon.column b above).contDiff_elevation.prodMk
    ((Ribbon.column b above).contDiff_place.prodMk contDiff_id)

theorem contDiff_outerLevel (b above : Bool) : ContDiff ℝ ∞ (outerLevel b above) :=
  contDiff_const.add (contDiff_const.mul contDiff_id)

theorem contDiff_outerCurve (b above : Bool) : ContDiff ℝ ∞ (outerCurve b above) :=
  (contDiff_columnPoint b above).comp (contDiff_outerLevel b above)

theorem deriv_columnPoint (b above : Bool) (Z : ℝ) :
    deriv (columnPoint b above) Z = (deriv (Ribbon.column b above).elevation Z,
      deriv (Ribbon.column b above).place Z, 1) :=
  ((((Ribbon.column b above).contDiff_elevation.differentiable (by simp)) Z).hasDerivAt.prodMk
    ((((Ribbon.column b above).contDiff_place.differentiable (by simp)) Z).hasDerivAt.prodMk
      (hasDerivAt_id Z))).deriv

theorem deriv_outerCurve (b above : Bool) (s : ℝ) :
    deriv (outerCurve b above) s =
      (poleLevel b - (Ribbon.column b above).ends.1) •
        deriv (columnPoint b above) (outerLevel b above s) :=
  ((((contDiff_columnPoint b above).differentiable (by simp)) _).hasDerivAt.scomp s
    (hasDerivAt_outerLevel b above s)).deriv

theorem contDiff_outerFrame (b above : Bool) : ContDiff ℝ ∞ (outerFrame b above) := by
  have h : ContDiff ℝ ∞ fun s => markShare b (outerLevel b above s) :=
    (contDiff_smoothStep _ _).comp ((contDiff_segment b).comp (contDiff_outerLevel b above))
  exact ((contDiff_const.sub h).smul contDiff_const).add (h.smul contDiff_const)

/-- Below the segment a column is at least `1` away from the slice. -/
theorem one_le_level {g : ℝ} (h : g ≤ 0) :
    1 ≤ level true g ∧ (g < 0 → 1 < level true g) := by
  obtain ⟨h0, h1⟩ := rise_mem g
  simp only [level, side, if_true, one_mul, height_of_le (show g ≤ 1 / 2 by linarith)]
  refine ⟨by nlinarith, fun hg => ?_⟩
  rcases h0.eq_or_lt with e | e
  · rw [← e]
    norm_num
  · nlinarith

theorem one_le_abs_outerCurve (b above : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    1 ≤ |(outerCurve b above s).1| ∧ (s < 1 → 1 < |(outerCurve b above s).1|) := by
  have hg : segment b (outerLevel b above s) ≤ 0 :=
    segment_le_iff.2 (by linarith [(outerLevel_mem b above hs).2])
  have habs : |(outerCurve b above s).1| = level true (segment b (outerLevel b above s)) := by
    show |level above (segment b _)| = _
    cases above
    · rw [level_false, abs_neg, abs_of_nonneg (level_nonneg _)]
    · rw [abs_of_nonneg (level_nonneg _)]
  rw [habs]
  refine ⟨(one_le_level hg).1, fun h => (one_le_level hg).2 ?_⟩
  refine lt_of_le_of_ne hg fun e => h.ne (outerLevel_injective b above ?_)
  rw [segment, div_eq_zero_iff, sub_eq_zero, or_iff_left scale_pos.ne'] at e
  rw [e]
  simp [outerLevel]

/-- Near the pole a column is the segment, sheared, at the height of its point. -/
theorem columnPoint_eq (b above : Bool) {Z : ℝ} (h : -(1 / 2) ≤ segment b Z)
    (h' : segment b Z ≤ 1 / 2) :
    columnPoint b above Z = (side above * (1 - segment b Z),
      (if above then scale * segment b Z else 3 * scale * segment b Z) +
        shear (side above * (1 - segment b Z)), Z) := by
  have hZ : Z = poleLevel b + scale * segment b Z := by
    rw [segment, mul_div_cancel₀ _ scale_pos.ne']
    ring
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show level above (segment b Z) = _
    rw [level_of_ge above h, height_of_le h']
  · show columnPlace b above Z = _
    conv_lhs => rw [hZ]
    rw [columnPlace_of_mem b above h, height_of_le h']

/-- There its velocity is the one of the collar. -/
theorem deriv_columnPoint_of_mem (b above : Bool) {Z : ℝ}
    (h : segment b Z ∈ Ioo (-(1 / 2) : ℝ) (1 / 4)) :
    deriv (columnPoint b above) Z = (-side above / scale, (2 + 2 * scale) / scale, 1) := by
  have hev : ∀ᶠ Z' in 𝓝 Z, segment b Z' ∈ Ioo (-(1 / 2) : ℝ) (1 / 4) :=
    (contDiff_segment b).continuous.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds h)
  have he : columnPoint b above =ᶠ[𝓝 Z] fun Z' => (side above * (1 - segment b Z'),
      (if above then 1 else 3) * scale * segment b Z' +
        shear (side above * (1 - segment b Z')), Z') :=
    hev.mono fun Z' hZ' => by
      rw [columnPoint_eq b above hZ'.1.le (by linarith [hZ'.2])]
      cases above <;> simp
  rw [he.deriv_eq]
  have hseg : HasDerivAt (segment b) scale⁻¹ Z :=
    (((hasDerivAt_id Z).sub_const _).div_const scale).congr_deriv (one_div _)
  have hη : HasDerivAt (fun Z' => side above * (1 - segment b Z')) (side above * -scale⁻¹) Z :=
    (hseg.const_sub 1).const_mul _
  have hp := (hη.prodMk (((hseg.const_mul ((if above then 1 else 3) * scale)).add
    (((contDiff_shear.differentiable (by simp)) _).hasDerivAt.comp Z hη)).prodMk
      (hasDerivAt_id Z))).deriv
  refine hp.trans (Prod.ext (by ring) (Prod.ext ?_ rfl))
  show (if above then 1 else 3) * scale * scale⁻¹ +
    deriv shear (side above * (1 - segment b Z)) * (side above * -scale⁻¹) = _
  have hs : (1 / 2 : ℝ) < 1 - segment b Z := by linarith [h.2]
  cases above
  · have hev' : shear =ᶠ[𝓝 (side false * (1 - segment b Z))] fun η => (2 - scale) * η :=
      (eventually_lt_nhds (by simp [side]; linarith)).mono fun η hη' =>
        shear_of_neg_le (show η ≤ -(1 / 2) from le_of_lt hη')
    rw [hev'.deriv_eq, deriv_const_mul _ differentiableAt_id]
    simp [side]
    field_simp
    ring
  · have hev' : shear =ᶠ[𝓝 (side true * (1 - segment b Z))] fun η => -(2 + scale) * η :=
      (eventually_gt_nhds (by simp [side]; linarith)).mono fun η hη' =>
        shear_of_le (show 1 / 2 ≤ η from le_of_lt hη')
    rw [hev'.deriv_eq, deriv_const_mul _ differentiableAt_id]
    simp [side]
    field_simp
    ring

/-- **The framing keeps the half plane of the direction out of the screen.** -/
theorem exists_outerFrame_eq (b above : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ β > (0 : ℝ), ∃ γ : ℝ, outerFrame b above s = β • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
      γ • deriv (columnPoint b above) (outerLevel b above s) := by
  set Z := outerLevel b above s with hZ
  set ρ := markShare b Z with hρ
  rcases eq_or_ne ρ 0 with h0 | h0
  · refine ⟨1, one_pos, 0, ?_⟩
    simp only [outerFrame, ← hZ, ← hρ, h0]
    simp
  have hmem : segment b Z ∈ Ioo (-(1 / 2) : ℝ) (1 / 4) := by
    have hg : segment b Z ≤ 0 := segment_le_iff.2 (by linarith [(outerLevel_mem b above hs).2])
    refine ⟨lt_of_not_ge fun hle => h0 ?_, by linarith⟩
    exact smoothStep_of_le (by norm_num) (by linarith)
  have hρI : ρ ∈ Icc (0 : ℝ) 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hε := scale_pos
  have hsq : side above * side above = 1 := by cases above <;> simp [side]
  refine ⟨1 - ρ + ρ * (tilt / (2 * scale)), ?_, ρ * (side above * tilt / 2), ?_⟩
  · have : 0 < tilt / (2 * scale) := div_pos (div_pos hε (by linarith)) (by linarith)
    rcases hρI.2.eq_or_lt with e | e
    · rw [e]
      linarith
    · nlinarith [hρI.1]
  · rw [deriv_columnPoint_of_mem b above hmem]
    simp only [outerFrame, ← hZ, ← hρ, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, by ring⟩
    · field_simp
      linear_combination (ρ * tilt) * hsq
    · simp only [tilt]
      field_simp
      ring

theorem outerFrame_zero (b above : Bool) : outerFrame b above 0 = (1, 0, 0) := by
  have h : markShare b (outerLevel b above 0) = 0 := by
    refine smoothStep_of_le (by norm_num) (segment_le_iff.2 ?_)
    cases b <;> cases above <;> norm_num [outerLevel, Ribbon.ends, poleLevel, scale]
  simp [outerFrame, h]

/-- The depth in the collar of a time near the pole. -/
def outerRate (b above : Bool) : ℝ :=
  (poleLevel b - (Ribbon.column b above).ends.1) / (2 * scale)

theorem outerRate_pos (b above : Bool) : 0 < outerRate b above :=
  div_pos (sub_pos.2 (column_start_lt b above)) (by linarith [scale_pos])

theorem segment_outerLevel (b above : Bool) (s : ℝ) :
    segment b (outerLevel b above s) = -2 * (outerRate b above * (1 - s)) := by
  have := scale_pos
  simp only [segment, outerLevel, outerRate]
  field_simp
  ring

/-- **At the pole a column runs evenly along the collar, framed as the mark.** -/
theorem outerCurve_eq_of_near (b above : Bool) {s : ℝ} (hs : s ≤ 1)
    (h : outerRate b above * (1 - s) < 1 / 16) :
    outerCurve b above s = (side above * (1 + 2 * (outerRate b above * (1 - s))),
      (if above then scale else 3 * scale) * (-2 * (outerRate b above * (1 - s))) +
        shear (side above * (1 + 2 * (outerRate b above * (1 - s)))),
      poleLevel b + scale * (-2 * (outerRate b above * (1 - s)))) ∧
    outerFrame b above s = (0, side above / 2, side above * tilt / 2) := by
  set t := outerRate b above * (1 - s) with ht
  have ht0 : 0 ≤ t := mul_nonneg (outerRate_pos b above).le (by linarith)
  have hg := segment_outerLevel b above s
  rw [← ht] at hg
  constructor
  · show columnPoint b above _ = _
    rw [columnPoint_eq b above (by rw [hg]; linarith) (by rw [hg]; linarith), hg]
    refine Prod.ext (by ring) (Prod.ext ?_ ?_)
    · rw [show (1 : ℝ) - -2 * t = 1 + 2 * t by ring]
      cases above <;> simp
    · show outerLevel b above s = _
      rw [← hg, segment, mul_div_cancel₀ _ scale_pos.ne']
      ring
  · have h1 : markShare b (outerLevel b above s) = 1 :=
      smoothStep_of_ge (by norm_num) (by rw [hg]; linarith)
    simp [outerFrame, h1]

/-- The square at the bottom of a side. -/
def capSquare (above : Bool) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (side above * 2, (Rect.cap above).square q)

theorem contDiff_capSquare (above : Bool) : ContDiff ℝ ∞ (capSquare above) :=
  contDiff_const.prodMk (Rect.cap above).contDiff_square

/-- The lift of the middle slice on the square at the bottom of a side. -/
theorem lift_capSquare (above : Bool) {q : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare) :
    lift (capSquare above q).2.1 (capSquare above q).2.2 = (capSquare above q).1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (Rect.cap above).square_mem hq
  simp only [capSquare, lift]
  cases above <;> simp only [Rect.sides] at h1 h2 h3 h4
  · rw [followed, smoothStep_of_le (by norm_num) (by linarith),
      smoothStep_of_ge (by norm_num) (by linarith)]
    norm_num [side]
  · rw [followed, smoothStep_of_le (by norm_num) (by linarith),
      smoothStep_of_le (by norm_num) (by linarith)]
    norm_num [side]

/-- Points of the drawing beyond the height `1` are outside the shell. -/
theorem notMem_shellSet_drawingSpace {p : ℝ × ℝ × ℝ} (h : 1 < |p.1|) :
    Skein.ofCoords3 (drawingSpace p) ∉ shellSet := by
  rw [drawingSpace_eq, Skein.ofCoords3_coords3]
  rintro ⟨h1, h2⟩
  rw [norm_cylinderSpace, heightRadius] at h1 h2
  rw [one_le_exp_iff] at h1
  rw [exp_le_exp] at h2
  rcases lt_abs.1 h with h | h <;> linarith

/-- Points of the drawing at the height `1` or beyond are off the shell. -/
theorem drawingSpace_mem_offDomain {p : ℝ × ℝ × ℝ} (h : 1 ≤ |p.1|) :
    drawingSpace p ∈ SpaceDomain.offDomain (S := (BordismB.ClosedOrientedManifold.sphere 2).sum
      (BordismB.ClosedOrientedManifold.sphere 2)) shell := by
  rcases h.eq_or_lt with e | e
  swap
  · exact SpaceDomain.mem_offDomain_of_notMem_carrier _ (notMem_shellSet_drawingSpace e)
      zero_mem_shellSet
  obtain ⟨above, habove⟩ : ∃ above : Bool, p.1 = side above := by
    rcases abs_cases p.1 with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ⟨true, by simp [side]; linarith⟩
    · exact ⟨false, by simp [side]; linarith⟩
  have hr : ‖Skein.ofCoords3 (drawingSpace p) - shellCentre‖ = sheetRadius above := by
    rw [drawingSpace_eq, Skein.ofCoords3_coords3, norm_cylinderSpace, habove, heightRadius]
    cases above <;> norm_num [side, sheetRadius]
  obtain ⟨⟨y, t⟩, ht, hy⟩ : Skein.ofCoords3 (drawingSpace p) ∈
      sideCollar above '' {p | p.2 = 0} := by
    rw [image_zero_sideCollar]
    exact hr
  refine ⟨fun h0 => ?_, fun h' => ?_⟩
  · rw [h0, map_zero] at hy
    refine zero_notMem_range_shellCollar
      ⟨(if above then Sum.inl y else Sum.inr y, t), ?_⟩
    cases above <;> exact hy
  · refine h'.2 ⟨(if above then Sum.inl y else Sum.inr y, t), ht, ?_⟩
    cases above <;> exact hy

end DefectTQFT.FRS.SphereSketch

end
