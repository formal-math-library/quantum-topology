import Canon.CobordismLow.Framed.VerticalComposite
import Canon.Lemmas.CobordismLow.Curves
import Canon.Lemmas.CobordismLow.FlatSurface
import Canon.Lemmas.CobordismLow.Glue
import Canon.Lemmas.CobordismLow.SurfaceImage
import Canon.Lemmas.CobordismLow.AmbientDiffeo

/-!
# The elbow with its middle moved in time

Pushing the middle of the elbow forward in time over a square gives a 2-bordism from the elbow to
itself which is equivalent to the identity but lies over another part of the plane.

## Main results

* `CobordismLow.ShiftedElbow.isEquivalent_image_ne`: equivalent 2-bordisms over different parts of
  the plane.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow.ShiftedElbow

open FramedSurface Models Fixtures

/-- How far the time of a point is moved: only in the middle of the elbow. -/
def shift (q : SurfaceSpace) : ℝ := bump q.1 * bump (4 * axisCoord 0 q.2.2)

/-- The shift is smooth. -/
theorem contDiff_shift : ContDiff ℝ ∞ shift :=
  (contDiff_bump.comp contDiff_fst).mul (contDiff_bump.comp
    (contDiff_const.mul ((axisCoord 0).contDiff.comp (contDiff_snd.comp contDiff_snd))))

/-- The shift in time. -/
def timeShift : SurfaceSpace ≃ₜ SurfaceSpace where
  toFun q := (q.1, (q.2.1 + shift q, q.2.2))
  invFun q := (q.1, (q.2.1 - shift q, q.2.2))
  left_inv q := by simp [shift]
  right_inv q := by simp [shift]
  continuous_toFun := continuous_fst.prodMk (((continuous_fst.comp continuous_snd).add
    contDiff_shift.continuous).prodMk (continuous_snd.comp continuous_snd))
  continuous_invFun := continuous_fst.prodMk (((continuous_fst.comp continuous_snd).sub
    contDiff_shift.continuous).prodMk (continuous_snd.comp continuous_snd))

/-- The shift in time is smooth. -/
theorem contDiff_timeShift : ContDiff ℝ ∞ timeShift :=
  contDiff_fst.prodMk (((contDiff_fst.comp contDiff_snd).add contDiff_shift).prodMk
    (contDiff_snd.comp contDiff_snd))

/-- So is its inverse. -/
theorem contDiff_timeShift_symm : ContDiff ℝ ∞ timeShift.symm :=
  contDiff_fst.prodMk (((contDiff_fst.comp contDiff_snd).sub contDiff_shift).prodMk
    (contDiff_snd.comp contDiff_snd))

/-- The shift is to later times. -/
theorem shift_nonneg (q : SurfaceSpace) : 0 ≤ shift q :=
  mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
    (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))

/-- The shift is by at most one. -/
theorem shift_le (q : SurfaceSpace) : shift q ≤ 1 := by
  have h : ∀ t, 0 ≤ bump t ∧ bump t ≤ 1 := fun t ↦
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  exact mul_le_one₀ (h _).2 (h _).1 (h _).2

/-- A point with no shift stays. -/
theorem timeShift_eq_self {q : SurfaceSpace} (h : shift q = 0) :
    timeShift q = q ∧ timeShift.symm q = q := by
  constructor
  · change (q.1, (q.2.1 + shift q, q.2.2)) = q
    simp [h]
  · change (q.1, (q.2.1 - shift q, q.2.2)) = q
    simp [h]

/-- Over the ends of the elbow nothing is moved. -/
theorem shift_eq_zero_of_mem {q : SurfaceSpace} (hq : q ∈ elbowSurface.carrier)
    (ht : q.2.1 < 1 / 2) : shift q = 0 := by
  have h := (elbowSurface_agreeOn_sheet q ht).1.1 hq
  simp [elbowSource, FramedPoints.sheet] at h
  rcases h with h | h <;> simp [shift, h, axisCoord_axis, bump_eq_zero (t := 0) (.inl zero_le_one),
    bump_eq_zero (t := 4) (.inr (by norm_num))]

/-- The elbow with its middle moved forward in time over a square. -/
def shifted : FramedSurface :=
  elbowSurface.map (Retractable.ofHomeomorph timeShift contDiff_timeShift contDiff_timeShift_symm)
    (subset_univ _)

/-- Where there is no shift the elbow is unchanged. -/
theorem agreeOn_shifted {U : Set SurfaceSpace} (hU : IsOpen U) (h : ∀ q ∈ U, shift q = 0) :
    AgreeOn U shifted elbowSurface :=
  agreeOn_map_self _ _ hU (fun q hq ↦ (timeShift_eq_self (h q hq)).1)
    fun q hq ↦ (timeShift_eq_self (h q hq)).2

/-- The points of the shifted elbow. -/
theorem mem_shifted {q : SurfaceSpace} :
    q ∈ shifted.carrier ↔ timeShift.symm q ∈ elbowSurface.carrier := by
  change q ∈ timeShift '' _ ↔ _
  rw [← timeShift.preimage_symm]
  rfl

/-- At early times the elbow is unchanged. -/
theorem agreeOn_shifted_before :
    AgreeOn (beforeTime (1 / 2)) shifted elbowSurface := fun q (hq : q.2.1 < 1 / 2) ↦ by
  by_cases h : 4 * axisCoord 0 q.2.2 < 1 ∨ 3 < 4 * axisCoord 0 q.2.2
  · have hc : Continuous fun p : SurfaceSpace ↦ 4 * axisCoord 0 p.2.2 := by fun_prop
    exact agreeOn_shifted (U := {p | 4 * axisCoord 0 p.2.2 < 1 ∨ 3 < 4 * axisCoord 0 p.2.2})
      ((isOpen_lt hc continuous_const).union (isOpen_lt continuous_const hc))
      (fun p hp ↦ by simp [shift, bump_eq_zero (hp.imp le_of_lt le_of_lt)]) q h
  · have hout : ∀ p : SurfaceSpace, p.2.2 = q.2.2 → p.2.1 < 1 / 2 → p ∉ elbowSurface.carrier := by
      intro p hp ht hm
      have h' := (elbowSurface_agreeOn_sheet p ht).1.1 hm
      simp [elbowSource, FramedPoints.sheet, hp] at h'
      rcases h' with h' | h' <;> norm_num [h', axisCoord_axis] at h
    have h1 : q ∉ elbowSurface.carrier := hout q rfl hq
    have h2 : q ∉ shifted.carrier := fun hm ↦ hout (timeShift.symm q) rfl
      (lt_of_le_of_lt (show q.2.1 - shift q ≤ q.2.1 by linarith [shift_nonneg q]) hq)
      (mem_shifted.1 hm)
    exact ⟨⟨fun h ↦ absurd h h2, fun h ↦ absurd h h1⟩, by
      rw [shifted.frame_eq_zero _ h2, elbowSurface.frame_eq_zero _ h1]⟩

/-- The elbow passes through time two. -/
theorem mem_elbow_middle :
    ((0, (2, (1 / 2 : ℝ) • axis 0)) : SurfaceSpace) ∈ elbow.toSurface.carrier := by
  have hs : elbowStep 0 = 1 / 2 := by
    have hg : expNegInvGlue (1 / 2) ≠ 0 := (expNegInvGlue.pos_of_pos (by norm_num)).ne'
    rw [elbowStep, zero_add, Real.smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    field_simp
    ring
  have h : arc.param 0 = ((2 : ℝ), (1 / 2 : ℝ) • axis 0) := by
    simp [arc, elbowTime, hs]
  change arc.param (arc.coord ((2 : ℝ), (1 / 2 : ℝ) • axis 0)) = _
  rw [← h, arc.coord_param]

/-- The shifted elbow as a 2-bordism from the elbow to itself. -/
def shiftedCell : FramedTwoBordism elbow elbow where
  toSurface := shifted
  isCompact_inter K hK := by
    have hK' : IsCompact ((fun x : (ℝ × ℝ) × ℝ ↦ (x.1.1, x.1.2 - x.2)) '' (K ×ˢ Icc 0 1)) :=
      (hK.prod isCompact_Icc).image (by fun_prop)
    refine (((FramedTwoBordism.id elbow).isCompact_inter _ hK').image
      timeShift.continuous).of_isClosed_subset ?_ ?_
    · exact ((isClosed_of_isCompact_inter (FramedTwoBordism.id elbow).isCompact_inter).preimage
        timeShift.symm.continuous |> fun hcl ↦ (show IsClosed shifted.carrier by
          convert hcl using 1; ext p; exact mem_shifted)).inter
        (hK.isClosed.preimage continuous_heightTime)
    · rintro q ⟨hq, hqK⟩
      refine ⟨timeShift.symm q, ⟨mem_shifted.1 hq, ?_⟩, timeShift.apply_symm_apply q⟩
      exact ⟨((q.1, q.2.1), shift q), ⟨hqK, shift_nonneg q, shift_le q⟩, rfl⟩
  exists_bottom := ⟨1, agreeOn_shifted (isOpen_belowHeight 1)
    fun q (hq : q.1 < 1) ↦ by simp [shift, bump_eq_zero (Or.inl hq.le)]⟩
  exists_top := ⟨3, agreeOn_shifted (isOpen_aboveHeight 3)
    fun q (hq : 3 < q.1) ↦ by simp [shift, bump_eq_zero (Or.inr hq.le)]⟩
  exists_left := ⟨1 / 2, by norm_num, agreeOn_shifted_before.trans elbowSurface_agreeOn_sheet⟩
  exists_right := ⟨4, fun q (hq : 4 < q.2.1) ↦ by
    have h1 : q ∉ shifted.carrier := fun hm ↦ by
      have := le_of_mem_elbowSurface (mem_shifted.1 hm)
      have : q.2.1 - shift q ≤ 5 / 2 := this
      linarith [shift_le q]
    have h2 : q ∉ FramedPoints.empty.sheet.carrier := by
      simp [FramedPoints.sheet, FramedPoints.empty]
    exact ⟨⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩, by
      rw [shifted.frame_eq_zero _ h1, FramedPoints.empty.sheet.frame_eq_zero _ h2]⟩⟩

/-- Isomorphic-isotopic 2-bordisms need not lie over the same part of the plane: the diffeomorphism
may move points in height and time. -/
theorem isEquivalent_image_ne :
    (FramedTwoBordism.id elbow).IsEquivalent shiftedCell ∧
      heightTime '' shiftedCell.toSurface.carrier ≠
        heightTime '' (FramedTwoBordism.id elbow).toSurface.carrier := by
  refine ⟨⟨Icc 1 3 ×ˢ Icc 0 4, isCompact_Icc.prod isCompact_Icc, timeShift, timeShift.symm, ?_⟩,
    fun h ↦ ?_⟩
  · have hS : (FramedTwoBordism.id elbow).toSurface = elbowSurface := rfl
    have hfix : ∀ q ∈ elbowSurface.carrier, heightTime q ∉ Icc (1 : ℝ) 3 ×ˢ Icc (0 : ℝ) 4 →
        shift q = 0 := fun q hq hK ↦ by
      rw [mem_prod, not_and_or, mem_Icc, mem_Icc, not_and_or, not_and_or, not_le, not_le,
        not_le, not_le] at hK
      rcases hK with (h | h) | (h | h) <;> simp only [heightTime] at h
      · simp [shift, bump_eq_zero (Or.inl h.le)]
      · simp [shift, bump_eq_zero (Or.inr h.le)]
      · exact shift_eq_zero_of_mem hq (by linarith)
      · linarith [le_of_mem_elbowSurface hq]
    rw [hS]
    refine ⟨⟨fun q hq ↦ mem_image_of_mem _ hq, fun q hq ↦ mem_shifted.1 hq,
      fun q _ ↦ timeShift.symm_apply_apply q, fun q _ ↦ timeShift.apply_symm_apply q⟩,
      ⟨contDiff_timeShift.contDiffOn, contDiff_timeShift_symm.contDiffOn⟩,
      ⟨fun q hq hK ↦ (timeShift_eq_self (hfix q hq hK)).1, fun q hq hK ↦ ?_⟩,
      fun _ ↦ shifted.frame, ⟨?_, fun _ ↦ shifted.contDiffOn_frame,
        fun _ p hp ↦ shifted.isTangentFrame p hp, fun _ _ _ _ ↦ rfl⟩, fun q hq ↦ ?_,
      fun _ _ ↦ rfl⟩
    · have hm := mem_shifted.1 hq
      change (q.1, (q.2.1 - shift q, q.2.2)) = q
      have h0 : shift q = 0 := by
        rw [mem_prod, not_and_or, mem_Icc, mem_Icc, not_and_or, not_and_or, not_le, not_le,
          not_le, not_le] at hK
        rcases hK with (h | h) | (h | h) <;> simp only [heightTime] at h
        · simp [shift, bump_eq_zero (Or.inl h.le)]
        · simp [shift, bump_eq_zero (Or.inr h.le)]
        · exact shift_eq_zero_of_mem (q := timeShift.symm q) hm
            (show q.2.1 - shift q < 1 / 2 by linarith [shift_nonneg q])
        · have : shift (timeShift.symm q) = shift q := rfl
          by_contra hne
          have hbd : q.2.1 - shift q ≤ 5 / 2 := le_of_mem_elbowSurface hm
          linarith [shift_le q]
      simp [h0]
    · exact shifted.continuousOn_frame.comp continuous_snd.continuousOn fun x hx ↦ hx.2
    · refine ((pushFrame_eq_fderiv (mem_shifted.1 hq)
        (contDiff_timeShift.differentiable (by simp) _)).trans ?_).symm
      exact (frame_map_of_mem (Retractable.ofHomeomorph timeShift contDiff_timeShift
        contDiff_timeShift_symm) (subset_univ _) hq).symm
  · have hmem : ((2, 3) : ℝ × ℝ) ∈ heightTime '' shiftedCell.toSurface.carrier := by
      refine ⟨timeShift (2, (2, (1 / 2 : ℝ) • axis 0)), mem_shifted.2 ?_, ?_⟩
      · rw [Homeomorph.symm_apply_apply]
        exact (IsHeightInvariant.mem_iff elbow.isHeightInvariant 2
          ((0, (2, (1 / 2 : ℝ) • axis 0)) : SurfaceSpace)).1 mem_elbow_middle
      · change ((2 : ℝ), (2 : ℝ) + shift _) = _
        simp [shift, axisCoord_axis, bump_two]
        norm_num [bump_two]
    rw [h] at hmem
    obtain ⟨q, hq, he⟩ := hmem
    have := le_of_mem_elbowSurface (show q ∈ elbowSurface.carrier from hq)
    have he2 : q.2.1 = 3 := congrArg Prod.snd he
    linarith

end CobordismLow.ShiftedElbow
