import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisBirth
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.GridZoom

/-!
# Retracting the data of a model onto one point of the axis

The least point of the slope of the profile between the two times of the fold is the one possible
birth.  The positions, the form, the frame and the label of a model at a point of the axis are
taken at the point moved towards it, the shear of the frames dies with the time, and the rows keep
their derivative there: a row is the shift at the moved point plus a linear term, and its intervals
are widened about its value at the birth, so that no value over an interval comes nearer.  The
retraction starts at the model, ends at data constant along the axis with linear rows, and keeps
the data at a birth.

## Main definitions

* `CobordismGeneral.Generation.IsAxisBirth.birthTime`, `retraction`: the retraction.

## Main results

* `CobordismGeneral.Generation.IsAxisBirth.eq_birthTime`: the only possible birth.
* `CobordismGeneral.Generation.IsAxisBirth.isAxisModel_retraction`: the retraction is a model.
-/

open Set Filter Function Canon Canon.Bordism CobordismLow CobordismLow.Sites
open scoped ContDiff Topology unitInterval Matrix

noncomputable section

namespace CobordismGeneral.Generation

variable {j m : ℕ} {P : Type} [TopologicalSpace P] {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)}

namespace IsAxisModel

variable {A : AxisModel P k m} (h : IsAxisModel p A)
include h

/-- The axis over the span avoids the intervals of the lower times. -/
theorem shift_notMem {r : Fin (j + 1)} (hr : (r : ℕ) < j) (i : Fin (k r.castSucc + 1)) (s : P)
    {X : ℝ} (hX : X ∈ A.axisSpan s) :
    A.shift (X, s) r ∉ Icc (A.grid.lo r.castSucc i s) (A.grid.hi r.castSucc i s) := fun hi ↦ by
  rcases lt_or_ge ((r : ℕ) + p) j with hrp | hrp
  · exact h.untimed r hrp i s X hX hi
  have hq := h.fold.inside s
  have h₁ := h.row r hr hrp i s (A.right s)
    ⟨(hq.1.trans hq.2.1).le, hq.2.2.le⟩ X hX 0
    ⟨by simp, fun w _ _ ↦ by simp⟩ (by simpa using hi)
  have h₂ := (h.fold.right s (A.right s) le_rfl hq.2.2).1
  have h₃ := ((lastTwoGrid A.grid).lo_lt_hi 1 0 s).trans_le
    ((lastTwoGrid A.grid).monotone_hi 1 s (Fin.zero_le (Fin.last _)))
  simp only [map_zero, add_zero] at h₁
  exact absurd (h₂.trans h₁) h₃.not_ge

/-- The form is not positive where the rows may fail to be submersive. -/
theorem form_nonpos_of_isFlat {Y : ℝ} {s : P} {r : Fin (j + 1)} {u : Coord (j + 2)}
    (hu : A.IsFlat p Y s r u) : A.form (Y, s) u u ≤ 0 := by
  rcases eq_or_ne u 0 with rfl | hu₀
  · simp
  refine (h.neg_of_orth (Y, s) hu₀ hu.1 fun w hw ↦ hu.2 w (hw p le_rfl) fun r' _ ↦ ?_).le
  rcases le_or_gt j ((r' : ℕ) + p) with hr' | hr'
  · rw [axisRows_apply_of_le _ _ hr']
    refine hw _ (Fin.le_def.2 ?_)
    have := r'.isLt
    simp only
    omega
  · exact axisRows_apply_of_lt _ _ hr'

end IsAxisModel

/-- A value beyond a shifted and tilted centre keeps the sign of its distance and grows. -/
theorem exists_ratio_of_widened {a y τ e η δ ρ : ℝ} (hδ : 0 < δ) (hη : |e| ≤ η)
    (hρ : ρ = 1 + η / δ) (hfar : δ ≤ |τ - a|) (hside : a < τ ∧ y < τ ∨ τ < a ∧ τ < y) :
    ∃ l ∈ Icc (0 : ℝ) 1, l * (a + ρ * (τ - a) - (y + e)) = τ - y := by
  have hρd : (ρ - 1) * δ = η := by rw [hρ]; field_simp; ring
  have hη₀ : 0 ≤ η := (abs_nonneg e).trans hη
  have hρ₁ : 0 ≤ ρ - 1 := by rw [hρ]; simp; positivity
  have he := abs_le.1 hη
  have heq : a + ρ * (τ - a) - (y + e) = (τ - y) + ((ρ - 1) * (τ - a) - e) := by ring
  rcases hside with ⟨ha, hy⟩ | ⟨ha, hy⟩
  · rw [abs_of_pos (sub_pos.2 ha)] at hfar
    have hge : τ - y ≤ a + ρ * (τ - a) - (y + e) := by
      nlinarith [mul_le_mul_of_nonneg_left hfar hρ₁]
    have hp : 0 < a + ρ * (τ - a) - (y + e) := (sub_pos.2 hy).trans_le hge
    exact ⟨(τ - y) / (a + ρ * (τ - a) - (y + e)),
      ⟨div_nonneg (sub_pos.2 hy).le hp.le, (div_le_one hp).2 hge⟩, div_mul_cancel₀ _ hp.ne'⟩
  · rw [abs_of_neg (sub_neg.2 ha)] at hfar
    have hge : a + ρ * (τ - a) - (y + e) ≤ τ - y := by
      nlinarith [mul_le_mul_of_nonneg_left hfar hρ₁]
    have hp : a + ρ * (τ - a) - (y + e) < 0 := hge.trans_lt (sub_neg.2 hy)
    exact ⟨(τ - y) / (a + ρ * (τ - a) - (y + e)),
      ⟨div_nonneg_of_nonpos (sub_neg.2 hy).le hp.le, (div_le_one_of_neg hp).2 hge⟩,
      div_mul_cancel₀ _ hp.ne⟩

namespace IsAxisBirth

variable {Q : CriticalData (j + 2) → Prop} {A : AxisModel P k m} (h : IsAxisBirth p Q A)
include h

/-- The least point of the slope between the two times of the fold. -/
def birthTime : C(P, ℝ) := ⟨h.fold.tiltPoint, h.fold.continuous_tiltPoint⟩

/-- The birth time is in the span. -/
theorem birthTime_mem (s : P) : h.birthTime s ∈ A.axisSpan s :=
  ⟨(h.fold.inside s).1.le.trans (h.fold.tiltPoint_spec s).1.1,
    (h.fold.tiltPoint_spec s).1.2.trans (h.fold.inside s).2.2.le⟩

/-- **A birth is at the birth time**, the zero of the second derivative over the box. -/
theorem eq_birthTime {s : P} {X : ℝ} (hX : X ∈ spanFold (lastTwoGrid A.grid) A.profile s)
    (h₂ : A.profileSecond (X, s) = 0) : X = h.birthTime s :=
  eq_tiltPoint_of_deriv_deriv h.fold hX h₂

/-- The value of a lower time at the birth. -/
def birthShift (r : Fin (j + 2)) : C(P, ℝ) :=
  if hr : (r : ℕ) < j + 1 then
    ⟨fun s ↦ A.shift (h.birthTime s, s) ⟨r, hr⟩, (continuous_apply _).comp
      ((continuousOn_univ.1 h.smooth_shift.continuousOn).comp
        (h.birthTime.continuous.prodMk continuous_id))⟩
  else 0

/-- The derivative of a lower time along the axis at the birth. -/
def birthRate (r : Fin (j + 1)) : C(P, ℝ) :=
  ⟨fun s ↦ fibreDeriv A.shift (h.birthTime s, s) 1 r, (continuous_apply r).comp
    (((continuousOn_univ.1 (h.smooth_shift.fibreDeriv isOpen_univ).continuousOn).comp
      (h.birthTime.continuous.prodMk continuous_id)).clm_apply continuous_const)⟩

/-- The distance of the value of a lower time at the birth to its intervals. -/
def birthGap (r : Fin (j + 2)) : C(P, ℝ) :=
  ⟨fun s ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦
      max (A.grid.lo r i s - h.birthShift r s) (h.birthShift r s - A.grid.hi r i s),
    Continuous.finset_inf'_apply _ fun i _ ↦
      ((A.grid.lo r i).continuous.sub (h.birthShift r).continuous).max
        ((h.birthShift r).continuous.sub (A.grid.hi r i).continuous)⟩

/-- A row has a positive distance. -/
theorem birthGap_pos {r : Fin (j + 1)} (hr : (r : ℕ) < j) (s : P) :
    0 < h.birthGap r.castSucc s := by
  refine (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ ?_
  have hn := h.shift_notMem hr i s (h.birthTime_mem s)
  have e : h.birthShift r.castSucc s = A.shift (h.birthTime s, s) r := by
    rw [birthShift, dif_pos (show ((r.castSucc : Fin (j + 2)) : ℕ) < j + 1 from r.isLt)]
    rfl
  rw [lt_max_iff, e, sub_pos, sub_pos]
  by_contra hne
  simp only [not_or, not_lt] at hne
  exact hn ⟨hne.1, hne.2⟩

/-- The width of the span of the time before the last. -/
def spanWidth (_ : IsAxisBirth p Q A) : C(P, ℝ) :=
  A.grid.hi (Fin.last j).castSucc (Fin.last _) - A.grid.lo (Fin.last j).castSucc 0

/-- The factor by which intervals are widened. -/
def widenRate (r : Fin (j + 2)) : C(P × I, ℝ) :=
  if hr : (r : ℕ) < j ∧ j ≤ (r : ℕ) + p then
    ⟨fun z ↦ 1 + z.2 * |h.birthRate ⟨r, hr.1.trans_le j.le_succ⟩ z.1| * |h.spanWidth z.1| /
        h.birthGap r z.1, by
      refine continuous_const.add (Continuous.div (by fun_prop) (by fun_prop) fun z ↦ ?_)
      exact (h.birthGap_pos (r := ⟨r, hr.1.trans_le j.le_succ⟩) hr.1 z.1).ne'⟩
  else 1

/-- The factors are at least one. -/
theorem one_le_widenRate (r : Fin (j + 2)) (z : P × I) : 1 ≤ h.widenRate r z := by
  unfold widenRate
  split_ifs with hr
  · refine le_add_of_nonneg_right (div_nonneg (mul_nonneg (mul_nonneg z.2.2.1 (abs_nonneg _))
      (abs_nonneg _)) (h.birthGap_pos (r := ⟨r, hr.1.trans_le j.le_succ⟩) hr.1 z.1).le)
  · exact le_rfl

/-- Only rows are widened. -/
theorem widenRate_of_not {r : Fin (j + 2)} (hr : ¬ ((r : ℕ) < j ∧ j ≤ (r : ℕ) + p)) (z : P × I) :
    h.widenRate r z = 1 := by
  rw [widenRate, dif_neg hr]
  rfl

/-- The widened intervals. -/
def widenedGrid : MovingGrid (P × I) k :=
  A.grid.zoom ContinuousMap.fst (fun r ↦ (h.birthShift r).comp ContinuousMap.fst)
    h.widenRate fun r z ↦ one_pos.trans_le (h.one_le_widenRate r z)

/-- A direction without a row keeps its intervals. -/
theorem widenedGrid_of_not {r : Fin (j + 2)} (hr : ¬ ((r : ℕ) < j ∧ j ≤ (r : ℕ) + p))
    (i : Fin (k r + 1)) (z : P × I) :
    h.widenedGrid.lo r i z = A.grid.lo r i z.1 ∧ h.widenedGrid.hi r i z = A.grid.hi r i z.1 := by
  simp [widenedGrid, MovingGrid.zoom, h.widenRate_of_not hr]

/-- The point of the axis moved towards the birth. -/
def movedTime (z : ℝ × P × I) : ℝ := (1 - z.2.2) * z.1 + z.2.2 * h.birthTime z.2.1

/-- A moved point of the span is in it. -/
theorem movedTime_mem {X : ℝ} {z : P × I} (hX : X ∈ A.axisSpan z.1) :
    h.movedTime (X, z) ∈ A.axisSpan z.1 := by
  exact convex_Icc _ _ hX (h.birthTime_mem z.1) (sub_nonneg.2 z.2.2.2) z.2.2.1
    (sub_add_cancel 1 (z.2 : ℝ))

/-- The moved point of the coordinates. -/
def movedPoint (q : Coord (j + 2) × P × I) : Coord (j + 2) :=
  q.1 + (h.movedTime (q.1 p, q.2) - q.1 p) • Pi.single p 1

/-- The moved point has the moved time. -/
@[simp]
theorem movedPoint_self (q : Coord (j + 2) × P × I) :
    h.movedPoint q p = h.movedTime (q.1 p, q.2) := by
  simp [movedPoint]

/-- The moved point has the same coordinates across the axis. -/
theorem movedPoint_of_ne (q : Coord (j + 2) × P × I) {i : Fin (j + 2)} (hi : i ≠ p) :
    h.movedPoint q i = q.1 i := by
  simp [movedPoint, hi]

/-- The shift of the lower times: at the moved point, and linear in a row. -/
def movedShift (z : ℝ × P × I) (r : Fin (j + 1)) : ℝ :=
  A.shift (h.movedTime z, z.2.1) r +
    (if (r : ℕ) < j ∧ j ≤ (r : ℕ) + p then
      (z.2.2 : ℝ) * h.birthRate r z.2.1 else 0) * (z.1 - h.birthTime z.2.1)

/-- **The retraction** of the data onto the birth time. -/
def retraction : AxisModel (P × I) k m where
  grid := h.widenedGrid
  centre := 0
  left := A.left.comp ContinuousMap.fst
  right := A.right.comp ContinuousMap.fst
  coords := ContinuousMap.const _ (ContinuousLinearMap.id ℝ (Coord (j + 2)))
  shift := h.movedShift
  profile z := A.profile (z.1, z.2.1)
  form z := A.form (h.movedTime z, z.2.1)
  size := A.size
  place q := A.place (h.movedPoint q, q.2.1)
  frame z := A.frame (h.movedTime z, z.2.1)
  tilt q := (1 - q.2.2 : ℝ) • A.tilt (h.movedPoint q, q.2.1)
  label z := A.label (h.movedTime z, z.2.1)
  colour := A.colour

/-- The time before the last of the retraction. -/
theorem axisTime_retraction (q : Coord (j + 2) × P × I) :
    h.retraction.axisTime p q = q.1 p := by
  simp [AxisModel.axisTime, retraction]

/-- The moved point is smooth along fibres. -/
theorem isSmoothAlongFibres_movedPoint : IsSmoothAlongFibres h.movedPoint univ :=
  IsSmoothAlongFibres.of_contDiff_param
    (g := fun z : Coord (j + 2) × ℝ × ℝ ↦
      z.1 + ((1 - z.2.2) * z.1 p + z.2.2 * z.2.1 - z.1 p) • (Pi.single p 1 : Coord (j + 2)))
    (by fun_prop) (φ := fun r : P × I ↦ (h.birthTime r.1, (r.2 : ℝ)))
    (by fun_prop) univ

/-- The moved time is smooth along fibres. -/
theorem isSmoothAlongFibres_movedTime : IsSmoothAlongFibres h.movedTime univ :=
  IsSmoothAlongFibres.of_contDiff_param
    (g := fun z : ℝ × ℝ × ℝ ↦ (1 - z.2.2) * z.1 + z.2.2 * z.2.1)
    (by fun_prop) (φ := fun r : P × I ↦ (h.birthTime r.1, (r.2 : ℝ)))
    (by fun_prop) univ

/-- Across the axis the derivative of the moved point is the identity. -/
theorem fibreDeriv_movedPoint (q : Coord (j + 2) × P × I) {v : Coord (j + 2)} (hv : v p = 0) :
    fibreDeriv h.movedPoint q v = v := by
  obtain ⟨u, z⟩ := q
  have hline : HasDerivAt (fun t : ℝ ↦ u + t • v) v 0 := Sites.hasDerivAt_add_smul _ _ _
  refine ((h.isSmoothAlongFibres_movedPoint.hasFDerivAt (q := (u, z)) trivial).comp_hasDerivAt_of_eq
    (0 : ℝ) hline (by simp)).unique ?_
  have e : ((fun x ↦ h.movedPoint (x, z)) ∘ fun t : ℝ ↦ u + t • v) =
      fun t ↦ h.movedPoint (u, z) + t • v := funext fun t ↦ by
    simp only [Function.comp_apply, movedPoint, Pi.add_apply, Pi.smul_apply, hv, smul_zero,
      add_zero]
    abel
  rw [e]
  exact Sites.hasDerivAt_add_smul _ _ _

/-- The retraction has the span of the model. -/
theorem span_retraction {X : ℝ} {z : P × I} :
    X ∈ h.retraction.axisSpan z ↔ X ∈ A.axisSpan z.1 := by
  have hn : ¬ ((((Fin.last j).castSucc : Fin (j + 2)) : ℕ) < j ∧
      j ≤ (((Fin.last j).castSucc : Fin (j + 2)) : ℕ) + p) := by simp
  simp only [AxisModel.axisSpan, retraction, (h.widenedGrid_of_not hn _ z).1,
    (h.widenedGrid_of_not hn _ z).2]

/-- The axis over the span stays on one side of a value over an interval of a lower time. -/
theorem side_of_mem {r : Fin (j + 1)} (hr : (r : ℕ) < j) {i : Fin (k r.castSucc + 1)} {s : P}
    {X : ℝ} (hX : X ∈ A.axisSpan s) {τ : ℝ}
    (hτ : τ ∈ Icc (A.grid.lo r.castSucc i s) (A.grid.hi r.castSucc i s)) :
    h.birthShift r.castSucc s < τ ∧ A.shift (X, s) r < τ ∨
      τ < h.birthShift r.castSucc s ∧ τ < A.shift (X, s) r := by
  have e : h.birthShift r.castSucc s = A.shift (h.birthTime s, s) r := by
    rw [birthShift, dif_pos (show ((r.castSucc : Fin (j + 2)) : ℕ) < j + 1 from r.isLt)]
    rfl
  have hc : ContinuousOn (fun Y ↦ A.shift (Y, s) r) (A.axisSpan s) :=
    ((continuous_apply r).comp ((continuousOn_univ.1 h.smooth_shift.continuousOn).comp
      (Continuous.prodMk_left s))).continuousOn
  have hne : ∀ Y ∈ A.axisSpan s, A.shift (Y, s) r ≠ τ := fun Y hY he ↦
    h.shift_notMem hr i s hY (he ▸ hτ)
  have key : ∀ {Y Y'}, Y ∈ A.axisSpan s → Y' ∈ A.axisSpan s → A.shift (Y, s) r < τ →
      A.shift (Y', s) r < τ := fun {Y Y'} hY hY' hlt ↦ by
    by_contra hge
    obtain ⟨Z, hZ, hZe⟩ := isPreconnected_Icc.intermediate_value hY hY' hc
      ⟨hlt.le, not_lt.1 hge⟩
    exact hne Z hZ hZe
  rw [e]
  rcases lt_or_gt_of_ne (hne _ (h.birthTime_mem s)) with hlt | hgt
  · exact Or.inl ⟨hlt, key (h.birthTime_mem s) hX hlt⟩
  · refine Or.inr ⟨hgt, lt_of_le_of_ne (not_lt.1 fun hlt ↦ ?_) (hne X hX).symm⟩
    exact lt_asymm hgt (key hX (h.birthTime_mem s) hlt)

/-- A value over an interval is at least the gap away from the birth. -/
theorem birthGap_le {r : Fin (j + 2)} {i : Fin (k r + 1)} {s : P} {τ : ℝ}
    (hτ : τ ∈ Icc (A.grid.lo r i s) (A.grid.hi r i s)) :
    h.birthGap r s ≤ |τ - h.birthShift r s| := by
  refine (Finset.inf'_le _ (Finset.mem_univ i)).trans (max_le ?_ ?_)
  · exact (sub_le_sub_right hτ.1 _).trans (le_abs_self _)
  · rw [abs_sub_comm]
    exact (sub_le_sub_left hτ.2 _).trans (le_abs_self _)

/-- A widened value over an interval of a row is a multiple, by at most one, further from the
moved shift than the value from the shift at the moved point. -/
theorem exists_ratio {r : Fin (j + 1)} (hr : (r : ℕ) < j) (hrp : j ≤ (r : ℕ) + p)
    {i : Fin (k r.castSucc + 1)} {z : P × I} {X : ℝ} (hX : X ∈ A.axisSpan z.1) {τ : ℝ}
    (hτ : τ ∈ Icc (A.grid.lo r.castSucc i z.1) (A.grid.hi r.castSucc i z.1)) :
    ∃ l ∈ Icc (0 : ℝ) 1, l * (h.birthShift r.castSucc z.1 + h.widenRate r.castSucc z *
      (τ - h.birthShift r.castSucc z.1) - h.movedShift (X, z) r) =
        τ - A.shift (h.movedTime (X, z), z.1) r := by
  have e : h.movedShift (X, z) r = A.shift (h.movedTime (X, z), z.1) r +
      z.2 * h.birthRate r z.1 * (X - h.birthTime z.1) := by
    rw [movedShift, if_pos ⟨hr, hrp⟩]
  rw [e]
  refine exists_ratio_of_widened (η := z.2 * |h.birthRate r z.1| * |h.spanWidth z.1|)
    (h.birthGap_pos hr z.1) ?_ ?_ (h.birthGap_le hτ)
    (h.side_of_mem hr (h.movedTime_mem hX) hτ)
  · rw [abs_mul, abs_mul, abs_of_nonneg z.2.2.1]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg z.2.2.1 (abs_nonneg _))
    refine le_trans ?_ (le_abs_self _)
    have hc := h.birthTime_mem z.1
    simp only [spanWidth, ContinuousMap.sub_apply]
    rw [abs_le]
    exact ⟨by linarith [hX.1, hc.2], by linarith [hX.2, hc.1]⟩
  · rw [widenRate, dif_pos (show ((r.castSucc : Fin (j + 2)) : ℕ) < j ∧
      j ≤ ((r.castSucc : Fin (j + 2)) : ℕ) + p from ⟨hr, hrp⟩)]
    rfl

/-- The moved shift of a lower time stays in the box. -/
theorem movedShift_mem {r : Fin (j + 1)} (hr : (r : ℕ) < j) {z : P × I} {X : ℝ}
    (hX : X ∈ A.axisSpan z.1) :
    h.movedShift (X, z) r ∈ Ioo (h.widenedGrid.lo r.castSucc 0 z)
      (h.widenedGrid.hi r.castSucc (Fin.last _) z) := by
  have hy := h.shift_mem r hr z.1 _ (h.movedTime_mem hX)
  rcases lt_or_ge ((r : ℕ) + p) j with hrp | hrp
  · have hn : ¬ (((r.castSucc : Fin (j + 2)) : ℕ) < j ∧
        j ≤ ((r.castSucc : Fin (j + 2)) : ℕ) + p) := fun hh ↦ by
      simp only [Fin.val_castSucc] at hh
      omega
    rw [(h.widenedGrid_of_not hn _ z).1, (h.widenedGrid_of_not hn _ z).2, movedShift,
      if_neg fun hh ↦ by omega, zero_mul, add_zero]
    exact hy
  constructor
  · obtain ⟨l, hl, e⟩ := h.exists_ratio hr hrp (i := 0) hX
      ⟨le_rfl, (A.grid.lo_lt_hi r.castSucc 0 z.1).le⟩
    change h.birthShift r.castSucc z.1 + h.widenRate r.castSucc z *
      (A.grid.lo r.castSucc 0 z.1 - h.birthShift r.castSucc z.1) < _
    by_contra hge
    nlinarith [mul_nonneg hl.1 (sub_nonneg.2 (not_lt.1 hge)), hy.1]
  · obtain ⟨l, hl, e⟩ := h.exists_ratio hr hrp (i := Fin.last _) hX
      ⟨(A.grid.lo_lt_hi r.castSucc (Fin.last _) z.1).le, le_rfl⟩
    change _ < h.birthShift r.castSucc z.1 + h.widenRate r.castSucc z *
      (A.grid.hi r.castSucc (Fin.last _) z.1 - h.birthShift r.castSucc z.1)
    by_contra hge
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hl.1 (sub_nonpos.2 (not_lt.1 hge)), hy.2]

/-- Over the widened intervals of a row the values where it may fail to be submersive stay below
the window. -/
theorem row_retraction {r : Fin (j + 1)} (hr : (r : ℕ) < j) (hrp : j ≤ (r : ℕ) + p)
    {i : Fin (k r.castSucc + 1)} {z : P × I} {X Y : ℝ} (hX : X ∈ A.axisSpan z.1)
    (hY : Y ∈ A.axisSpan z.1) {u : Coord (j + 2)} (hu : h.retraction.IsFlat p Y z r u)
    (hτ : h.movedShift (Y, z) r + axisRows p (h.retraction.coords z u) r ∈
      Icc (h.widenedGrid.lo r.castSucc i z) (h.widenedGrid.hi r.castSucc i z)) :
    A.profile (X, z.1) + A.form (h.movedTime (Y, z), z.1) u u ≤
      h.widenedGrid.lo (Fin.last (j + 1)) 0 z := by
  rw [(h.widenedGrid_of_not (fun hh ↦ by simp at hh) 0 z).1]
  set a := h.birthShift r.castSucc z.1
  set ρ := h.widenRate r.castSucc z
  set v := h.movedShift (Y, z) r + axisRows p (h.retraction.coords z u) r
  have hρ : 0 < ρ := one_pos.trans_le (h.one_le_widenRate _ _)
  have hτ₀ : a + (v - a) / ρ ∈
      Icc (A.grid.lo r.castSucc i z.1) (A.grid.hi r.castSucc i z.1) := by
    have h₁ : a + ρ * (A.grid.lo r.castSucc i z.1 - a) ≤ v := hτ.1
    have h₂ : v ≤ a + ρ * (A.grid.hi r.castSucc i z.1 - a) := hτ.2
    constructor
    · linarith [(le_div_iff₀ hρ).2 (show (A.grid.lo r.castSucc i z.1 - a) * ρ ≤ v - a by linarith)]
    · linarith [(div_le_iff₀ hρ).2 (show v - a ≤ (A.grid.hi r.castSucc i z.1 - a) * ρ by linarith)]
  obtain ⟨l, hl, e⟩ := h.exists_ratio hr hrp hY hτ₀
  have hcoord : ∀ w, h.retraction.coords z w = w := fun _ ↦ rfl
  have hrow : v - h.movedShift (Y, z) r = axisRows p u r := by simp [v, hcoord]
  rw [show a + ρ * (a + (v - a) / ρ - a) - h.movedShift (Y, z) r = axisRows p u r by
    rw [← hrow, add_sub_cancel_left, mul_div_cancel₀ _ hρ.ne', add_sub_cancel]] at e
  have hflat : A.IsFlat p (h.movedTime (Y, z)) z.1 r (l • u) := by
    obtain ⟨hu₁, hu₂⟩ := hu
    refine ⟨by simpa [h.coords_eq, hcoord] using Or.inr hu₁, fun w hw hwr ↦ ?_⟩
    rw [map_smul, smul_apply, smul_eq_mul,
      show A.form (h.movedTime (Y, z), z.1) u w = 0 from
        hu₂ w (by simpa [h.coords_eq, hcoord] using hw)
        (by simpa [h.coords_eq, hcoord] using hwr), mul_zero]
  have hflat' : A.IsFlat p (h.movedTime (Y, z)) z.1 r u := by
    obtain ⟨hu₁, hu₂⟩ := hu
    exact ⟨by simpa [h.coords_eq, hcoord] using hu₁, fun w hw hwr ↦ hu₂ w
      (by simpa [h.coords_eq, hcoord] using hw) (by simpa [h.coords_eq, hcoord] using hwr)⟩
  have hle := h.row r hr hrp i z.1 X hX _ (h.movedTime_mem hY) (l • u) hflat (by
    rw [h.coords_eq, ContinuousLinearMap.id_apply, map_smul, Pi.smul_apply, smul_eq_mul, e,
      add_sub_cancel]
    exact hτ₀)
  have hneg := h.form_nonpos_of_isFlat hflat'
  simp only [map_smul, smul_apply, smul_eq_mul] at hle
  nlinarith [mul_le_mul_of_nonpos_right (mul_le_one₀ hl.2 hl.1 hl.2) hneg]

/-- The shifts of the retraction are smooth along fibres. -/
theorem isSmoothAlongFibres_movedShift : IsSmoothAlongFibres h.movedShift univ := by
  have hs := ((h.smooth_shift.pullback (continuous_fst : Continuous fun z : P × I ↦ z.1)).mono
    (U := univ) fun _ _ ↦ trivial).comp h.isSmoothAlongFibres_movedTime isOpen_univ isOpen_univ
      (mapsTo_univ _ _)
  exact IsSmoothAlongFibres.comp_contDiff
    (g := fun z : (Fin (j + 1) → ℝ) × ℝ × (Fin (j + 1) → ℝ) × ℝ ↦ fun r ↦
      z.1 r + (if (r : ℕ) < j ∧ j ≤ (r : ℕ) + p then z.2.2.2 * z.2.2.1 r else 0) *
        (z.2.1 - 0))
    (contDiff_pi.2 fun r ↦ by split_ifs <;> fun_prop)
    (hs.prodMk (IsSmoothAlongFibres.of_contDiff_param
      (g := fun z : ℝ × ℝ × (Fin (j + 1) → ℝ) × ℝ ↦ (z.1 - z.2.1, z.2.2)) (by fun_prop)
      (φ := fun r : P × I ↦ (h.birthTime r.1, fun l ↦ h.birthRate l r.1, (r.2 : ℝ)))
      (by fun_prop) univ)) isOpen_univ |>.congr isOpen_univ fun z _ ↦ by
        funext r
        simp [retraction, movedShift]

/-- The retraction moves no interval of the last two directions. -/
theorem lastTwoGrid_widenedGrid :
    lastTwoGrid h.widenedGrid = (lastTwoGrid A.grid).comap ContinuousMap.fst := by
  have hn : ∀ l, ¬ (((lastDirections j l : Fin (j + 2)) : ℕ) < j ∧
      j ≤ ((lastDirections j l : Fin (j + 2)) : ℕ) + p) := fun l hl ↦ by
    fin_cases l <;> simp [lastDirections] at hl
  exact MovingGrid.ext_ends
    (funext₂ fun l i ↦ ContinuousMap.ext fun z ↦ (h.widenedGrid_of_not (hn l) i z).1)
    (funext₂ fun l i ↦ ContinuousMap.ext fun z ↦ (h.widenedGrid_of_not (hn l) i z).2)

/-- **The retraction is a model.** -/
theorem isAxisModel_retraction : IsAxisModel p h.retraction where
  smooth_shift := h.isSmoothAlongFibres_movedShift
  smooth_form := ((h.smooth_form.pullback
      (continuous_fst : Continuous fun z : P × I ↦ z.1)).mono (U := univ) fun _ _ ↦ trivial).comp
    h.isSmoothAlongFibres_movedTime isOpen_univ isOpen_univ (mapsTo_univ _ _)
  continuous_frame := h.continuous_frame.comp
    ((continuousOn_univ.1 h.isSmoothAlongFibres_movedTime.continuousOn).prodMk
      (continuous_fst.comp continuous_snd))
  continuous_label := h.continuous_label.comp
    ((continuousOn_univ.1 h.isSmoothAlongFibres_movedTime.continuousOn).prodMk
      (continuous_fst.comp continuous_snd))
  frame_indep _ := h.frame_indep _
  continuous_tilt := ((continuous_const.sub (continuous_subtype_val.comp
    (continuous_snd.comp continuous_snd)))).smul (h.continuous_tilt.comp
      ((continuousOn_univ.1 h.isSmoothAlongFibres_movedPoint.continuousOn).prodMk
        (continuous_fst.comp continuous_snd)))
  tilt_cross q := by
    have := h.tilt_cross (h.movedPoint q, q.2.1)
    simp only [h.coords_eq] at this
    simp [retraction, show A.tilt (h.movedPoint q, q.2.1) p = 0 from this]
  tilt_axis q hq := by
    have hq' : ∀ i, i ≠ p → q.1 i = 0 := fun i hi ↦ by simpa [retraction] using hq i hi
    simp [retraction, h.tilt_axis (h.movedPoint q, q.2.1) fun i hi ↦ by
      simp [h.coords_eq, h.movedPoint_of_ne q hi, hq' i hi]]
  smooth_place := ((h.smooth_place.pullback
      (continuous_fst : Continuous fun z : P × I ↦ z.1)).mono (U := univ) fun _ _ ↦ trivial).comp
    h.isSmoothAlongFibres_movedPoint isOpen_univ isOpen_univ (mapsTo_univ _ _)
  inj_place z u u' hu he := by
    rw [h.axisTime_retraction, h.axisTime_retraction] at hu
    have hu' : u p = u' p := hu
    have := h.inj_place z.1 (h.movedPoint (u, z)) (h.movedPoint (u', z))
      (by simp [h.axisTime_eq, hu']) he
    funext i
    rcases eq_or_ne i p with rfl | hi
    · exact hu'
    · simpa [h.movedPoint_of_ne _ hi] using congrFun this i
  imm_place q v hv e := by
    have hv' : v p = 0 := by simpa [retraction] using hv
    refine h.imm_place (h.movedPoint q, q.2.1) v (by simpa [h.coords_eq] using hv') ?_
    have hd := (h.smooth_place.hasFDerivAt (q := (h.movedPoint q, q.2.1)) trivial).comp q.1
      (h.isSmoothAlongFibres_movedPoint.hasFDerivAt (q := q) trivial)
    refine Eq.trans ?_ e
    rw [show fibreDeriv h.retraction.place q = _ from hd.fderiv]
    exact congrArg (fibreDeriv A.place (h.movedPoint q, q.2.1)) (h.fibreDeriv_movedPoint q hv').symm
  bijective z := by simpa [retraction] using bijective_id
  symm z := h.symm _
  kernel z u hu := h.kernel (h.movedTime z, z.2.1) u fun i hi ↦ by
    simpa [h.coords_eq, retraction] using hu i hi
  neg z u hu hu' := h.neg (h.movedTime z, z.2.1) u hu fun i hi ↦ by
    simpa [h.coords_eq, retraction] using hu' i hi
  pos z u hu hu' := h.pos (h.movedTime z, z.2.1) u hu fun i hi ↦ by
    simpa [h.coords_eq, retraction] using hu' i hi
  fold := by
    change IsStraightFold (lastTwoGrid h.widenedGrid) _ _ _
    rw [h.lastTwoGrid_widenedGrid]
    exact h.fold.comap ContinuousMap.fst
  shift_mem r hr z X hX := h.movedShift_mem hr (h.span_retraction.1 hX)
  untimed r hr i z X hX := by
    have hn : ¬ ((r.castSucc : Fin (j + 2)) : ℕ) < j ∨
        ¬ j ≤ ((r.castSucc : Fin (j + 2)) : ℕ) + p :=
      Or.inr (by simp only [Fin.val_castSucc]; omega)
    obtain ⟨e₁, e₂⟩ := h.widenedGrid_of_not (not_and_or.2 hn) i z
    change h.movedShift (X, z) r ∉ Icc (h.widenedGrid.lo _ i z) (h.widenedGrid.hi _ i z)
    rw [e₁, e₂, movedShift, if_neg fun hh ↦ by omega, zero_mul, add_zero]
    exact h.untimed r hr i z.1 _ (h.movedTime_mem (h.span_retraction.1 hX))
  row r hr hrp i z X hX Y hY u hu hτ :=
    h.row_retraction hr hrp (h.span_retraction.1 hX) (h.span_retraction.1 hY) hu hτ

end IsAxisBirth

end CobordismGeneral.Generation
