import Canon.CobordismGeneral.Generation.Proofs.Data.AxisRoom
import Canon.CobordismGeneral.Generation.Proofs.Legs.LineData
import Canon.CobordismGeneral.Generation.Proofs.Legs.LineEnd

/-!
# The straight lines of line data

From the constant data of a birth the rows first rise to a multiple of those following the framing
below the time before the last, which stays, then go with the label of the axis to those following
the framing, and then data go to the standard ones.  Along the first line the data keep the shape
of an axis and the slope of a birth where they have it, along the other two the shape of a birth.
Without second derivative they meet the conditions along the axis, so once the forms are enlarged
enough they meet them with the second derivatives of the fold.

## Main definitions

* `CobordismGeneral.Generation.pathSegment`, `pathMin`, `pathMax`: segments and bounds over time.
* `CobordismGeneral.Generation.IsLineData.raised`, `aligning`, `LineData.standardising`: the lines.
* `CobordismGeneral.Generation.IsLineData.formRate`: the enlargement of the forms.

## Main results

* `IsLineData.axisStep_raised`, `birthStep_aligning`, `birthStep_standardising`: the conditions.
* `IsLineData.abs_lt_room`: the enlargement makes the second derivatives small.
-/

open Set Matrix Function Canon Canon.Bordism CobordismLow
open CobordismLow.Sites (spanFold continuous_iteratedDeriv_slice)
open scoped unitInterval

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

variable {P : Type} [TopologicalSpace P] {j m : ℕ} {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)}

section Segment

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [ContinuousAdd E]
  [ContinuousSMul ℝ E]

/-- The segment between two moving values. -/
def pathSegment (f g : C(P, E)) : C(P × I, E) :=
  ⟨fun z ↦ (1 - (z.2 : ℝ)) • f z.1 + (z.2 : ℝ) • g z.1, by fun_prop⟩

/-- A point of a segment. -/
@[simp]
theorem pathSegment_apply (f g : C(P, E)) (z : P × I) :
    pathSegment f g z = (1 - (z.2 : ℝ)) • f z.1 + (z.2 : ℝ) • g z.1 :=
  rfl

/-- At a parameter it is Mathlib's affine interpolation of the two values. -/
theorem pathSegment_eq_lineMap (f g : C(P, E)) (z : P × I) :
    pathSegment f g z = AffineMap.lineMap (f z.1) (g z.1) (z.2 : ℝ) :=
  (pathSegment_apply f g z).trans (AffineMap.lineMap_apply_module _ _ _).symm

end Segment

/-- The least value over the time. -/
def pathMin (f : C(P × I, ℝ)) : C(P, ℝ) :=
  ⟨fun s ↦ sInf ((fun t : I ↦ f (s, t)) '' univ),
    isCompact_univ.continuous_sInf (f := fun s t ↦ f (s, t)) f.continuous⟩

/-- The least value is at most each. -/
theorem pathMin_le (f : C(P × I, ℝ)) (z : P × I) : pathMin f z.1 ≤ f z :=
  csInf_le (isCompact_univ.image (f.continuous.comp (Continuous.prodMk_right z.1))).bddBelow
    ⟨z.2, trivial, rfl⟩

/-- The least of positive values is positive. -/
theorem pathMin_pos {f : C(P × I, ℝ)} (hf : ∀ z, 0 < f z) (s : P) : 0 < pathMin f s := by
  obtain ⟨t, -, ht⟩ := (isCompact_univ.image
    (f.continuous.comp (Continuous.prodMk_right s))).sInf_mem (univ_nonempty.image _)
  exact (hf (s, t)).trans_eq ht

/-- The greatest value over the time. -/
def pathMax (f : C(P × I, ℝ)) : C(P, ℝ) :=
  ⟨fun s ↦ sSup ((fun t : I ↦ f (s, t)) '' univ),
    isCompact_univ.continuous_sSup (f := fun s t ↦ f (s, t)) f.continuous⟩

/-- Each value is at most the greatest. -/
theorem le_pathMax (f : C(P × I, ℝ)) (z : P × I) : f z ≤ pathMax f z.1 :=
  le_csSup (isCompact_univ.image (f.continuous.comp (Continuous.prodMk_right z.1))).bddAbove
    ⟨z.2, trivial, rfl⟩

namespace LineData

variable (X : LineData P k m p)

/-- Line data with other rows, forms and labels over a time. -/
def withData (T : Rows (P × I) (j + 1)) (H : Forms (P × I) (j + 1))
    (L : C(P × I, Fin (j + 2) → Coord (j + 2))) : LineData (P × I) k m p :=
  { X.comap ContinuousMap.fst with rows := T, form := H, label := L }

/-- The rows following the framing. -/
def alignedData : Rows P (j + 1) :=
  ⟨fun s ↦ timedRow (alignedRows (X.framing s) (X.label s)),
    continuous_timedRow_comp (continuous_alignedRows X.framing.continuous X.label.continuous)⟩

/-- The labels with that of the axis at the last vector. -/
def alignedLabel : C(P, Fin (j + 2) → Coord (j + 2)) :=
  ⟨fun s ↦ alignLabel (X.framing s) (X.label s),
    continuous_alignLabel X.framing.continuous X.label.continuous⟩

/-- The standard labels. -/
def standardLabel : C(P, Fin (j + 2) → Coord (j + 2)) :=
  ⟨fun s ↦ frameLabel (X.framing s), continuous_frameLabel⟩

/-- **The third line**: the data become standard. -/
def standardising : LineData (P × I) k m p :=
  X.withData (pathSegment X.alignedData (timedRows X.framing))
    (pathSegment X.form (modelForm X.framing (p : ℕ)))
    (pathSegment X.alignedLabel X.standardLabel)

/-- The room of the jets without second derivative along the axis. -/
def jetRoom : C(P, ℝ) :=
  ⟨fun s ↦ axisRoom (p : ℕ) ((2 : ℝ) • X.form s) (X.rows s) (X.label s),
    continuous_axisRoom (n := j + 1) (X.form.continuous.const_smul (2 : ℝ)) X.rows.continuous
      X.label.continuous⟩

end LineData

namespace IsLineData

variable {X : LineData P k m p} (h : IsLineData X)

/-- The time of a birth: where the slope of the fold is least. -/
abbrev birthTime : P → ℝ := h.line.fold.tiltPoint

include h in
/-- It is in the span. -/
theorem birthTime_mem (s : P) : h.birthTime s ∈ Icc (X.grid.lo (Fin.last j).castSucc 0 s)
    (X.grid.hi (Fin.last j).castSucc (Fin.last _) s) := by
  obtain ⟨h₀, -, h₂⟩ := h.line.fold.inside s
  obtain ⟨h₃, h₄⟩ := (h.line.fold.tiltPoint_spec s).1
  exact ⟨(h₀.trans_le h₃).le, (h₄.trans_lt h₂).le⟩

/-- A degenerate point of the fold over the box is the time of a birth. -/
theorem eq_birthTime {s : P} {x : ℝ} (hx : x ∈ spanFold (lastTwoGrid X.grid) X.profile s)
    (h₂ : deriv (deriv fun x ↦ X.profile (x, s)) x = 0) : x = h.birthTime s :=
  eq_tiltPoint_of_deriv_deriv h.line.fold hx h₂

/-- The cubic coefficient at the time of a birth. -/
def cubic : C(P, ℝ) :=
  ⟨fun s ↦ iteratedDeriv 3 (fun x ↦ X.profile (x, s)) (h.birthTime s),
    continuous_iteratedDeriv_slice h.line.fold.smooth 3 h.line.fold.continuous_tiltPoint
      continuous_id⟩

/-- It is positive. -/
theorem cubic_pos (s : P) : 0 < h.cubic s :=
  h.line.fold.third s _

/-- The scaled rows below the time before the last of the data. -/
def scaled : Rows P (j + 1) :=
  ⟨fun s ↦ scaledRows (X.framing s) (X.label s) (X.rows s)
      (scaleFactor (X.framing s) (X.rows s) (X.form s) (X.label s) (h.cubic s)),
    continuous_clm_apply.2 fun u ↦ continuous_pi fun r ↦ by
      simp only [scaledRows_apply]
      split_ifs
      · exact (continuous_apply r).comp (X.rows.continuous.clm_apply continuous_const)
      · exact (continuous_scaleFactor j.succ_pos X.framing.continuous X.rows.continuous
          X.form.continuous
          (continuous_alignedRows X.framing.continuous X.label.continuous) h.cubic.continuous
          h.line.shape).mul
          ((continuous_apply r).comp (X.alignedData.continuous.clm_apply continuous_const))⟩

/-- **The first line**: the rows rise. -/
def raised : LineData (P × I) k m p :=
  X.withData (pathSegment X.rows h.scaled) (X.form.comp ContinuousMap.fst)
    (X.label.comp ContinuousMap.fst)

/-- **The second line**: rows and label follow the framing. -/
def aligning : LineData (P × I) k m p :=
  X.withData (pathSegment h.scaled X.alignedData) (X.form.comp ContinuousMap.fst)
    (pathSegment X.label X.alignedLabel)

/-- The scaled rows have the shape of a birth. -/
theorem isBirthShape_scaled (s : P) :
    IsBirthShape (X.framing s) (h.scaled s) (X.form s) (X.label s) (h.cubic s) :=
  (h.line.shape s).isBirthShape_scaled j.succ_pos (h.cubic_pos s)

/-- On the first line the data have the shape of an axis. -/
theorem isAxisShape_raised (z : P × I) : IsAxisShape (X.framing z.1) (h.raised.rows z)
    (h.raised.form z) (h.raised.label z) :=
  (h.line.shape z.1).convex_rows (h.isBirthShape_scaled z.1).isAxisShape
    (fun u r hr ↦ by simp [scaled, scaledRows_apply, hr]) z.2.2

/-- On the second line the data have the shape of a birth. -/
theorem isBirthShape_aligning (z : P × I) : IsBirthShape (X.framing z.1) (h.aligning.rows z)
    (h.aligning.form z) (h.aligning.label z) (h.cubic z.1) := by
  have e := (h.isBirthShape_scaled z.1).segment_align z.2.2
  exact e

/-- On the third line the data have the shape of a birth. -/
theorem isBirthShape_standardising (z : P × I) : IsBirthShape (X.framing z.1)
    (X.standardising.rows z) (X.standardising.form z) (X.standardising.label z)
    (h.cubic z.1) := by
  have e := (h.isBirthShape_scaled z.1).segment_standard one_pos z.2.2 (h.cubic_pos z.1)
  rw [one_smul] at e
  exact e

/-- The first line keeps the time before the last. -/
theorem birthAxis_scaled (s : P) : birthAxis (h.scaled s) = birthAxis (X.rows s) :=
  ContinuousLinearMap.ext fun u ↦ by
    have hr : ((Fin.last j : Fin (j + 1)) : ℕ) + 1 = j + 1 := by simp
    rw [birthAxis_apply _ u hr, birthAxis_apply _ u hr]
    simp [scaled, scaledRows_apply]

/-- **On the first line** the jets meet the conditions along the axis. -/
theorem axisStep_raised (z : P × I) :
    (ofJet (h.raised.jet z 0 (h.cubic z.1))).IsAllowed ((p : ℕ) + 1) ∧
      (ofJet (h.raised.jet z 0 (h.cubic z.1))).IsAxisSlope (p : ℕ) :=
  axisStep_birthJet_segment (h.birthAxis_scaled z.1) z.2.2
    (h.data z.1 _ (h.birthTime_mem z.1) 0 left_mem_uIcc)
    ((((h.isBirthShape_scaled z.1).smul_form two_pos).isBirthSlope_birthJet j.succ_pos).isAxisSlope)

/-- At a birth the first line keeps the slope. -/
theorem birthStep_raised (z : P × I)
    (hb : h.birthTime z.1 ∈ spanFold (lastTwoGrid X.grid) X.profile z.1)
    (hd : deriv (fun x ↦ X.profile (x, z.1)) (h.birthTime z.1) = 0)
    (h₂ : deriv (deriv fun x ↦ X.profile (x, z.1)) (h.birthTime z.1) = 0) :
    (ofJet (h.raised.jet z 0 (h.cubic z.1))).IsBirthSlope (p : ℕ) :=
  birthStep_birthJet_segment (h.birthAxis_scaled z.1) z.2.2 (h.birth z.1 _ hb hd h₂)
    (((h.isBirthShape_scaled z.1).smul_form two_pos).isBirthSlope_birthJet j.succ_pos)

/-- **On the second line** the jets are births with slope. -/
theorem birthStep_aligning (z : P × I) :
    (ofJet (h.aligning.jet z 0 (h.cubic z.1))).IsAllowed ((p : ℕ) + 1) ∧
      (ofJet (h.aligning.jet z 0 (h.cubic z.1))).IsBirthSlope (p : ℕ) :=
  ((h.isBirthShape_aligning z).smul_form two_pos).birthStep_birthJet j.succ_pos

/-- **On the third line** the jets are births with slope. -/
theorem birthStep_standardising (z : P × I) :
    (ofJet (X.standardising.jet z 0 (h.cubic z.1))).IsAllowed ((p : ℕ) + 1) ∧
      (ofJet (X.standardising.jet z 0 (h.cubic z.1))).IsBirthSlope (p : ℕ) :=
  ((h.isBirthShape_standardising z).smul_form two_pos).birthStep_birthJet j.succ_pos

/-- The room of the three lines. -/
def room : C(P, ℝ) :=
  pathMin (h.raised.jetRoom ⊓ (h.aligning.jetRoom ⊓ X.standardising.jetRoom))

/-- The room is positive. -/
theorem room_pos (s : P) : 0 < h.room s := by
  refine pathMin_pos (fun z ↦ lt_min ?_ (lt_min ?_ ?_)) s
  · exact axisRoom_pos ((h.isAxisShape_raised z).smul_form two_pos).symm (h.cubic_pos z.1)
      (h.axisStep_raised z)
  · exact axisRoom_pos ((h.isBirthShape_aligning z).smul_form two_pos).symm (h.cubic_pos z.1)
      ⟨(h.birthStep_aligning z).1, (h.birthStep_aligning z).2.isAxisSlope⟩
  · exact axisRoom_pos ((h.isBirthShape_standardising z).smul_form two_pos).symm (h.cubic_pos z.1)
      ⟨(h.birthStep_standardising z).1, (h.birthStep_standardising z).2.isAxisSlope⟩

/-- The greatest second derivative of the fold over the span. -/
def secondBound : C(P, ℝ) :=
  pathMax ⟨fun z ↦ |iteratedDeriv 2 (fun x ↦ X.profile (x, z.1))
      ((1 - (z.2 : ℝ)) * X.grid.lo (Fin.last j).castSucc 0 z.1 +
        z.2 * X.grid.hi (Fin.last j).castSucc (Fin.last _) z.1)|,
    (continuous_iteratedDeriv_slice h.line.fold.smooth 2 (by fun_prop) continuous_fst).abs⟩

/-- The second derivatives over the span are at most that. -/
theorem abs_second_le {s : P} {x : ℝ} (hx : x ∈ Icc (X.grid.lo (Fin.last j).castSucc 0 s)
    (X.grid.hi (Fin.last j).castSucc (Fin.last _) s)) :
    |deriv (deriv fun x ↦ X.profile (x, s)) x| ≤ h.secondBound s := by
  have hle : X.grid.lo (Fin.last j).castSucc 0 s ≤ X.grid.hi (Fin.last j).castSucc (Fin.last _) s :=
    hx.1.trans hx.2
  rw [← segment_eq_Icc hle, segment_eq_image] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  refine le_trans (le_of_eq ?_) (le_pathMax _ (s, ⟨t, ht⟩))
  change _ = |iteratedDeriv 2 _ _|
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  rfl

/-- The enlargement of the forms. -/
def formRate : C(P, ℝ) :=
  ⟨fun s ↦ 1 + h.secondBound s / h.room s,
    continuous_const.add (h.secondBound.continuous.div h.room.continuous fun s ↦
      (h.room_pos s).ne')⟩

/-- It is at least one. -/
theorem one_le_formRate (s : P) : 1 ≤ h.formRate s :=
  le_add_of_nonneg_right (div_nonneg
    ((abs_nonneg _).trans (h.abs_second_le (h.birthTime_mem s))) (h.room_pos s).le)

/-- **Divided by it the second derivatives of the fold are below the room.** -/
theorem abs_lt_room {s : P} {x c : ℝ} (hx : x ∈ Icc (X.grid.lo (Fin.last j).castSucc 0 s)
    (X.grid.hi (Fin.last j).castSucc (Fin.last _) s))
    (hc : c ∈ uIcc 0 (deriv (deriv fun x ↦ X.profile (x, s)) x)) :
    |c / h.formRate s| < h.room s := by
  have hr := h.room_pos s
  have hpos : 0 < h.formRate s := one_pos.trans_le (h.one_le_formRate s)
  have hcb : |c| ≤ h.secondBound s := by
    simpa using (abs_sub_left_of_mem_uIcc hc).trans (by simpa using h.abs_second_le hx)
  rw [abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
  change _ < h.room s * (1 + h.secondBound s / h.room s)
  rw [mul_add, mul_one, mul_div_cancel₀ _ hr.ne']
  linarith

end IsLineData

end CobordismGeneral.Generation
