import Canon.CobordismGeneral.Generation.Proofs.Legs.LineReach

/-!
# The stages from line data to standard ones

Line data first grow: their forms are enlarged until the second derivatives of the fold are small
and their lower intervals are stretched as far as the lines ask.  Then they follow the three lines
with these forms and intervals, and last the standard forms shrink back.  Every stage consists of
line data of a star over the parameters and a time.

## Main definitions

* `CobordismGeneral.Generation.IsLineData.farRate`: the stretch of the intervals.
* `CobordismGeneral.Generation.IsLineData.growing`, `raising`, `following`, `straightening`,
  `normalising`: the five stages.

## Main results

* `IsLineData.isLineData_growing` and the same of the other four stages.
* `IsLineData.lineBound_le_normalising`: at the end the intervals reach the distance asked.
-/

open Set Matrix Function Canon Canon.Bordism CobordismLow
open CobordismLow.Sites (spanFold)
open scoped unitInterval

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

variable {P : Type} [TopologicalSpace P] {j m : ℕ} {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)}

namespace IsLineData

variable {X : LineData P k m p} (h : IsLineData X)

/-- Forms over a time enlarged by the rate of the parameter. -/
def enlarged (H : Forms (P × I) (j + 1)) : Forms (P × I) (j + 1) :=
  ⟨fun z ↦ h.formRate z.1 • H z,
    (h.formRate.continuous.comp continuous_fst).smul H.continuous⟩

/-- An enlarged form. -/
@[simp]
theorem enlarged_apply (H : Forms (P × I) (j + 1)) (z : P × I) :
    h.enlarged H z = h.formRate z.1 • H z :=
  rfl

/-- The forms of the standard data while they shrink back. -/
def shrinkingForm : Forms (P × I) (j + 1) :=
  pathSegment ⟨fun s ↦ h.formRate s • modelForm X.framing (p : ℕ) s,
    h.formRate.continuous.smul (modelForm X.framing (p : ℕ)).continuous⟩
    (modelForm X.framing (p : ℕ))

/-- A shrinking form is a positive multiple of that of the model. -/
theorem exists_shrinkingForm_eq (z : P × I) :
    ∃ a : ℝ, 0 < a ∧ h.shrinkingForm z = a • modelBilin (p : ℕ) (X.framing z.1).1 :=
  ⟨(1 - (z.2 : ℝ)) * h.formRate z.1 + z.2,
    by
      simpa only [mem_Ioi, smul_eq_mul, mul_one] using convex_Ioi (0 : ℝ)
        (mem_Ioi.2 (one_pos.trans_le (h.one_le_formRate z.1))) (mem_Ioi.2 one_pos)
        (sub_nonneg.2 z.2.2.2) z.2.2.1 (sub_add_cancel 1 (z.2 : ℝ)),
    by simp [shrinkingForm, add_smul, smul_smul]⟩

include h in
/-- The framings have the last vector orthogonal to the others. -/
theorem orth (s : P) (i : Fin (p : ℕ)) :
    (X.framing s).1 i.castSucc ⬝ᵥ (X.framing s).1 (Fin.last (p : ℕ)) = 0 :=
  (h.line.shape s).orth_last i

/-- The raised data have the shape of an axis. -/
theorem isAxisShape_enlarged_raised (z : P × I) : IsAxisShape (X.framing z.1) (h.raised.rows z)
    (h.enlarged h.raised.form z) (h.raised.label z) :=
  (h.isAxisShape_raised z).smul_form (one_pos.trans_le (h.one_le_formRate z.1))

/-- The data following the framing have the shape of an axis. -/
theorem isAxisShape_enlarged_aligning (z : P × I) : IsAxisShape (X.framing z.1)
    (h.aligning.rows z) (h.enlarged h.aligning.form z) (h.aligning.label z) :=
  ((h.isBirthShape_aligning z).smul_form (one_pos.trans_le (h.one_le_formRate z.1))).isAxisShape

/-- The data becoming standard have the shape of an axis. -/
theorem isAxisShape_enlarged_standardising (z : P × I) : IsAxisShape (X.framing z.1)
    (X.standardising.rows z) (h.enlarged X.standardising.form z) (X.standardising.label z) :=
  ((h.isBirthShape_standardising z).smul_form
    (one_pos.trans_le (h.one_le_formRate z.1))).isAxisShape

/-- The shrinking standard data have the shape of an axis. -/
theorem isAxisShape_shrinking (z : P × I) : IsAxisShape (X.framing z.1)
    (((timedRows X.framing).comp ContinuousMap.fst) z) (h.shrinkingForm z)
    ((X.standardLabel.comp ContinuousMap.fst) z) := by
  obtain ⟨a, ha, e⟩ := h.exists_shrinkingForm_eq z
  rw [e]
  exact (isBirthShape_standard (X.framing z.1) (h.orth z.1) ha one_pos).isAxisShape

/-- **The stretch of the intervals**: one and what the lines ask. -/
def farRate : C(P, ℝ) :=
  ContinuousMap.const P 1 +
    (h.reachRate h.raised.rows (h.enlarged h.raised.form) h.raised.label
        h.isAxisShape_enlarged_raised +
      h.reachRate h.aligning.rows (h.enlarged h.aligning.form) h.aligning.label
        h.isAxisShape_enlarged_aligning +
      h.reachRate X.standardising.rows (h.enlarged X.standardising.form) X.standardising.label
        h.isAxisShape_enlarged_standardising +
      h.reachRate ((timedRows X.framing).comp ContinuousMap.fst) h.shrinkingForm
        (X.standardLabel.comp ContinuousMap.fst) h.isAxisShape_shrinking)

/-- It is at least one and at least what each line asks. -/
theorem le_farRate (s : P) :
    1 ≤ h.farRate s ∧
      h.reachRate _ _ _ h.isAxisShape_enlarged_raised s ≤ h.farRate s ∧
      h.reachRate _ _ _ h.isAxisShape_enlarged_aligning s ≤ h.farRate s ∧
      h.reachRate _ _ _ h.isAxisShape_enlarged_standardising s ≤ h.farRate s ∧
      h.reachRate _ _ _ h.isAxisShape_shrinking s ≤ h.farRate s := by
  have h₁ := h.reachRate_nonneg _ _ _ h.isAxisShape_enlarged_raised s
  have h₂ := h.reachRate_nonneg _ _ _ h.isAxisShape_enlarged_aligning s
  have h₃ := h.reachRate_nonneg _ _ _ h.isAxisShape_enlarged_standardising s
  have h₄ := h.reachRate_nonneg _ _ _ h.isAxisShape_shrinking s
  simp only [farRate, ContinuousMap.add_apply, ContinuousMap.const_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The stretch over a time is at least one. -/
theorem one_le_farRate_comp (z : P × I) : 1 ≤ h.farRate.comp ContinuousMap.fst z :=
  (h.le_farRate z.1).1

/-- The stretch while growing is at least one. -/
theorem one_le_growingRate (z : P × I) :
    1 ≤ pathSegment (ContinuousMap.const P 1) h.farRate z :=
  (convex_Ici (1 : ℝ)) (mem_Ici.2 le_rfl) (h.le_farRate z.1).1 (sub_nonneg.2 z.2.2.2) z.2.2.1
    (sub_add_cancel 1 (z.2 : ℝ))

/-- Data over a time with the stretched intervals. -/
def far (T : Rows (P × I) (j + 1)) (H : Forms (P × I) (j + 1))
    (L : C(P × I, Fin (j + 2) → Coord (j + 2))) : LineData (P × I) k m p :=
  { X.withData T H L with
    grid := stretchGrid (X.grid.comap ContinuousMap.fst) h.one_le_farRate_comp }

/-- **Growing**: forms are enlarged and lower intervals stretched. -/
def growing : LineData (P × I) k m p :=
  { X.withData (X.rows.comp ContinuousMap.fst)
      (pathSegment X.form
        ⟨fun s ↦ h.formRate s • X.form s, h.formRate.continuous.smul X.form.continuous⟩)
      (X.label.comp ContinuousMap.fst) with
    grid := stretchGrid (X.grid.comap ContinuousMap.fst) h.one_le_growingRate }

/-- **Raising**: the first line. -/
def raising : LineData (P × I) k m p :=
  h.far h.raised.rows (h.enlarged h.raised.form) h.raised.label

/-- **Following**: the second line. -/
def following : LineData (P × I) k m p :=
  h.far h.aligning.rows (h.enlarged h.aligning.form) h.aligning.label

/-- **Straightening**: the third line. -/
def straightening : LineData (P × I) k m p :=
  h.far X.standardising.rows (h.enlarged X.standardising.form) X.standardising.label

/-- **Normalising**: the standard forms shrink back. -/
def normalising : LineData (P × I) k m p :=
  h.far ((timedRows X.framing).comp ContinuousMap.fst) h.shrinkingForm
    (X.standardLabel.comp ContinuousMap.fst)

/-- The span of the time before the last is not stretched. -/
theorem span_stretch {D : MovingGrid (P × I) k} {c : C(P × I, ℝ)} (hc : ∀ z, 1 ≤ c z) (z : P × I) :
    (stretchGrid D hc).lo (Fin.last j).castSucc 0 z = D.lo (Fin.last j).castSucc 0 z ∧
      (stretchGrid D hc).hi (Fin.last j).castSucc (Fin.last _) z =
        D.hi (Fin.last j).castSucc (Fin.last _) z := by
  simp [lowerScale]

/-- The distance asked does not read the lower intervals. -/
theorem lineBound_stretch {B : C(P × I, FramingSpace ((p : ℕ) + 1) (j + 2))}
    {T : Rows (P × I) (j + 1)} {H : Forms (P × I) (j + 1)} {D : MovingGrid (P × I) k}
    {μ : ℝ × (P × I) → ℝ} {c : C(P × I, ℝ)} (hc : ∀ z, 1 ≤ c z) (e : Fin (j + 1)) (z : P × I) :
    lineBound B T H (stretchGrid D hc) μ e z = lineBound B T H D μ e z := by
  simp only [lineBound, (span_stretch hc z).1, (span_stretch hc z).2, lastTwoGrid_stretchGrid]

section Far

variable {T : Rows (P × I) (j + 1)} {H : Forms (P × I) (j + 1)}
  {L : C(P × I, Fin (j + 2) → Coord (j + 2))}

/-- The intervals of far data reach the distance asked. -/
theorem lineBound_le_far (hshape : ∀ z, IsAxisShape (X.framing z.1) (T z) (H z) (L z))
    (hle : ∀ s, h.reachRate T H L hshape s ≤ h.farRate s) (e : Fin (j + 1)) (he : (e : ℕ) < j)
    (he' : j + 1 ≤ (e : ℕ) + ((p : ℕ) + 1)) (i : Fin (k e.castSucc + 1)) (z : P × I) (t : ℝ)
    (ht : t ∈ Icc ((h.far T H L).grid.lo e.castSucc i z) ((h.far T H L).grid.hi e.castSucc i z)) :
    lineBound (h.far T H L).framing T H (h.far T H L).grid (h.far T H L).profile e z ≤ |t| := by
  refine (lineBound_stretch (D := X.grid.comap ContinuousMap.fst) h.one_le_farRate_comp e
    z).trans_le ?_
  refine h.lineBound_le_reachRate T H L hshape he he' (z := z) (hle z.1)
    (one_pos.trans_le (h.le_farRate z.1).1) (i := i) ?_
  simpa [far, lowerScale, he, MovingGrid.comap] using ht

/-- **Far data are line data of a star** when they have the shape of an axis, no timeless row and
jets in the conditions. -/
theorem isLineData_far (hshape : ∀ z, IsAxisShape (X.framing z.1) (T z) (H z) (L z))
    (hle : ∀ s, h.reachRate T H L hshape s ≤ h.farRate s)
    (h0 : ∀ e : Fin (j + 1), (e : ℕ) + ((p : ℕ) + 1) < j + 1 → ∀ z v, T z v e = 0)
    (hdata : ∀ z : P × I, ∀ x ∈ Icc (X.grid.lo (Fin.last j).castSucc 0 z.1)
        (X.grid.hi (Fin.last j).castSucc (Fin.last _) z.1),
      ∀ c ∈ uIcc 0 (deriv (deriv fun x ↦ X.profile (x, z.1)) x), ∀ d, 0 < d →
        (ofJet (birthJet ((2 : ℝ) • H z) (T z) (L z) c d)).IsAllowed ((p : ℕ) + 1) ∧
          (ofJet (birthJet ((2 : ℝ) • H z) (T z) (L z) c d)).IsAxisSlope (p : ℕ))
    (hbirth : ∀ z : P × I, h.birthTime z.1 ∈ spanFold (lastTwoGrid X.grid) X.profile z.1 →
      deriv (fun x ↦ X.profile (x, z.1)) (h.birthTime z.1) = 0 →
        deriv (deriv fun x ↦ X.profile (x, z.1)) (h.birthTime z.1) = 0 →
          (ofJet (birthJet ((2 : ℝ) • H z) (T z) (L z) 0 (h.cubic z.1))).IsBirthSlope (p : ℕ)) :
    IsLineData (h.far T H L) where
  line := by
    have hl := h.line.comap (ContinuousMap.fst : C(P × I, P))
    have hs := hl.stretch h.one_le_farRate_comp
    exact IsBirthLine.of_reach hs.fold hshape h0 hs.origin hs.centre hs.untimed
      fun e he he' i z t ht ↦ h.lineBound_le_far hshape hle e he he' i z t ht
  data z x hx c hc := by
    obtain ⟨e₁, e₂⟩ := span_stretch (D := X.grid.comap ContinuousMap.fst) h.one_le_farRate_comp z
    rw [show (h.far T H L).grid =
      stretchGrid (X.grid.comap ContinuousMap.fst) h.one_le_farRate_comp from
      rfl, e₁, e₂] at hx
    exact hdata z x hx c hc _ (h.line.fold.third z.1 x)
  birth z x hx hd h₂ := by
    rw [show lastTwoGrid (h.far T H L).grid = lastTwoGrid (X.grid.comap ContinuousMap.fst) from
      lastTwoGrid_stretchGrid _ h.one_le_farRate_comp] at hx
    obtain rfl : x = h.birthTime z.1 := h.eq_birthTime (s := z.1) hx h₂
    exact hbirth z hx hd h₂

end Far

/-- Small second derivatives for enlarged forms. -/
theorem axisStep_enlarged {z : P × I} {H : Forms (P × I) (j + 1)}
    {T : Coord (j + 1 + 1) →L[ℝ] Coord (j + 1)} {L : Fin (j + 1 + 1) → Coord (j + 1 + 1)}
    (hsymm : ∀ u w, H z u w = H z w u)
    (hroom : h.room z.1 ≤ axisRoom (p : ℕ) ((2 : ℝ) • H z) T L) {x c d : ℝ}
    (hx : x ∈ Icc (X.grid.lo (Fin.last j).castSucc 0 z.1)
      (X.grid.hi (Fin.last j).castSucc (Fin.last _) z.1))
    (hc : c ∈ uIcc 0 (deriv (deriv fun x ↦ X.profile (x, z.1)) x)) (hd : 0 < d) :
    (ofJet (birthJet ((2 : ℝ) • h.enlarged H z) T L c d)).IsAllowed ((p : ℕ) + 1) ∧
      (ofJet (birthJet ((2 : ℝ) • h.enlarged H z) T L c d)).IsAxisSlope (p : ℕ) := by
  rw [enlarged_apply, smul_comm]
  exact axisStep_birthJet_smul (one_pos.trans_le (h.one_le_formRate z.1))
    (axisStep_of_lt_axisRoom (fun u w ↦ by simp [hsymm u w]) hd
      ((h.abs_lt_room hx hc).trans_le hroom))

/-- The slope of a birth for enlarged forms. -/
theorem birthStep_enlarged {z : P × I} {H : Forms (P × I) (j + 1)}
    {T : Coord (j + 1 + 1) →L[ℝ] Coord (j + 1)} {L : Fin (j + 1 + 1) → Coord (j + 1 + 1)} {d : ℝ}
    (hQ : (ofJet (birthJet ((2 : ℝ) • H z) T L 0 d)).IsAllowed ((p : ℕ) + 1) ∧
      (ofJet (birthJet ((2 : ℝ) • H z) T L 0 d)).IsBirthSlope (p : ℕ)) :
    (ofJet (birthJet ((2 : ℝ) • h.enlarged H z) T L 0 d)).IsBirthSlope (p : ℕ) := by
  rw [enlarged_apply, smul_comm]
  exact (birthStep_birthJet_smul (one_pos.trans_le (h.one_le_formRate z.1))
    (by rwa [zero_div])).2

/-- A timeless row of the vectors of a framing is zero. -/
theorem timedRow_untimed (R : Fin ((p : ℕ) + 1) → Coord (j + 2)) {e : Fin (j + 1)}
    (he : (e : ℕ) + ((p : ℕ) + 1) < j + 1) (v : Coord (j + 2)) : timedRow R v e = 0 := by
  rw [timedRow_apply, dif_neg (by omega)]

/-- The scaled rows have no timeless row. -/
theorem scaled_untimed {e : Fin (j + 1)} (he : (e : ℕ) + ((p : ℕ) + 1) < j + 1) (s : P)
    (v : Coord (j + 2)) : h.scaled s v e = 0 := by
  simp [scaled, scaledRows_apply, timedRow_untimed _ he, show (e : ℕ) ≠ j by omega]

/-- The room is below that of each line. -/
theorem room_le (z : P × I) : h.room z.1 ≤ h.raised.jetRoom z ∧ h.room z.1 ≤ h.aligning.jetRoom z ∧
    h.room z.1 ≤ X.standardising.jetRoom z := by
  have := pathMin_le (h.raised.jetRoom ⊓ (h.aligning.jetRoom ⊓ X.standardising.jetRoom)) z
  simpa [room, le_min_iff] using this

/-- **Growing data are line data of a star.** -/
theorem isLineData_growing : IsLineData h.growing := by
  have hl := h.line.comap (ContinuousMap.fst : C(P × I, P))
  have hρ : ∀ z : P × I, 1 ≤ (1 - (z.2 : ℝ)) + z.2 * h.formRate z.1 := fun z ↦ by
    nlinarith [h.one_le_formRate z.1, z.2.2.1]
  have hH : ∀ z : P × I, h.growing.form z =
      ((1 - (z.2 : ℝ)) + z.2 * h.formRate z.1) • X.form z.1 := fun z ↦ by
    simp [growing, LineData.withData, add_smul, smul_smul]
  refine ⟨(hl.smul_form hρ hH).stretch h.one_le_growingRate, fun z x hx c hc ↦ ?_,
    fun z x hx hd h₂ ↦ ?_⟩
  · obtain ⟨e₁, e₂⟩ := span_stretch (D := X.grid.comap ContinuousMap.fst) h.one_le_growingRate z
    rw [show h.growing.grid =
      stretchGrid (X.grid.comap ContinuousMap.fst) h.one_le_growingRate from rfl,
      e₁, e₂] at hx
    have hpos := one_pos.trans_le (hρ z)
    change (ofJet (birthJet _ _ _ _ _)).IsAllowed _ ∧ (ofJet (birthJet _ _ _ _ _)).IsAxisSlope _
    rw [hH, smul_comm]
    refine axisStep_birthJet_smul hpos (h.data z.1 x hx _ ?_)
    have hmem := (convex_uIcc _ _) (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 _) hc
      (sub_nonneg.2 (inv_le_one_of_one_le₀ (hρ z))) (inv_nonneg.2 hpos.le) (sub_add_cancel 1 _)
    simp only [smul_eq_mul, mul_zero, zero_add] at hmem
    rw [div_eq_inv_mul]
    exact hmem
  · rw [show lastTwoGrid h.growing.grid = lastTwoGrid (X.grid.comap ContinuousMap.fst) from
      lastTwoGrid_stretchGrid _ h.one_le_growingRate] at hx
    change (ofJet (birthJet _ _ _ _ _)).IsBirthSlope _
    rw [hH, smul_comm]
    refine (birthStep_birthJet_smul (one_pos.trans_le (hρ z)) ?_).2
    rw [zero_div]
    exact ⟨(h.data z.1 x (Ioo_subset_Icc_self (hx 0)) 0 left_mem_uIcc).1, h.birth z.1 x hx hd h₂⟩

/-- **Raising data are line data of a star.** -/
theorem isLineData_raising : IsLineData h.raising :=
  h.isLineData_far h.isAxisShape_enlarged_raised (fun s ↦ (h.le_farRate s).2.1)
    (fun e he z v ↦ by
      simp [raised, LineData.withData, h.scaled_untimed he, h.line.rows_untimed e he])
    (fun z _ hx _ hc _ hd ↦
      h.axisStep_enlarged (h.isAxisShape_raised z).symm (h.room_le z).1 hx hc hd)
    fun z hb hd h₂ ↦ h.birthStep_enlarged ⟨(h.axisStep_raised z).1, h.birthStep_raised z hb hd h₂⟩

/-- **Following data are line data of a star.** -/
theorem isLineData_following : IsLineData h.following :=
  h.isLineData_far h.isAxisShape_enlarged_aligning (fun s ↦ (h.le_farRate s).2.2.1)
    (fun e he z v ↦ by
      simp [aligning, LineData.withData, LineData.alignedData, h.scaled_untimed he,
        timedRow_untimed _ he])
    (fun z _ hx _ hc _ hd ↦
      h.axisStep_enlarged (h.isBirthShape_aligning z).symm (h.room_le z).2.1 hx hc hd)
    fun z _ _ _ ↦ h.birthStep_enlarged (h.birthStep_aligning z)

/-- **Straightening data are line data of a star.** -/
theorem isLineData_straightening : IsLineData h.straightening :=
  h.isLineData_far h.isAxisShape_enlarged_standardising (fun s ↦ (h.le_farRate s).2.2.2.1)
    (fun e he z v ↦ by
      simp [LineData.standardising, LineData.withData, LineData.alignedData,
        timedRow_untimed _ he])
    (fun z _ hx _ hc _ hd ↦
      h.axisStep_enlarged (h.isBirthShape_standardising z).symm (h.room_le z).2.2 hx hc hd)
    fun z _ _ _ ↦ h.birthStep_enlarged (h.birthStep_standardising z)

/-- The jets of shrinking standard data meet the conditions of the step for every second
derivative. -/
theorem birthStep_shrinking (z : P × I) (c : ℝ) {d : ℝ} (hd : 0 < d) :
    (ofJet (birthJet ((2 : ℝ) • h.shrinkingForm z) (timedRow (X.framing z.1).1)
        (frameLabel (X.framing z.1)) c d)).IsAllowed ((p : ℕ) + 1) ∧
      (ofJet (birthJet ((2 : ℝ) • h.shrinkingForm z) (timedRow (X.framing z.1).1)
        (frameLabel (X.framing z.1)) c d)).IsBirthSlope (p : ℕ) := by
  obtain ⟨a, ha, e⟩ := h.exists_shrinkingForm_eq z
  have hb := IsBirthSplitting.birthStep_aligned
    (((isBirthSplitting_standard (X.framing z.1) (h.orth z.1)).smul_form ha).smul_form two_pos)
    j.succ_pos (frameLabel_labelIndex _ _) hd c
  rw [alignedRows_frameLabel] at hb
  rw [e]
  exact hb

/-- **Normalising data are line data of a star.** -/
theorem isLineData_normalising : IsLineData h.normalising :=
  h.isLineData_far h.isAxisShape_shrinking (fun s ↦ (h.le_farRate s).2.2.2.2)
    (fun _ he _ v ↦ timedRow_untimed _ he v)
    (fun z _ _ c _ _ hd ↦
      ⟨(h.birthStep_shrinking z c hd).1, (h.birthStep_shrinking z c hd).2.isAxisSlope⟩)
    fun z _ _ _ ↦ (h.birthStep_shrinking z 0 (h.cubic_pos z.1)).2

/-- **At every time of normalising the intervals reach the distance asked.** -/
theorem lineBound_le_normalising (e : Fin (j + 1)) (he : (e : ℕ) < j)
    (he' : j + 1 ≤ (e : ℕ) + ((p : ℕ) + 1)) (i : Fin (k e.castSucc + 1)) (z : P × I) (t : ℝ)
    (ht : t ∈ Icc (h.normalising.grid.lo e.castSucc i z) (h.normalising.grid.hi e.castSucc i z)) :
    lineBound h.normalising.framing h.normalising.rows h.normalising.form h.normalising.grid
      h.normalising.profile e z ≤ |t| :=
  h.lineBound_le_far h.isAxisShape_shrinking (fun s ↦ (h.le_farRate s).2.2.2.2) e he he' i z t ht

end IsLineData

end CobordismGeneral.Generation
