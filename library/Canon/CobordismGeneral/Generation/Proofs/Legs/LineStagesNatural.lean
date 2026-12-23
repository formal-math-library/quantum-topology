import Canon.CobordismGeneral.Generation.Proofs.Legs.LineStagesEnds

/-!
# The stages of line data are natural in the parameters

The time of a birth, the rates and hence the five stages of pulled back line data are the pullbacks
of those of the line data.

## Main results

* `IsLineData.growing_comap`, `raising_comap`, `following_comap`, `straightening_comap`,
  `normalising_comap`: naturality.
-/

open Set Matrix Function Canon Canon.Bordism CobordismLow
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Generation

variable {P P' : Type} [TopologicalSpace P] [TopologicalSpace P'] {j m : ℕ}
  {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)}

/-- Stretched intervals pull back to intervals stretched by the pulled back rate. -/
theorem stretchGrid_comap {D : MovingGrid P k} {c : C(P × I, ℝ)} (hc : ∀ z, 1 ≤ c z)
    (φ : C(P', P)) {c' : C(P' × I, ℝ)} (hc' : ∀ z, 1 ≤ c' z)
    (e : ∀ z, c' z = c (φ z.1, z.2)) :
    stretchGrid ((D.comap φ).comap ContinuousMap.fst) hc' =
      (stretchGrid (D.comap ContinuousMap.fst) hc).comap (φ.prodMap (ContinuousMap.id I)) := by
  refine MovingGrid.ext_ends (funext₂ fun r i ↦ ContinuousMap.ext fun z ↦ ?_)
    (funext₂ fun r i ↦ ContinuousMap.ext fun z ↦ ?_) <;>
  · simp only [MovingGrid.comap, ContinuousMap.comp_apply, scaleGrid_lo, scaleGrid_hi, lowerScale]
    split_ifs <;> simp [e, Prod.map]

namespace IsLineData

variable {X : LineData P k m p} (h : IsLineData X) (φ : C(P', P))
  (h' : IsLineData (X.comap φ))

/-- The time of a birth is natural. -/
theorem birthTime_comap (s : P') : h'.birthTime s = h.birthTime (φ s) :=
  h.line.fold.eq_tiltPoint (s := φ s) (h'.line.fold.tiltPoint_spec s).1
    (h'.line.fold.tiltPoint_spec s).2

/-- The cubic coefficient is natural. -/
theorem cubic_comap (s : P') : h'.cubic s = h.cubic (φ s) := by
  change iteratedDeriv 3 (fun x ↦ X.profile (x, φ s)) (h'.birthTime s) = _
  rw [h.birthTime_comap φ h']
  rfl

/-- The scaled rows are natural. -/
theorem scaled_comap (s : P') : h'.scaled s = h.scaled (φ s) := by
  simp [scaled, h.cubic_comap φ h']
  rfl

/-- The first line is natural. -/
theorem raised_comap : h'.raised = h.raised.comap (φ.prodMap (ContinuousMap.id I)) :=
  LineData.ext (fun _ ↦ rfl)
    (fun z ↦ by
      change (1 - (z.2 : ℝ)) • X.rows (φ z.1) + (z.2 : ℝ) • h'.scaled z.1 = _
      rw [h.scaled_comap φ h']
      rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl

/-- The second line is natural. -/
theorem aligning_comap : h'.aligning = h.aligning.comap (φ.prodMap (ContinuousMap.id I)) :=
  LineData.ext (fun _ ↦ rfl)
    (fun z ↦ by
      change (1 - (z.2 : ℝ)) • h'.scaled z.1 + (z.2 : ℝ) • X.alignedData (φ z.1) = _
      rw [h.scaled_comap φ h']
      rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl

/-- The room is natural. -/
theorem room_comap (s : P') : h'.room s = h.room (φ s) := by
  simp only [room, h.raised_comap φ h', h.aligning_comap φ h']
  rfl

/-- The enlargement of the forms is natural. -/
theorem formRate_comap (s : P') : h'.formRate s = h.formRate (φ s) := by
  simp only [formRate, ContinuousMap.coe_mk, h.room_comap φ h']
  rfl

/-- The stretch that suffices is natural. -/
theorem reachRate_comap {T : Rows (P × I) (j + 1)} {H : Forms (P × I) (j + 1)}
    {L : C(P × I, Fin (j + 2) → Coord (j + 2))}
    (hs : ∀ z, IsAxisShape (X.framing z.1) (T z) (H z) (L z))
    {T' : Rows (P' × I) (j + 1)} {H' : Forms (P' × I) (j + 1)}
    {L' : C(P' × I, Fin (j + 2) → Coord (j + 2))}
    (hs' : ∀ z, IsAxisShape ((X.comap φ).framing z.1) (T' z) (H' z) (L' z))
    (hT : ∀ z, T' z = T (φ z.1, z.2)) (hH : ∀ z, H' z = H (φ z.1, z.2)) (s : P') :
    h'.reachRate T' H' L' hs' s = h.reachRate T H L hs (φ s) := by
  obtain rfl : T' = T.comp (φ.prodMap (ContinuousMap.id I)) := ContinuousMap.ext hT
  obtain rfl : H' = H.comp (φ.prodMap (ContinuousMap.id I)) := ContinuousMap.ext hH
  have hv : ∀ z : P' × I,
      valueExcess (lastTwoGrid ((X.comap φ).grid.comap ContinuousMap.fst))
          (fun x ↦ (X.comap φ).profile (x.1, x.2.1)) z =
        valueExcess (lastTwoGrid (X.grid.comap ContinuousMap.fst))
          (fun x ↦ X.profile (x.1, x.2.1)) (φ z.1, z.2) := fun z ↦
    valueExcess_comap (lastTwoGrid (X.grid.comap ContinuousMap.fst))
      (μ := fun x ↦ X.profile (x.1, x.2.1)) (φ.prodMap (ContinuousMap.id I))
      (ν := fun x ↦ (X.comap φ).profile (x.1, x.2.1)) (fun _ _ ↦ rfl) z
  simp only [reachRate, lineBound, hv]
  rfl

/-- Enlarged forms are natural. -/
theorem enlarged_comap {H : Forms (P × I) (j + 1)} {H' : Forms (P' × I) (j + 1)}
    (hH : ∀ z, H' z = H (φ z.1, z.2)) (z : P' × I) :
    h'.enlarged H' z = h.enlarged H (φ z.1, z.2) := by
  simp [h.formRate_comap φ h', hH]

/-- The shrinking forms are natural. -/
theorem shrinkingForm_comap (z : P' × I) :
    h'.shrinkingForm z = h.shrinkingForm (φ z.1, z.2) := by
  simp [shrinkingForm, h.formRate_comap φ h']
  rfl

/-- The stretch of the intervals is natural. -/
theorem farRate_comap (s : P') : h'.farRate s = h.farRate (φ s) := by
  simp only [farRate, ContinuousMap.add_apply, ContinuousMap.const_apply]
  rw [h.reachRate_comap φ h' h.isAxisShape_enlarged_raised h'.isAxisShape_enlarged_raised
      (fun z ↦ by rw [h.raised_comap φ h']; rfl)
      (h.enlarged_comap φ h' fun z ↦ by rw [h.raised_comap φ h']; rfl),
    h.reachRate_comap φ h' h.isAxisShape_enlarged_aligning h'.isAxisShape_enlarged_aligning
      (fun z ↦ by rw [h.aligning_comap φ h']; rfl)
      (h.enlarged_comap φ h' fun z ↦ by rw [h.aligning_comap φ h']; rfl),
    h.reachRate_comap φ h' h.isAxisShape_enlarged_standardising
      h'.isAxisShape_enlarged_standardising (fun _ ↦ rfl) (h.enlarged_comap φ h' fun _ ↦ rfl),
    h.reachRate_comap φ h' h.isAxisShape_shrinking h'.isAxisShape_shrinking (fun _ ↦ rfl)
      (h.shrinkingForm_comap φ h')]

/-- Far data are natural. -/
theorem far_comap {T : Rows (P × I) (j + 1)} {H : Forms (P × I) (j + 1)}
    {L : C(P × I, Fin (j + 2) → Coord (j + 2))} {T' : Rows (P' × I) (j + 1)}
    {H' : Forms (P' × I) (j + 1)} {L' : C(P' × I, Fin (j + 2) → Coord (j + 2))}
    (hT : ∀ z, T' z = T (φ z.1, z.2)) (hH : ∀ z, H' z = H (φ z.1, z.2))
    (hL : ∀ z, L' z = L (φ z.1, z.2)) :
    h'.far T' H' L' = (h.far T H L).comap (φ.prodMap (ContinuousMap.id I)) :=
  LineData.ext (fun _ ↦ rfl) hT hH hL
    (stretchGrid_comap h.one_le_farRate_comp φ h'.one_le_farRate_comp fun z ↦
      h.farRate_comap φ h' z.1)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl

/-- **Growing is natural.** -/
theorem growing_comap : h'.growing = h.growing.comap (φ.prodMap (ContinuousMap.id I)) :=
  LineData.ext (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun z ↦ by
      change (1 - (z.2 : ℝ)) • X.form (φ z.1) + (z.2 : ℝ) • h'.formRate z.1 • X.form (φ z.1) = _
      rw [h.formRate_comap φ h']
      rfl)
    (fun _ ↦ rfl)
    (stretchGrid_comap h.one_le_growingRate φ h'.one_le_growingRate fun z ↦ by
      simp [h.farRate_comap φ h'])
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl

/-- **Raising is natural.** -/
theorem raising_comap : h'.raising = h.raising.comap (φ.prodMap (ContinuousMap.id I)) :=
  h.far_comap φ h' (fun z ↦ by rw [h.raised_comap φ h']; rfl)
    (h.enlarged_comap φ h' fun z ↦ by rw [h.raised_comap φ h']; rfl)
    fun z ↦ by rw [h.raised_comap φ h']; rfl

/-- **Following is natural.** -/
theorem following_comap : h'.following = h.following.comap (φ.prodMap (ContinuousMap.id I)) :=
  h.far_comap φ h' (fun z ↦ by rw [h.aligning_comap φ h']; rfl)
    (h.enlarged_comap φ h' fun z ↦ by rw [h.aligning_comap φ h']; rfl)
    fun z ↦ by rw [h.aligning_comap φ h']; rfl

/-- **Straightening is natural.** -/
theorem straightening_comap :
    h'.straightening = h.straightening.comap (φ.prodMap (ContinuousMap.id I)) :=
  h.far_comap φ h' (fun _ ↦ rfl) (h.enlarged_comap φ h' fun _ ↦ rfl) fun _ ↦ rfl

/-- **Normalising is natural.** -/
theorem normalising_comap :
    h'.normalising = h.normalising.comap (φ.prodMap (ContinuousMap.id I)) :=
  h.far_comap φ h' (fun _ ↦ rfl) (h.shrinkingForm_comap φ h') fun _ ↦ rfl

end IsLineData

end CobordismGeneral.Generation
