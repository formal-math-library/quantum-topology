import Canon.CobordismGeneral.Generation.Proofs.Legs.LineStages
import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightStandard

/-!
# The ends of the stages of line data

Growing starts at the line data, each stage starts where the one before ends, and normalising ends
at standard data with intervals far enough for a straight birth.

## Main results

* `IsLineData.growing_start` and `raising_start`, `following_start`, `straightening_start`,
  `normalising_start`: the links.
* `IsLineData.normalising_finish`, `isStraightBirth_normalising`: the end.
-/

open Set Matrix Function Canon Canon.Bordism CobordismLow
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Generation

variable {P : Type} [TopologicalSpace P] {j m : ℕ} {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)}

/-- Line data with equal members are equal. -/
@[ext]
theorem LineData.ext {X Y : LineData P k m p} (hB : ∀ s, X.framing s = Y.framing s)
    (hT : ∀ s, X.rows s = Y.rows s) (hH : ∀ s, X.form s = Y.form s)
    (hL : ∀ s, X.label s = Y.label s) (hD : X.grid = Y.grid) (hμ : ∀ z, X.profile z = Y.profile z)
    (hl : ∀ s, X.left s = Y.left s) (hr : ∀ s, X.right s = Y.right s)
    (hc : X.colour = Y.colour) : X = Y := by
  obtain ⟨B, T, H, L, D, μ, l, r, c⟩ := X
  obtain ⟨B', T', H', L', D', μ', l', r', c'⟩ := Y
  obtain rfl : B = B' := ContinuousMap.ext hB
  obtain rfl : T = T' := ContinuousMap.ext hT
  obtain rfl : H = H' := ContinuousMap.ext hH
  obtain rfl : L = L' := ContinuousMap.ext hL
  obtain rfl : D = D' := hD
  obtain rfl : μ = μ' := funext hμ
  obtain rfl : l = l' := ContinuousMap.ext hl
  obtain rfl : r = r' := ContinuousMap.ext hr
  obtain rfl : c = c' := hc
  rfl

/-- Stretched intervals at a time are stretched by the rate there. -/
theorem stretchGrid_atTime {D : MovingGrid P k} {c : C(P × I, ℝ)} (hc : ∀ z, 1 ≤ c z) {t : I}
    {c' : C(P × I, ℝ)} (hc' : ∀ z, 1 ≤ c' z) {t' : I} (e : ∀ s, c (s, t) = c' (s, t')) :
    (stretchGrid (D.comap ContinuousMap.fst) hc).comap (atTime t) =
      (stretchGrid (D.comap ContinuousMap.fst) hc').comap (atTime t') := by
  refine MovingGrid.ext_ends (funext₂ fun r i ↦ ContinuousMap.ext fun s ↦ ?_)
    (funext₂ fun r i ↦ ContinuousMap.ext fun s ↦ ?_) <;>
  · simp only [MovingGrid.comap, ContinuousMap.comp_apply, atTime_apply, scaleGrid_lo, scaleGrid_hi,
      lowerScale]
    split_ifs <;> simp [e]

namespace IsLineData

variable {X : LineData P k m p} (h : IsLineData X)

/-- **Growing starts at the line data.** -/
theorem growing_start : h.growing.comap (atTime 0) = X := by
  refine LineData.ext (fun _ ↦ rfl) (fun _ ↦ rfl) (fun s ↦ ?_) (fun _ ↦ rfl) ?_ (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) rfl
  · refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
    simp [growing, LineData.comap, LineData.withData]
  · refine MovingGrid.ext_ends (funext₂ fun r i ↦ ContinuousMap.ext fun s ↦ ?_)
      (funext₂ fun r i ↦ ContinuousMap.ext fun s ↦ ?_) <;>
    · simp only [growing, LineData.comap, MovingGrid.comap, ContinuousMap.comp_apply, atTime_apply,
        scaleGrid_lo, scaleGrid_hi, lowerScale]
      split_ifs <;> simp

/-- **Raising starts where growing ends.** -/
theorem raising_start : h.raising.comap (atTime 0) = h.growing.comap (atTime 1) :=
  LineData.ext (fun _ ↦ rfl)
    (fun s ↦ by simp [raising, far, growing, raised, LineData.comap, LineData.withData])
    (fun s ↦ ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ by
      simp [raising, far, growing, raised, LineData.comap, LineData.withData])
    (fun _ ↦ rfl)
    (stretchGrid_atTime h.one_le_farRate_comp h.one_le_growingRate fun s ↦ by simp)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl

/-- **Following starts where raising ends.** -/
theorem following_start : h.following.comap (atTime 0) = h.raising.comap (atTime 1) :=
  LineData.ext (fun _ ↦ rfl)
    (fun s ↦ by simp [following, raising, far, raised, aligning, LineData.comap, LineData.withData])
    (fun _ ↦ rfl)
    (fun s ↦ by simp [following, raising, far, raised, aligning, LineData.comap, LineData.withData])
    (stretchGrid_atTime h.one_le_farRate_comp h.one_le_farRate_comp fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl

/-- **Straightening starts where following ends.** -/
theorem straightening_start : h.straightening.comap (atTime 0) = h.following.comap (atTime 1) :=
  LineData.ext (fun _ ↦ rfl)
    (fun s ↦ by simp [following, straightening, far, aligning, LineData.standardising,
      LineData.comap, LineData.withData])
    (fun s ↦ ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ by
      simp [following, straightening, far, aligning, LineData.standardising,
      LineData.comap, LineData.withData])
    (fun s ↦ by simp [following, straightening, far, aligning, LineData.standardising,
      LineData.comap, LineData.withData])
    (stretchGrid_atTime h.one_le_farRate_comp h.one_le_farRate_comp fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl

/-- **Normalising starts where straightening ends.** -/
theorem normalising_start : h.normalising.comap (atTime 0) = h.straightening.comap (atTime 1) :=
  LineData.ext (fun _ ↦ rfl)
    (fun s ↦ by simp [normalising, straightening, far, LineData.standardising, LineData.comap,
      LineData.withData])
    (fun s ↦ ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ by
      simp [normalising, straightening, far, shrinkingForm, LineData.standardising,
      LineData.comap, LineData.withData])
    (fun s ↦ by simp [normalising, straightening, far, LineData.standardising, LineData.comap,
      LineData.withData])
    (stretchGrid_atTime h.one_le_farRate_comp h.one_le_farRate_comp fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl

/-- **Normalising ends at standard data.** -/
theorem normalising_finish :
    (h.normalising.comap (atTime 1)).rows =
        timedRows (h.normalising.comap (atTime 1)).framing ∧
      (h.normalising.comap (atTime 1)).form =
        modelForm (h.normalising.comap (atTime 1)).framing (p : ℕ) ∧
      ∀ s, (h.normalising.comap (atTime 1)).label s =
        frameLabel ((h.normalising.comap (atTime 1)).framing s) :=
  ⟨rfl, ContinuousMap.ext fun s ↦ ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ by
    simp [normalising, far, shrinkingForm, LineData.comap, LineData.withData], fun _ ↦ rfl⟩

/-- **The end is a straight birth.** -/
theorem isStraightBirth_normalising :
    IsStraightBirth ((p : ℕ) + 1) (h.normalising.comap (atTime 1)).grid
      (h.normalising.comap (atTime 1)).profile (h.normalising.comap (atTime 1)).left
      (h.normalising.comap (atTime 1)).right := by
  obtain ⟨hT, hH, -⟩ := h.normalising_finish
  have hl := h.isLineData_normalising.comap (atTime (1 : I)) |>.line
  rw [hT, hH] at hl
  refine hl.isStraightBirth fun e he he' i s t ht ↦ ?_
  rw [← hT, ← hH]
  have hb := h.lineBound_le_normalising e he he' i (s, 1) t ht
  refine le_trans (le_of_eq ?_) hb
  have hv := valueExcess_comap (lastTwoGrid h.normalising.grid) (μ := h.normalising.profile)
    (atTime (1 : I)) (ν := (h.normalising.comap (atTime 1)).profile) (fun _ _ ↦ rfl) s
  simp only [lineBound, show lastTwoGrid (h.normalising.comap (atTime 1)).grid =
    (lastTwoGrid h.normalising.grid).comap (atTime 1) from rfl, hv]
  rfl

end IsLineData

end CobordismGeneral.Generation
