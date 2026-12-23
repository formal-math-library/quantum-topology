import Canon.CobordismGeneral.Generation.Proofs.Data.BirthFraming
import Canon.CobordismGeneral.Generation.Proofs.Data.BirthSteps
import Canon.CobordismGeneral.Generation.Proofs.Forms.BirthData

/-!
# The data on an axis as data of births

When the time before the last is the coordinate of the axis, the jet on the axis with a second
derivative `c` is, for the conditions of the step of births and along the axis, that of its linear
data at `c = 0` with `c` along the time before the last and the third derivative as cubic
coefficient.  The moved labels vary continuously with framing and labels.

## Main results

* `CobordismGeneral.Generation.axisJet_birthStep_iff`, `axisJet_axisStep_iff`.
* `CobordismGeneral.Generation.continuous_alignLabel`: the moved labels.
-/

open Set Matrix Filter
open scoped Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

open CriticalData

variable {n j : ℕ} {f : Coord (n + 1) → ℝ} {p : Fin (n + 1)} {X : ℝ}
  {A : Coord (n + 1) →L[ℝ] Coord (n + 1)} {M L : Fin (n + 1) → Coord (n + 1)} {c : ℝ}

/-- **The data on an axis**, up to the last time of the slope. -/
theorem ofJet_axisJet (hn : 0 < n)
    (hA : ∀ y, A y (rowDir (Fin.last j)) = y p) :
    ofJet (axisJet f p X A M L c) =
      { ofJet (birthJet (axisJet f p X A M L 0).1 (lowerRows (axisJet f p X A M L 0)) L c
          (iteratedDeriv 3 (axisRestriction f p) X)) with
        slope := fun u ↦ A (frameMap M u) } := by
  have hax : ∀ u, birthAxis (lowerRows (axisJet f p X A M L 0)) u = frameMap M u p := fun u ↦ by
    rw [birthAxis_eq_rowDir _ j, lowerTimes_lowerRows hn]
    exact hA _
  simp only [ofJet, birthJet, CriticalData.mk.injEq]
  refine ⟨funext fun u ↦ funext fun w ↦ ?_, funext fun u ↦ ?_, rfl, rfl⟩
  · simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      smul_eq_mul, axisJet_hessian, hax]
    ring
  · simp only [_root_.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      axisJet_cubic, hax]
    ring

/-- **The conditions of the step of births** on the data of an axis. -/
theorem axisJet_birthStep_iff (hn : 0 < n) (hA : ∀ y, A y (rowDir (Fin.last j)) = y p) :
    ((ofJet (axisJet f p X A M L c)).IsAllowed (j + 1) ∧
        (ofJet (axisJet f p X A M L c)).IsBirthSlope j) ↔
      ((ofJet (birthJet (axisJet f p X A M L 0).1 (lowerRows (axisJet f p X A M L 0)) L c
          (iteratedDeriv 3 (axisRestriction f p) X))).IsAllowed (j + 1) ∧
        (ofJet (birthJet (axisJet f p X A M L 0).1 (lowerRows (axisJet f p X A M L 0)) L c
          (iteratedDeriv 3 (axisRestriction f p) X))).IsBirthSlope j) := by
  rw [ofJet_axisJet (j := j) hn hA]
  refine and_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine h.congr ?_ ?_ fun _ _ ↦ ?_ <;> rfl
  · refine h.congr ?_ ?_ fun _ _ ↦ ?_ <;> rfl
  · exact isBirthSlope_congr _ (fun u i ↦ by simp [birthJet, lowerRows, axisJet]) h
  · exact isBirthSlope_congr _ (fun u i ↦ by simp [birthJet, lowerRows, axisJet]) h

/-- **The conditions along the axis** on the data of an axis. -/
theorem axisJet_axisStep_iff (hn : 0 < n) (hA : ∀ y, A y (rowDir (Fin.last j)) = y p) :
    ((ofJet (axisJet f p X A M L c)).IsAllowed (j + 1) ∧
        (ofJet (axisJet f p X A M L c)).IsAxisSlope j) ↔
      ((ofJet (birthJet (axisJet f p X A M L 0).1 (lowerRows (axisJet f p X A M L 0)) L c
          (iteratedDeriv 3 (axisRestriction f p) X))).IsAllowed (j + 1) ∧
        (ofJet (birthJet (axisJet f p X A M L 0).1 (lowerRows (axisJet f p X A M L 0)) L c
          (iteratedDeriv 3 (axisRestriction f p) X))).IsAxisSlope j) := by
  rw [ofJet_axisJet (j := j) hn hA]
  refine and_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine h.congr ?_ ?_ fun _ _ ↦ ?_ <;> rfl
  · refine h.congr ?_ ?_ fun _ _ ↦ ?_ <;> rfl
  · exact isAxisSlope_congr _ (fun u i ↦ by simp [birthJet, lowerRows, axisJet]) h
  · exact isAxisSlope_congr _ (fun u i ↦ by simp [birthJet, lowerRows, axisJet]) h

variable {Z : Type*} [TopologicalSpace Z] {d k : ℕ}

/-- The timed rows of vectors moving continuously move continuously. -/
theorem continuous_timedRow_comp {R : Z → Fin k → Coord (d + 1)} (hR : Continuous R) :
    Continuous fun z ↦ timedRow (R z) :=
  continuous_clm_apply.2 fun u ↦ continuous_pi fun r ↦ by
    simp only [timedRow_apply]
    split_ifs
    · exact ((continuous_apply _).comp hR).dotProduct continuous_const
    · exact continuous_const

/-- The rows following a framing move continuously with framing and labels. -/
theorem continuous_alignedRows {N : ℕ} {B : Z → FramingSpace (j + 1) N}
    {ℓ : Z → Fin N → Coord N} (hB : Continuous B) (hℓ : Continuous ℓ) :
    Continuous fun z ↦ alignedRows (B z) (ℓ z) := by
  have hv : Continuous fun z ↦ (B z).1 := continuous_subtype_val.comp hB
  rcases isEmpty_or_nonempty Z with h | ⟨⟨z₀⟩⟩
  · exact continuous_of_const fun x ↦ isEmptyElim x
  refine Continuous.finSnoc (continuous_pi fun i ↦ ?_) ((continuous_apply _).comp hv)
  exact continuous_frameProjection hv (fun z ↦ (B z).2)
    ((continuous_apply (labelIndex (B z₀) i.castSucc : Fin N)).comp hℓ)

/-- The moved labels move continuously with framing and labels. -/
theorem continuous_alignLabel {N : ℕ} {B : Z → FramingSpace (j + 1) N}
    {ℓ : Z → Fin N → Coord N} (hB : Continuous B) (hℓ : Continuous ℓ) :
    Continuous fun z ↦ alignLabel (B z) (ℓ z) :=
  continuous_iff_continuousAt.2 fun z₀ ↦
    (hℓ.update (labelIndex (B z₀) (Fin.last j)) ((continuous_apply (Fin.last j)).comp
      (continuous_subtype_val.comp hB))).continuousAt

end CobordismGeneral.Generation
