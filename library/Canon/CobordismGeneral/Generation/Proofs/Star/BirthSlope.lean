import Canon.CobordismGeneral.Generation.Proofs.Star.AxisData
import Canon.CobordismGeneral.Generation.Proofs.Star.Part
import Canon.CobordismGeneral.Generation.Proofs.Slopes.Steps

/-!
# The slopes at the births of a star

The points of a star with allowed data are in the middle of the step unless the fold has a
degenerate critical point, where they are births.  So the slope condition of the step asks
something only there, on the jet of the axis without second derivative.

## Main results

* `CobordismGeneral.Generation.BirthChart.hasCriticalPointsIn_birthStep_iff`: the slopes of the
  step are asked at the degenerate critical points of the fold.
-/

open CategoryTheory Simplicial Opposite Set Filter Function Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Opens (fieldBord value)
open CobordismGeneral.Sites (IsPatchOf coordinateFrame coordinateValue)
open scoped Topology ContDiff

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

namespace BirthChart

variable {j m : ℕ} {k : Fin (j + 2) → ℕ} {a : SimplexCategory} {p : Fin (j + 2)}
  {Q : CriticalData (j + 2) → Prop}
  {σ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a}

/-- **The slopes of the step** are those at the degenerate critical points of the fold, on the
data without second derivative. -/
theorem hasCriticalPointsIn_birthStep_iff (hQ : ∀ J, Q J → J.IsAllowed ((p : ℕ) + 1))
    (C : BirthChart p Q σ) :
    HasCriticalPointsIn
        (fun J : CriticalData (j + 1 + 1) ↦ J.IsAllowed ((p : ℕ) + 1) ∧ J.IsBirthSlope (p : ℕ)) σ ↔
      ∀ z ∈ axisSet C.dom (axisLine p), deriv (fun Y ↦ C.profile (Y, z.2)) z.1 = 0 →
        C.profileSecond z = 0 → (ofJet (C.axisData z 0)).IsBirthSlope p := by
  have hK := (isOpenCondition_birthStep (n := j + 1) (p : ℕ)).isKernelDetermined
  constructor
  · rintro h ⟨X, s⟩ hz hd h₂
    have hp : axisLine p (X, s) p = X := Pi.single_eq_same (M := fun _ : Fin (j + 2) ↦ ℝ) p X
    have h₀ := (C.isPatch.isCriticalIn_iff_axisJet C.smooth C.axis C.time_last hz
      (x := ⟨_, (C.isPatch.mem_inter hz).2⟩) rfl hK).1 (h _)
      (show axisLine p (X, s) = Pi.single p (axisLine p (X, s) p) by rw [hp]; rfl)
      (by simp only [hp]; exact hd)
    change (ofJet (axisJet _ p X _ _
      (coordinateValue σ C.map (axisLine p (X, s), s)).2 0)).IsBirthSlope (p : ℕ)
    have e₂ : deriv (deriv (axisRestriction (fun y ↦ C.func (y, s)) p)) X = 0 := h₂
    rw [C.isPatch.coordinateValue_eq hz]
    simpa only [hp, e₂] using h₀.2
  · intro h x
    obtain ⟨⟨u, s⟩, hq, hx⟩ := C.exists_eq x
    refine (C.isPatch.isCriticalIn_iff_axisJet C.smooth C.axis C.time_last hq hx hK).2
      fun hax hd ↦ ?_
    have hJ : (ofJet (axisJet (fun y ↦ C.func (y, s)) p (u p)
        ((ContinuousLinearMap.snd ℝ (Fin C.size → ℝ) (Fin (j + 2) → ℝ)).comp
          (fibreDeriv C.map (u, s))) (coordinateFrame σ C.map (u, s)) (value σ x).2
        (deriv (deriv (axisRestriction (fun y ↦ C.func (y, s)) p)) (u p)))).IsAllowed
          ((p : ℕ) + 1) := by
      refine hQ _ (C.form.data (u, s) hq hax x hx _ (fun i ↦ ?_) _ right_mem_uIcc)
      obtain rfl : x = ⟨_, (C.isPatch.mem_inter hq).2⟩ := Subtype.ext hx.symm
      exact C.isPatch.fibreDeriv_frame hq i
    refine ⟨hJ, ?_⟩
    have hf : ContDiff ℝ 2 fun y ↦ C.func (y, s) :=
      (C.contDiff_func s).of_le (WithTop.coe_le_coe.2 le_top)
    rcases eq_or_ne (deriv (deriv (axisRestriction (fun y ↦ C.func (y, s)) p)) (u p)) 0 with h₂ | h₂
    · have hz : (u p, s) ∈ axisSet C.dom (axisLine p) := by
        rw [mem_axisSet, axisLine, ← hax]
        exact hq
      have h₀ := h (u p, s) hz hd h₂
      have e : axisLine p (u p, s) = u := hax.symm
      obtain rfl : x = ⟨_, (C.isPatch.mem_inter hq).2⟩ := Subtype.ext hx.symm
      rw [h₂]
      simpa only [axisData, e, C.isPatch.coordinateValue_eq hq] using h₀
    · have hreg : (ofJet (axisJet (fun y ↦ C.func (y, s)) p (u p)
          ((ContinuousLinearMap.snd ℝ (Fin C.size → ℝ) (Fin (j + 2) → ℝ)).comp
            (fibreDeriv C.map (u, s))) (coordinateFrame σ C.map (u, s)) (value σ x).2
          (deriv (deriv (axisRestriction (fun y ↦ C.func (y, s)) p)) (u p)))).IsRegular :=
        isRegular_ofJet ⟨_, fun v w ↦ (axisJet_hessian v w).trans (Eq.trans (by
          rw [(hf.contDiffAt (x := Pi.single p (u p))).isSymmSndFDerivAt (by simp)
              (frameMap _ v) (frameMap _ w)]
          ring) (axisJet_hessian w v).symm)⟩
      exact isBirthSlope_of_isBeforeBirths hreg ((isBeforeBirths_axisJet_iff hf (C.axis s)
        (C.isPatch.linearIndependent_coordinateFrame hq) hJ).2 h₂)

end BirthChart

end CobordismGeneral.Generation
