/-
An element of L²(ℝ^I) that is not even.
-/
import Canon.Analysis.UnitaryGroup.Schrodinger
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# A function that no reflection fixes

* `Schrodinger.exists_not_ae_eq_comp_neg`: for a nonempty `I` some element of `L²(ℝ^I)` is not
  almost everywhere equal to its composite with `a ↦ -a`.
-/

noncomputable section

open MeasureTheory

namespace Schrodinger

/-- Some element of `L²(ℝ^I)` is not even, for a nonempty `I`. -/
theorem exists_not_ae_eq_comp_neg {I : Type*} [Fintype I] [Nonempty I] :
    ∃ h : L2 I, ¬ (h : (I → ℝ) → ℂ) =ᵐ[volume] fun a => h (-a) := by
  set s : Set (I → ℝ) := Set.Icc (fun _ => 1) (fun _ => 2)
  have hs : volume s = 1 := by norm_num [s, Real.volume_Icc_pi]
  set h : L2 I :=
    indicatorConstLp 2 (measurableSet_Icc : MeasurableSet s) (hs ▸ ENNReal.one_ne_top) (1 : ℂ)
  refine ⟨h, fun e => ?_⟩
  have hc : (h : (I → ℝ) → ℂ) =ᵐ[volume] s.indicator fun _ => (1 : ℂ) := indicatorConstLp_coeFn
  have hcn : (fun a => h (-a)) =ᵐ[volume] fun a => s.indicator (fun _ => (1 : ℂ)) (-a) :=
    (volume_preserving_arrowCongr' (Equiv.refl I) (MeasurableEquiv.neg ℝ)
      (Measure.measurePreserving_neg volume)).quasiMeasurePreserving.ae_eq_comp hc
  have hnull : ∀ᵐ a ∂(volume : Measure (I → ℝ)), a ∉ s := by
    filter_upwards [hc.symm.trans (e.trans hcn)] with a ha hm
    rw [Set.indicator_of_mem hm, Set.indicator_of_notMem] at ha
    · exact one_ne_zero ha
    · intro hm'
      obtain ⟨p⟩ := ‹Nonempty I›
      have h1 := hm.1 p
      have h2 : 1 ≤ -a p := hm'.1 p
      linarith
  rw [ae_iff] at hnull
  simp [hs] at hnull

end Schrodinger

end
