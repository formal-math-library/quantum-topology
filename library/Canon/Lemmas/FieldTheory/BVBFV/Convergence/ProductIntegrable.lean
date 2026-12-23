/-
Local integrability of products of powers of independent linear functionals.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Products of powers of independent functionals

For as many independent linear functionals as the dimension and an exponent above minus one the
product of the powers of their absolute values is integrable on bounded sets for every Haar
measure.

* `BVBFV.integrableOn_prod_abs_rpow`: the integrability.
-/

open MeasureTheory Set Function
open scoped NNReal ENNReal

noncomputable section

namespace BVBFV

/-- A power of the absolute value above minus one is integrable on bounded intervals. -/
theorem integrableOn_abs_rpow {r : ℝ} (hr : -1 < r) (R : ℝ) :
    IntegrableOn (fun t : ℝ => |t| ^ r) (Icc (-R) R) := by
  rcases lt_or_ge R 0 with hR | hR
  · rw [Icc_eq_empty (by linarith)]
    exact integrableOn_empty
  have h1 : IntervalIntegrable (fun t : ℝ => |t| ^ r) volume 0 R := by
    refine (intervalIntegral.intervalIntegrable_rpow' hr).congr fun t ht => ?_
    rw [uIoc_of_le hR] at ht
    rw [abs_of_pos ht.1]
  have h2 : IntervalIntegrable (fun t : ℝ => |t| ^ r) volume (-R) 0 := by
    have := h1.symm.comp_sub_left 0
    simpa using this
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).1 (h2.trans h1)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

/-- The product of the powers of independent functionals, as many as the dimension, is integrable
on bounded sets for an exponent above minus one. -/
theorem integrableOn_prod_abs_rpow {ι : Type*} [Fintype ι] (f : ι → V →ₗ[ℝ] ℝ)
    (hf : Bijective (LinearMap.pi f)) {r : ℝ} (hr : -1 < r) {S : Set V}
    (hS : Bornology.IsBounded S) :
    IntegrableOn (fun v => ∏ i, |f i v| ^ r) S μ := by
  classical
  let L : V ≃L[ℝ] (ι → ℝ) := (LinearEquiv.ofBijective (LinearMap.pi f) hf).toContinuousLinearEquiv
  have hL : ∀ v i, L v i = f i v := fun v i => rfl
  obtain ⟨R, hR⟩ := (L.lipschitz.isBounded_image hS).subset_closedBall 0
  have hsub : S ⊆ L ⁻¹' univ.pi fun _ => Icc (-R) R := by
    intro v hv i _
    have h1 : ‖L v‖ ≤ R := by simpa using hR ⟨v, hv, rfl⟩
    exact abs_le.1 (((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm (L v) i)).trans h1)
  have : (μ.map L).IsAddHaarMeasure := L.isAddHaarMeasure_map μ
  have hbox : IntegrableOn (fun w : ι → ℝ => ∏ i, |w i| ^ r)
      (univ.pi fun _ => Icc (-R) R) (μ.map L) := by
    have hvol : IntegrableOn (fun w : ι → ℝ => ∏ i, |w i| ^ r)
        (univ.pi fun _ => Icc (-R) R) volume := by
      rw [IntegrableOn, volume_pi, Measure.restrict_pi_pi]
      exact Integrable.fintype_prod fun _ => integrableOn_abs_rpow hr R
    rw [Measure.isAddLeftInvariant_eq_smul (μ.map L) volume, IntegrableOn, Measure.restrict_smul]
    exact hvol.smul_measure_nnreal
  refine IntegrableOn.mono_set ?_ hsub
  have hemb : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  exact (hemb.integrableOn_map_iff.1 hbox).congr_fun (fun v _ => rfl)
    (hemb.measurable (MeasurableSet.univ_pi fun _ => measurableSet_Icc))

end BVBFV
