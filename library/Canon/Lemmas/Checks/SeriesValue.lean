import Canon.Lemmas.QuantumGroup.GTL.Tensor.RationalValue

/-!
# Matrix coefficients of rational series

The matrix coefficients of a rational function with values in a space of operators, given by its
expansion at infinity, are meromorphic in the whole plane and analytic off the poles.

## Main results

* `Checks.SeriesValue.analyticAt_map_value`, `Checks.SeriesValue.meromorphicAt_map_value`
-/

open Filter Topology QuantumGroup LinearRecurrence

namespace Checks.SeriesValue

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {c : ℕ → M}

/-- The matrix coefficients of a rational series are analytic off its poles. -/
theorem analyticAt_map_value (hc : ∃ g : Polynomial ℂ, g ≠ 0 ∧ IsGeneratingPoly g c) (L : M →ₗ[ℂ] ℂ)
    {z : ℂ} (hz : z ∉ RationalSeries.poles c) :
    AnalyticAt ℂ (fun z => L (RationalSeries.value c z)) z := by
  obtain ⟨P, K, h, hP⟩ := GTL.exists_isAdapted hc
  rw [← hP, Finset.mem_coe] at hz
  refine (GTL.analyticAt_value (h.map L) hz).congr ?_
  filter_upwards [P.finite_toSet.isClosed.isOpen_compl.mem_nhds hz] with w hw
  rw [h.value_eq hw, GTL.map_evalSeq]
  exact (h.map L).value_eq hw

/-- They are meromorphic. -/
theorem meromorphicAt_map_value (hc : ∃ g : Polynomial ℂ, g ≠ 0 ∧ IsGeneratingPoly g c)
    (L : M →ₗ[ℂ] ℂ) (z : ℂ) : MeromorphicAt (fun z => L (RationalSeries.value c z)) z := by
  obtain ⟨P, K, h, hP⟩ := GTL.exists_isAdapted hc
  refine (GTL.meromorphicAt_value (h.map L) z).congr ?_
  filter_upwards [nhdsNE_le_cofinite z (P.finite_toSet.compl_mem_cofinite)] with w hw
  rw [h.value_eq hw, GTL.map_evalSeq]
  exact (h.map L).value_eq hw

end Checks.SeriesValue
