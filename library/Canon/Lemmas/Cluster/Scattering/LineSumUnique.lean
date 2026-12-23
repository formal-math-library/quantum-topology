/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Scattering.ClusterUnique
import Canon.Lemmas.Cluster.Scattering.ThetaProduct

/-!
# The sums over broken lines of two cluster diagrams of one seed

Two cluster diagrams of one seed have the same transports, so that at every general point they
have the same sums over broken lines.

## Main statement

* `Cluster.ScatteringDiagram.IsClusterDiagram.lineSeries_eq`.
-/

noncomputable section

namespace Cluster.ScatteringDiagram

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
  {k : Type*} [Field k] [CharZero k] {𝔇 𝔇' : ScatteringDiagram B k} {d : ι → ℕ+}

/-- Two cluster diagrams have the same series of sums over broken lines. -/
theorem IsClusterDiagram.lineSeries_eq (h : 𝔇.IsClusterDiagram d) (h' : 𝔇'.IsClusterDiagram d)
    (m : ι → ℤ) {Q : ι → ℝ} (hQ : IsGenericOn 0 Q) :
    (𝔇.rescale d).lineSeries 1 m Q = (𝔇'.rescale d).lineSeries 1 m Q := by
  classical
  have hB := h.skew
  have hF := h.isConsistentFamily_rescale hB
  have hF' := h'.isConsistentFamily_rescale hB
  ext ν
  refine sub_eq_zero.1 ((map_sub (MvPowerSeries.coeff ν) _ _).symm.trans ?_)
  refine coeff_eq_zero_of_isFarPoint (B := B) (r := m) (q := (1 : kˣ))
    (F := (𝔇.rescale d).wallFunctionAt)
    (fun x => (𝔇.rescale d).lineSeries 1 m x - (𝔇'.rescale d).lineSeries 1 m x)
    (fun a b ha hb => ?_) (fun μ => ?_) hQ ν
  · rw [lineSeries_pathTransport hB hF m ha hb, lineSeries_pathTransport hB hF' m ha hb,
      ← hF.pathTransport_congr hF' (fun n hn y hy j => h.coeff_rescale_eq h' hn hy j) ha hb]
    ext μ
    simp only [coeff_crossingComp, map_sub, sub_mul, Finset.sum_sub_distrib]
  · obtain ⟨z, hz, hfar⟩ := exists_isFarPoint (m + wallExponent B μ) μ
    refine ⟨z, hz, hfar, ?_⟩
    rw [map_sub, coeff_lineSeries, coeff_lineSeries, lineSum_of_isFarPoint hB hF hz hfar,
      lineSum_of_isFarPoint hB hF' hz hfar, sub_self]

end Cluster.ScatteringDiagram
