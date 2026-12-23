/-
Compact groups of units scale no Haar measure.
-/
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Compact groups of units scale no Haar measure

Multiplication by an element of a compact group of units of a locally compact ring keeps the Haar
measure of the ring.

## Main results

* `ComplementaryLemmas.Weil.distribHaarChar_eq_one_of_isCompact`
-/

open MeasureTheory
open scoped Pointwise Topology ENNReal NNReal

noncomputable section

namespace ComplementaryLemmas.Weil

variable {K : Type*} [Ring K] [TopologicalSpace K] [IsTopologicalRing K] [LocallyCompactSpace K]

/-- The factor by which an element of a compact group of units scales the Haar measure is at most
one. -/
theorem distribHaarChar_le_one_of_isCompact {C : Subgroup Kˣ} (hC : IsCompact (C : Set Kˣ)) {h : Kˣ}
    (hh : h ∈ C) : distribHaarChar K h ≤ 1 := by
  borelize K
  obtain ⟨S, hS, h0⟩ := exists_compact_mem_nhds (0 : K)
  let μ : Measure K := Measure.addHaar
  have hpos : μ S ≠ 0 := (Measure.measure_pos_of_mem_nhds μ h0).ne'
  have hfin : μ S ≠ ∞ := hS.measure_lt_top.ne
  have hCS : μ ((fun p : Kˣ × K => (p.1 : K) * p.2) '' ((C : Set Kˣ) ×ˢ S)) ≠ ∞ :=
    ((hC.prod hS).image (by fun_prop)).measure_lt_top.ne
  have hle (n : ℕ) : ((distribHaarChar K h ^ n : ℝ≥0) : ℝ≥0∞) * μ S ≤
      μ ((fun p : Kˣ × K => (p.1 : K) * p.2) '' ((C : Set Kˣ) ×ˢ S)) := by
    rw [← map_pow, distribHaarChar_mul]
    refine measure_mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(h ^ n, x), ⟨C.pow_mem hh n, hx⟩, rfl⟩
  by_contra! h1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    ((μ ((fun p : Kˣ × K => (p.1 : K) * p.2) '' ((C : Set Kˣ) ×ˢ S)) / μ S).toNNReal) h1
  refine (hle n).not_gt ?_
  rw [← ENNReal.div_lt_iff (.inl hpos) (.inl hfin)]
  rwa [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal (ENNReal.div_ne_top hCS hpos)] at hn

/-- **An element of a compact group of units keeps the Haar measure.** -/
theorem distribHaarChar_eq_one_of_isCompact {C : Subgroup Kˣ} (hC : IsCompact (C : Set Kˣ)) {h : Kˣ}
    (hh : h ∈ C) : distribHaarChar K h = 1 := by
  refine le_antisymm (distribHaarChar_le_one_of_isCompact hC hh) ?_
  have := distribHaarChar_le_one_of_isCompact hC (C.inv_mem hh)
  rw [map_inv] at this
  exact (inv_le_one₀ distribHaarChar_pos).1 this

end ComplementaryLemmas.Weil

end
