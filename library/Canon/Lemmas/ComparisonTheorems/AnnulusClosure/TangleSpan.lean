/-
In the skein of the annulus the closures of braids span the closures of all oriented tangles.
-/
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.Braids
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.CircleRelations
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.Degree
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.RunsRound
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.Winding

/-!
# The two descriptions of the submodule `C^(n)`

Over the lower half plane a closure of an oriented `n`-tangle consists of `n` parallel arcs. Its
crossings lie over the upper half plane, so they can be switched and smoothed there until knots
remain that lie above one another and are isotopic to the closed braids of the words `σ₁ ⋯ σ_m`.
Products of these are closures of braids, and the winding number around the annulus shows that
braids on `n` strands suffice.

## Main results

* `ComparisonTheorems.AnnulusClosure.map_tangleClosureSpan_eq`: over any coefficients, in the skein in
  which a null-homotopic circle has a value.
* `ComparisonTheorems.AnnulusClosure.closureSpan_eq_tangleClosureSpan`: for invertible `z`, in the skein
  of the annulus itself.
-/

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

open Set Homfly.Annulus

/-- If a null-homotopic circle has the value `δ`, the closures of braids on `n` strands span the
same submodule as the closures of all oriented `n`-tangles. -/
theorem map_tangleClosureSpan_eq {R : Type*} [CommRing R] (x v : Rˣ) {z δ : R} (n : ℕ)
    (hδ : z * δ = ↑v⁻¹ - v) :
    (tangleClosureSpan x v z n).map (circleRelations x v z δ).mkQ =
      (closureSpan x v z n).map (circleRelations x v z δ).mkQ := by
  refine le_antisymm ?_ (Submodule.map_mono (closureSpan_le x v z n))
  rw [Submodule.map_le_iff_le_comap, Submodule.comap_map_mkQ, sup_comm, tangleClosureSpan,
    Submodule.span_le]
  rintro _ ⟨T, L, hL, rfl⟩
  obtain ⟨m, b, hb, hclass, hmem⟩ := exists_bands_mem (v⁻¹).isUnit
    (fun m => Algebra.subset_adjoin (mem_range_self m)) hL.runsRound
  exact mk_mem_closureSpan_sup hδ hL.hasWinding hb hclass hmem

/-- For invertible `z`, as in the skein theory of Aiston and Morton with `z = s - s⁻¹`, the closures
of braids on `n` strands span the same submodule of the skein of the annulus as the closures of all
oriented `n`-tangles. -/
theorem closureSpan_eq_tangleClosureSpan {R : Type*} [CommRing R] (x v z : Rˣ) (n : ℕ) :
    closureSpan x v (z : R) n = tangleClosureSpan x v (z : R) n := by
  have h := map_tangleClosureSpan_eq x v n
    (Units.mul_inv_cancel_left z (↑v⁻¹ - v : R))
  rw [circleRelations_eq_bot] at h
  exact Submodule.map_injective_of_injective (LinearMap.ker_eq_bot.1 (Submodule.ker_mkQ ⊥)) h.symm

end ComparisonTheorems.AnnulusClosure
