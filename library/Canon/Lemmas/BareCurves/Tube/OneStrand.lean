/-
The closed braids with at most one strand.
-/
import Canon.Lemmas.BareCurves.Tube.Separation

/-!
# The closed braids with at most one strand

## Main results

* `BareCurves.IsBraidCharacter.one_apply`: the closure of the trivial braid on at most one strand is
  a closed idempotent.
-/

open LowDimensionalTopology.OoguriVafa Homfly SkeinCount HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram
open scoped LaurentSeries PowerSeries

noncomputable section

namespace BareCurves

/-- There is one standard tableau with at most one cell. -/
private theorem eq_of_std {k : ℕ} (hk : k ≤ 1) (U V : Std k) : U = V := by
  have h (U : Std k) (j : Fin k) : U.box j = (0, 0) := by
    have h1 := U.isStdSeq.fst_le j
    have h2 := U.isStdSeq.snd_le j
    have hj := j.isLt
    exact Prod.ext (by simp only; omega) (by simp only; omega)
  exact Std.ext fun j => by rw [h, h]

/-- **The closure of the trivial braid on at most one strand** is the closed idempotent. -/
theorem IsBraidCharacter.one_apply {k : ℕ} {χ : Braid.BraidGroup k → YoungDiagram → ℚ⟦X⟧}
    (h : IsBraidCharacter k χ) {μ : YoungDiagram} (hμ : μ.card = k) (hk : k ≤ 1 := by omega) :
    χ 1 μ = 1 := by
  let ψ : ℚ⟦X⟧ →+* ℚ⸨X⸩ := HahnSeries.ofPowerSeries ℤ ℚ
  have hψ : Function.Injective ψ := HahnSeries.ofPowerSeries_injective
  let s := Units.map (ψ : ℚ⟦X⟧ →* ℚ⸨X⸩) (halfPowerSeries ℚ)
  obtain ⟨ht, -⟩ := admissible_and_injective_eval₂ (s := s) (transcendental_halfPowerSeries hψ)
  obtain ⟨g, m, A, -, hA⟩ := exists_linearMap_idempotentClosure (s := s) (v := (s ^ (k + 1))⁻¹)
    (S := ψ.range) (k := k) (transcendental_halfPowerSeries hψ) (inv_inv _) ⟨_, rfl⟩ ⟨_, rfl⟩
  choose W hW using Annulus.exists_isIdempotentClosure 1 (s ^ (k + 1))⁻¹ s ht
  obtain ⟨U, hU, -⟩ := exists_std_rowReading μ hμ
  have h1 (ν : YoungDiagram) (hν : ν.card = k) : ν = μ := by
    obtain ⟨V, hV, -⟩ := exists_std_rowReading ν hν
    rw [← hU, ← hV, eq_of_std hk V U]
  have h2 : ∑ᶠ ν ∈ {ν : YoungDiagram | ν.card = k}, ψ (χ 1 ν) • W ν =
      ∑ᶠ ν ∈ {ν : YoungDiagram | ν.card = k}, (1 : ℚ⸨X⸩) • W ν := by
    rw [← h ℚ⸨X⸩ ψ _ s rfl W hW 1, Annulus.braidClosure_eq_sum ht hW,
      Fintype.sum_eq_single U fun V hV => absurd (eq_of_std hk V U) hV, hU,
      (Set.ext fun ν => ⟨h1 ν, fun h => h.symm ▸ hμ⟩ : {ν : YoungDiagram | ν.card = k} = {μ}),
      finsum_mem_singleton]
    simp
  refine hψ ?_
  rw [← hA W hW (fun ν => ψ (χ 1 ν)) μ hμ, h2, hA W hW (fun _ => 1) μ hμ, map_one]

end BareCurves
