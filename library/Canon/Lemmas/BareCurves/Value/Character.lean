/-
Closed braids in the skein of the annulus, with power series as coefficients.
-/
import Canon.Lemmas.LowDimensionalTopology.OoguriVafa.HalfPowerSeries
import Canon.Lemmas.Homfly.TorusPlethysm.BraidCharacter
import Canon.Lemmas.Young.Covers

/-!
# Characters of closed braids

The closure of a braid on `k` strands is a combination of the closed idempotents `W μ`, `|μ| = k`.
Its coefficients are power series in `z = s - s⁻¹`, as the quantum integers are units there, and do
not depend on the framing variable.

## Main results

* `BareCurves.exists_character`: the coefficients.
-/

open Homfly LowDimensionalTopology.OoguriVafa HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram
open scoped PowerSeries

noncomputable section

namespace BareCurves

/-- The quantum integers are units of the power series. -/
theorem admissible_halfPowerSeries_sq : Admissible (halfPowerSeries ℚ * halfPowerSeries ℚ) := by
  have h : Units.map (PowerSeries.constantCoeff : ℚ⟦X⟧ →+* ℚ).toMonoidHom (halfPowerSeries ℚ) = 1 :=
    Units.ext (by simpa using (coeff_halfPowerSeries_pow ℚ 1).1)
  intro k
  rw [PowerSeries.isUnit_iff_constantCoeff, map_qnum, map_mul]
  exact h ▸ (mul_one (1 : ℚˣ)).symm ▸ admissible_one k

/-- **The closure of a braid** is a combination of closed idempotents, with power series in `z` as
coefficients that do not depend on the framing variable. -/
theorem exists_character (k : ℕ) : ∃ χ : Braid.BraidGroup k → YoungDiagram → ℚ⟦X⟧,
    ∀ (R : Type) [CommRing R] (σ : ℚ⟦X⟧ →+* R) (v s : Rˣ),
      s = Units.map σ.toMonoidHom (halfPowerSeries ℚ) →
      ∀ W : YoungDiagram → ClosedSkein Annulus.region 1 v ((s : R) - ((s⁻¹ : Rˣ) : R)),
        (∀ μ, Annulus.IsIdempotentClosure 1 v s μ (W μ)) → ∀ β,
          Annulus.braidClosure 1 v _ β =
            ∑ᶠ μ ∈ {μ : YoungDiagram | μ.card = k}, σ (χ β μ) • W μ := by
  classical
  let t := halfPowerSeries ℚ
  refine ⟨fun β μ => ∑ U : Std k with U.shape = μ,
    ((t ^ Multiplicative.toAdd (Braid.BraidGroup.exponentSum k β))⁻¹ : ℚ⟦X⟧ˣ) *
      seminormalRep admissible_halfPowerSeries_sq k (braidHom _ _ k β) U U, ?_⟩
  rintro R _ σ v s hs W hW β
  have he : Units.map (σ : ℚ⟦X⟧ →* R) (t * t) = s * s := (map_mul _ _ _).trans (by rw [hs]; rfl)
  have ht : Admissible (s * s) := he ▸ admissible_halfPowerSeries_sq.map σ
  have hc (e : ℤ) : ((s ^ e)⁻¹ : Rˣ) = σ ((t ^ e)⁻¹ : ℚ⟦X⟧ˣ) := by
    rw [hs, ← map_zpow, ← map_inv]
    rfl
  rw [Annulus.braidClosure_eq_sum ht hW, finsum_mem_eq_finite_toFinset_sum _
    (YoungDiagram.finite_setOf_card k), TorusPlethysm.seminormalRep_braidHom_map σ
    admissible_halfPowerSeries_sq he ht]
  simp only [map_sum, Finset.sum_smul]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := Std.shape)
    (t := (YoungDiagram.finite_setOf_card k).toFinset) fun U _ => by simpa using! U.card_shape]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun U hU => ?_
  rw [(Finset.mem_filter.1 hU).2, map_mul, inv_one, one_mul, hc]
  rfl

end BareCurves
