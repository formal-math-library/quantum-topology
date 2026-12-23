/-
Lemmas only: the value of links in space without negative powers of `z`.
-/
import Canon.Lemmas.BareCurves.Tube.Separation
import Canon.Lemmas.FurtherProofs.SkeinCount.Weights

/-!
# The value of links in space

Let `s - s⁻¹ = z`.  If the framing variable is a power of `s`, the value of a link in space is a
power series in `z`.

## Main result

* `BareCurves.exists_isSkeinValue_space`: the value of links in space.
-/

open LowDimensionalTopology.OoguriVafa Homfly SkeinCount

noncomputable section

namespace BareCurves

/-- **The value of links in space** for the framing variable `s ^ M`, where `s - s⁻¹ = z`: it has no
negative powers of `z`. -/
theorem exists_isSkeinValue_space (M : ℤ) : ∃ P : ClosedLink (Set.univ : Set ℂ) → Scalars,
    IsSkeinValue (fun _ => ()) (fun _ => rootVar ^ M) (↑rootVar - ↑rootVar⁻¹ : Scalars) P ∧
      P (ClosedLink.empty Set.univ) = 1 ∧ ∀ D, ∀ n < 0, (P D).coeff n = 0 := by
  let s := halfPowerSeries (LaurentPolynomial ℚ)
  let f := HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℚ)
  have hs (k : ℤ) : ((rootVar ^ k : Scalarsˣ) : Scalars) = f ((s ^ k : (PowerSeries _)ˣ)) := by
    rw [show rootVar = Units.map f.toMonoidHom s from rfl, ← map_zpow]
    rfl
  have hz := isUnit_rootVar_sub_inv
  have h := isSkeinValue_mk (Set.univ : Set ℂ) (rootVar ^ M)⁻¹ (↑rootVar - ↑rootVar⁻¹ : Scalars)
  rw [inv_inv] at h
  refine ⟨_, h.linearMap_comp (planeValue 1 _ hz), planeValue_empty 1 _ hz, fun D n hn => ?_⟩
  obtain ⟨c, ⟨p, rfl⟩, hc⟩ := exists_mem_mk_eq_smul_empty (x := 1) (v := (rootVar ^ M)⁻¹)
    (S := f.range) (δ := f (QuantumGroup.qInt s M)) (by simp) (by simp)
    ⟨_, by rw [← zpow_neg, hs]⟩ ⟨_, by rw [inv_inv, hs]⟩
    ⟨PowerSeries.X, by rw [rootVar_sub_inv, HahnSeries.ofPowerSeries_X]⟩ ⟨_, rfl⟩ hz (by
      rw [inv_inv, ← zpow_neg, hs, hs, ← map_sub, ← QuantumGroup.sub_inv_mul_qInt, map_mul,
        halfPowerSeries_sub_inv, HahnSeries.ofPowerSeries_X, rootVar_sub_inv]) D
  rw [hc, map_smul, planeValue_empty, smul_eq_mul, mul_one]
  exact (PowerSeries.coeff_coe p n).trans (if_pos hn)

end BareCurves
