/-
Lemmas only: the count of the curves in the standard tube for another test of frames.
-/
import Canon.Lemmas.BareCurves.Tube.Confined
import Canon.Lemmas.BareCurves.Tube.Count
import Canon.Lemmas.BareCurves.Tube.RingTests
import Canon.Lemmas.BareCurves.Value.TestChange

/-!
# The count of the standard tube for another test of frames

Another spin structure of the boundary of the tube changes the signs of the curves.  So it changes
the coefficients of the count by powers of a sign.

## Main result

* `BareCurves.IsTubeCount.of_isSpinTest`: the count for another test.
-/

open AlgebraicTopology Manifold Set SkeinCount
open Homfly hiding thickening
open scoped ContDiff LaurentSeries PowerSeries

namespace BareCurves

/-- **The count of the tube for another test of frames.** -/
theorem IsTubeCount.of_isSpinTest
    {closes₁ closes₂ : C(Circle, OrientedFrameBundle (thickeningOrientation tubeRegion)) → Prop}
    {Ψ : YoungDiagram → YoungDiagram → ℚ⸨X⸩} (hΨ : IsTubeCount closes₁ Ψ)
    (h₁ : IsSpinTest closes₁) (h₂ : IsSpinTest closes₂)
    {c : Fin 2 → C(Circle, OrientedFrameBundle (thickeningOrientation tubeRegion))}
    (hc : ∀ k z, ∃ r : ℝ, 0 < r ∧ (r < 3 / 4 ↔ k = 0) ∧
      shadow ((c k z).1.1 : EuclideanSpace ℝ (Fin 3)) = r * (z : ℂ)) {ε : ℤˣ}
    (hε : ε = 1 ↔ ((closes₁ (c 0) ↔ closes₂ (c 0)) ↔ (closes₁ (c 1) ↔ closes₂ (c 1)))) :
    IsTubeCount closes₂ fun μ ν => (((ε ^ μ.card : ℤˣ) : ℤ) : ℚ⸨X⸩) * Ψ μ ν := by
  intro k N
  obtain ⟨n₀, hn₀⟩ := hΨ k N
  refine ⟨n₀, fun n hn l a a' σ hl hσ V _ _ f y hy G hG => ?_⟩
  have hU (z) (hz : z ∈ tube) : z 0 ≠ 0 := tube_apply_zero_ne_zero ⟨z, hz⟩
  obtain ⟨K, hK, b, δ, hδ, hA⟩ := exists_isConfined_tube (l := fun _ => l) (c := fun _ => a)
    (c' := fun _ => a') contDiff_const (fun _ => hl) continuous_const continuous_const
    (σ := fun _ => σ) (fun _ => hσ) k n
  rw [Int.cast_natCast] at hA
  set s := ε ^ k
  have hJ := (isSmoothFamily_productStructure hU (l := fun _ => l) contDiff_const (fun _ => hl)
    (ρ := fun _ => 1) contDiff_const (fun _ _ => one_pos) 0).isAlmostComplexStructure
  have hy' : IsValue closes₁ _ n σ _ f ((s : ℤ) • y) :=
    hy.of_differBy hJ (isTamed_productStructure hU (ρ := 1) hl (fun _ => one_pos) hσ hJ)
      (isLagrangianEmbedding_tubeBrane hσ).2 hK hδ (hA 0 (by simp)) h₂ h₁
      fun u hu ⟨A, hA, hAu⟩ m γ hγ b hb δ hδ => prod_eq_pow_of_area_eq h₁ h₂ hc hε hσ hu
        (hA u hu hAu) hγ hb fun j => (hδ j).trans iff_comm
  obtain ⟨w, hw, hw', hw''⟩ := hn₀ n hn l a a' σ hl hσ V f _ hy' G hG
  refine ⟨((s : ℤ) : ℚ) • w, ?_, fun p hp => hw' p (Finsupp.support_smul hp),
    fun χ hχ μ ν hμ hν m hm => ?_⟩
  · rw [Finsupp.sum_smul_index (by simp)]
    simp only [mul_smul]
    rw [← Finsupp.smul_sum, ← hw, Int.cast_smul_eq_zsmul, smul_smul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_smul]
  · have h3 : pairCoeff χ (((s : ℤ) : ℚ) • w) μ ν = ((s : ℤ) : ℚ⸨X⸩) * pairCoeff χ w μ ν := by
      rw [pairCoeff, Finsupp.sum_smul_index (by simp), pairCoeff, Finsupp.mul_sum]
      refine Finsupp.sum_congr fun p _ => ?_
      rw [← mul_assoc]
      congr 1
      obtain h | h := Int.units_eq_one_or s <;> simp [h]
    beta_reduce
    rw [h3, hμ, ← mul_sub]
    have h4 := hw'' χ hχ μ ν hμ hν m hm
    change (((s : ℤ) : ℚ⸨X⸩) * _).coeff m = 0
    obtain h | h := Int.units_eq_one_or s
    · rw [h, Units.val_one, Int.cast_one, one_mul, h4]
    · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
        HahnSeries.coeff_neg, h4, neg_zero]

end BareCurves
