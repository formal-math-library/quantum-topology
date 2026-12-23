/-
Purely cosmetic slopes are opposite: proof.
-/
import Canon.DehnSurgery.Cosmetic.Proofs.OppositeSlopes
import Canon.DehnSurgery.Cosmetic.Statements

/-!
# Purely cosmetic slopes are opposite

The theorem of Ni and Wu on the slopes of a purely cosmetic pair, from the rational surgery
formula on one complex of the knot.

## Main results

* `DehnSurgery.slope_eq_neg_of_purelyCosmetic_proved`
-/

noncomputable section

open scoped Manifold ContDiff

open FarFloer.Cosmetic

namespace DehnSurgery

/-- **Ni and Wu: purely cosmetic slopes are opposite**, proved.

Route: finite slopes with one numerator by first homology and, in place of the theorem of Gordon and
Luecke, hook ranks (`FarFloer.Cosmetic.exists_same_numerator`); the rational surgery formula
(`KnotFloer.exists_bijective_rationalSurgery_proved`) on one complex
(`FarFloer.Cosmetic.exists_pairComplex`) and the theorem of Boyer and Lines
(`FarFloer.Cosmetic.gamma_eq_zero`), from Casson–Gordon invariants of surgeries
(`FarFloer.Cosmetic.dedekindSum_eq`) and Lescop's formula for the Casson–Walker invariant
(`FurtherProofs.RationalSurgery.IntegralGamma.gamma_sub_dedekindSum_eq`). Departing from the
source, equal signs, which Wu excludes, are excluded
(`FarFloer.Cosmetic.mul_neg_of_homeomorphPreserves`) by equal ranks of the hat groups and L-space
knots with vanishing second moment, for negative slopes on the mirror, such a knot being trivial
because a knot of positive genus has homology at a grading at least the genus
(`FarFloer.Cosmetic.isotopicB_unknot_of_finrank_hatSpace_eq_one`,
`FurtherProofs.RationalSurgery.GenusLevel.exists_le_nontrivial_gridHomology`); the vanishing of
`V₀` comes from sums of relatively graded bottoms and Euler characteristics
(`KnotFloer.PlusCone.vee_eq_zero_and_bottom_eq_of_equiv`) and not from correction terms and the
formula of Rustamov for the Casson–Walker invariant, and that of the number `ν` from `V₀` and a
symmetry and not from the invariant `τ` (`KnotFloer.HatCone.vHat_eq_zero_iff`). The ranks of Ozsváth
and Szabó (`KnotFloer.HatCone.eq_or_finrank_hatSpace_eq_one_of_opposite`) then give opposite
denominators (`FarFloer.Cosmetic.eq_neg_of_homeomorphPreserves`). -/
theorem slope_eq_neg_of_purelyCosmetic_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : ¬ K.IsotopicB Knot.unknot.toSphere) (T : Knot.Tube K) (hT : T.IsZeroFramed)
    (p q p' q' : ℤ) (hne : p * q' ≠ p' * q)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p)
      (fun _ => q) oM)
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
    [IsManifold (𝓡 3) ∞ M'] (oM' : Manifold.Orientation (𝓡 3) M')
    (hM' : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p')
      (fun _ => q') oM')
    (hhom : ∃ h : M ≃ₜ M', oM.HomeomorphPreserves oM' h) :
    q ≠ 0 ∧ q' ≠ 0 ∧ (p' : ℚ) / q' = -((p : ℚ) / q) := by
  obtain ⟨e, he⟩ := hhom
  obtain ⟨hp, hq, hq', r, hr, hrq, hval, hM''⟩ := exists_same_numerator hK hT hne hM hM' he
  refine ⟨hq, hq', ?_⟩
  rw [hval, eq_neg_of_homeomorphPreserves hK hT hp hq hr (Ne.symm hrq) hM hM'' he]
  push_cast
  rw [div_neg]

end DehnSurgery

end
