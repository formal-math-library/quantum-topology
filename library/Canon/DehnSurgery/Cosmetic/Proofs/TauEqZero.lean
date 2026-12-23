/-
A purely cosmetic pair forces τ = 0: proof.
-/
import Canon.DehnSurgery.Cosmetic.Proofs.FiniteSlopes
import Canon.DehnSurgery.Cosmetic.Proofs.SameSignTau
import Canon.DehnSurgery.Cosmetic.Proofs.TauValue
import Canon.DehnSurgery.Cosmetic.Statements

/-!
# A purely cosmetic pair forces τ = 0

The theorem of Ni and Wu on the concordance invariant of a knot with a purely cosmetic pair,
from the rational surgery formula.

## Main results

* `DehnSurgery.isTau_iff_eq_zero_of_purelyCosmetic_proved`
-/

noncomputable section

open scoped Manifold ContDiff

open FarFloer.Cosmetic

namespace DehnSurgery

/-- **Ni and Wu: a purely cosmetic pair forces `τ = 0`**, proved.

Route: one numerator by first homology or, in place of the theorem of Gordon and Luecke, hooks
that are lines (`FarFloer.Cosmetic.same_numerator_or_lineComplex`).  Slopes of one sign, which the
source excludes by a theorem of Wu: the hooks are lines and the knot Floer homology is that of
grading zero (`FarFloer.Cosmetic.isGridTau_zero_of_mul_pos`).  Slopes of opposite signs
(`FarFloer.Cosmetic.isGridTau_zero_of_mul_neg`): the rational surgery formula is
`KnotFloer.exists_bijective_rationalSurgery_proved`; `Δ''(1) = 0`, which the source gets from the
Casson–Walker and Casson–Gordon invariants, is the theorem of Boyer and Lines
(`FarFloer.Cosmetic.gamma_eq_zero`); and `V₀ = 0` and the value of `τ` are
`KnotFloer.PlusCone.tau_eq_zero_of_equiv`.  The comparison of grid diagrams with doubly
pointed diagrams makes it `τ` (`FarFloer.Cosmetic.isTau_iff_eq_zero_of_isGridTau_zero`).
Departing from the source, `V₀ = 0` comes from sums of relatively graded bottoms and Euler
characteristics and not from correction terms and Rustamov's formula, `τ ≥ 0` comes from the
negative surgery and not from the mirror image, and the invariant `ν` of the knot is not used. -/
theorem isTau_iff_eq_zero_of_purelyCosmetic_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (_hK : ¬ K.IsotopicB Knot.unknot.toSphere) (T : Knot.Tube K) (hT : T.IsZeroFramed)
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
    ∀ n : ℤ, KnotFloer.IsTau K n ↔ n = 0 := by
  obtain ⟨e, he⟩ := hhom
  refine isTau_iff_eq_zero_of_isGridTau_zero ?_
  rcases same_numerator_or_lineComplex hT hne hM hM' he with
    ⟨hp, hq, -, r, hr, hrq, -, hM''⟩ | ⟨G, C, hC | hC, h2, hline⟩
  · rcases lt_or_gt_of_ne (mul_ne_zero hq hr) with hqr | hqr
    · exact isGridTau_zero_of_mul_neg hT hp hqr hM hM'' he
    · exact isGridTau_zero_of_mul_pos hT hp hqr (Ne.symm hrq) hM hM'' he
  · exact isGridTau_zero_of_finrank_hatSpace_eq_one hC h2 hline
  · exact isGridTau_zero_of_reflected (isGridTau_zero_of_finrank_hatSpace_eq_one hC h2 hline)

end DehnSurgery

end
