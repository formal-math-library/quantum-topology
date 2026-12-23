import Canon.Aarhus.Proofs.ValueExistence
import Canon.LMO.Universal.Proofs
import Canon.Lemmas.Manifold3.AlgebraicallySplitFiltration
import Canon.Manifold3.FiniteType.Filtrations.Proofs.DegreeThreeYGraph
import Canon.Manifold3.FiniteType.Filtrations.Proofs.OddFiltration

/-!
# Universality of the Århus integral from its agreement with the LMO invariant

On integral homology spheres the order of the first homology is `1`, so the values of the Århus
integral are those of the LMO invariant, which is universal for the filtration by Y-graphs. The
step `d + 1` by algebraically split links contains the step `2 n + 1` by Y-graphs for
`n = d / 3`, so an invariant of degree `d` for the former has degree `2 n` for the latter.

## Main results

* `Aarhus.asFiltration_succ_ge_yFiltration`: the comparison of the two filtrations.
* `Aarhus.integral_universal_of`: universality, given the agreement with the LMO invariant.
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open Jacobi

/-- The step `d + 1` by algebraically split links contains the odd step `2 (d / 3) + 1` by
Y-graphs. -/
theorem asFiltration_succ_ge_yFiltration (d : ℕ) :
    Manifold3.yFiltration ℚ (2 * (d / 3) + 1) ≤ Manifold3.asFiltration ℚ (d + 1) := by
  rw [Manifold3.yFiltration_two_mul_add_one_eq_add_two (d / 3),
    show 2 * (d / 3) + 2 = 2 * (d / 3 + 1) from rfl,
    ← Manifold3.asFiltration_three_mul_eq_yFiltration_two_mul_proved (d / 3 + 1)]
  exact Manifold3.antitone_asFiltration ℚ (by omega)

/-- An integral homology sphere is a rational homology sphere with first homology of order
`1`. -/
theorem isRationalHomologySphere_and_firstHomologyOrder_eq_one
    {M : BordismB.ClosedOrientedManifold 3}
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) :
    Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier ∧
      Manifold3.firstHomologyOrder M.carrier = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hM
  exact ⟨⟨h1, h2, h3, h4, h5, Finite.of_subsingleton⟩, Nat.card_unique⟩

/-- **Universality of the Århus integral, given its agreement with the LMO invariant.**

Route: the universality of the LMO invariant for the filtration by Y-graphs
(`LMO.omegaSeries_universal_proved`) and the equality of the step `3 n` by split links with the
step `2 n` by Y-graphs, the odd steps of which are trivial. -/
theorem integral_universal_of
    (h : ∀ M : BordismB.ClosedOrientedManifold 3,
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
        ∀ z w : Space.Completed ℂ, IsValue M z → LMO.IsValue M w → ∀ n : ℕ,
          GradedCompletion.component _ n z =
            (Manifold3.firstHomologyOrder M.carrier : ℂ)⁻¹ ^ n •
              GradedCompletion.component _ n w) :
    (∀ M : BordismB.ClosedOrientedManifold 3,
      Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier → ∃ z, IsValue M z) ∧
    (∃ Z : (Manifold3.HomologySphereClass →₀ ℚ) →ₗ[ℚ] Space.Completed ℚ,
      ∀ (M : BordismB.ClosedOrientedManifold 3)
        (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) (z : Space.Completed ℂ),
        IsValue M z → Space.Completed.baseChange (algebraMap ℚ ℂ)
          (Z (Finsupp.single (Quot.mk _ ⟨M, hM⟩) 1)) = z) ∧
    ∀ Z : (Manifold3.HomologySphereClass →₀ ℚ) →ₗ[ℚ] Space.Completed ℚ,
      (∀ (M : BordismB.ClosedOrientedManifold 3)
        (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) (z : Space.Completed ℂ),
        IsValue M z → Space.Completed.baseChange (algebraMap ℚ ℂ)
          (Z (Finsupp.single (Quot.mk _ ⟨M, hM⟩) 1)) = z) →
      ∀ (d : ℕ) (v : (Manifold3.HomologySphereClass →₀ ℚ) →ₗ[ℚ] ℚ),
        Manifold3.IsFiniteTypeOfDegree (Manifold3.asFiltration ℚ) d v →
          ∃ φ : (Space.Completed ℚ ⧸
              GradedCompletion.degreeGE (Space.degreePart ℚ) (d / 3 + 1)) →ₗ[ℚ] ℚ,
            v = φ ∘ₗ (GradedCompletion.degreeGE (Space.degreePart ℚ) (d / 3 + 1)).mkQ ∘ₗ Z := by
  obtain ⟨hex, ⟨Z₀, hZ₀⟩, huniv⟩ := LMO.omegaSeries_universal_proved
  have hexA : ∀ M : BordismB.ClosedOrientedManifold 3,
      Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier → ∃ z, IsValue M z := fun M hM =>
    exists_isValue M (isRationalHomologySphere_and_firstHomologyOrder_eq_one hM).1
  have heq : ∀ (M : BordismB.ClosedOrientedManifold 3),
      Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier →
        ∀ z w, IsValue M z → LMO.IsValue M w → z = w := fun M hM z w hz hw => by
    obtain ⟨hr, h1⟩ := isRationalHomologySphere_and_firstHomologyOrder_eq_one hM
    refine GradedCompletion.ext fun n => ?_
    rw [h M hr z w hz hw n, h1, Nat.cast_one, inv_one, one_pow, one_smul]
  refine ⟨hexA, ⟨Z₀, fun M hM z hz => ?_⟩, fun Z hZ d v hv => ?_⟩
  · obtain ⟨w, hw⟩ := hex M hM
    rw [heq M hM z w hz hw]
    exact hZ₀ M hM w hw
  · have hZ' : ∀ (M : BordismB.ClosedOrientedManifold 3)
        (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) (w : Space.Completed ℂ),
        LMO.IsValue M w → Space.Completed.baseChange (algebraMap ℚ ℂ)
          (Z (Finsupp.single (Quot.mk _ ⟨M, hM⟩) 1)) = w := fun M hM w hw => by
      obtain ⟨z, hz⟩ := hexA M hM
      rw [← heq M hM z w hz hw]
      exact hZ M hM z hz
    have hn : 2 * (d / 3) / 2 + 1 = d / 3 + 1 := by omega
    have hu := (huniv Z hZ' (2 * (d / 3))).2
    rw [hn] at hu
    exact hu v ⟨Or.inr (Or.inr rfl), (asFiltration_succ_ge_yFiltration d).trans hv.2⟩

end Aarhus
