import Canon.Aarhus.Proofs.Assembly.Theorems
import Canon.Aarhus.Proofs.ReducedClosure
import Canon.Aarhus.Proofs.UniversalUnique
import Canon.Aarhus.Statements

/-!
# The Århus integral: universality

Universality of the Århus integral for finite type invariants of integral homology spheres, after
Bar-Natan, Garoufalidis, Rozansky and Thurston.

## Main results

* `Aarhus.integral_universal_proved`
-/

open scoped Manifold
open Metric

namespace Aarhus

open Jacobi

/-- Universality of the Århus integral.

Route: as in the source, universality follows from that of the LMO invariant: the values agree on
integral homology spheres (`Aarhus.integral_eq_lmo_of`), the LMO invariant is universal for the
filtration by Y-graphs (`LMO.omegaSeries_universal_proved`), and the step `d + 1` by algebraically
split links contains the step `2 ⌊d / 3⌋ + 1` by Y-graphs
(`Aarhus.asFiltration_succ_ge_yFiltration`): the step `3 n` by such links is the step `2 n` by
Y-graphs (`Manifold3.asFiltration_three_mul_eq_yFiltration_two_mul_proved`), and the steps `2 n + 1`
and `2 n + 2` by Y-graphs are equal (`Manifold3.yFiltration_two_mul_add_one_eq_add_two`). The linear
form is unique because brackets of matched Y-graphs have any given leading terms
(`Aarhus.Universality.exists_sub_map_mem_degreeGE`).
Departure: Bar-Natan, Garoufalidis, Rozansky and Thurston count the legs of the integral itself
instead. -/
theorem integral_universal_proved :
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
        Manifold3.IsFiniteTypeOfDegree (Manifold3.asFiltration ℚ) d v ↔
          ∃! φ : (Space.Completed ℚ ⧸
              GradedCompletion.degreeGE (Space.degreePart ℚ) (d / 3 + 1)) →ₗ[ℚ] ℚ,
            v = φ ∘ₗ (GradedCompletion.degreeGE (Space.degreePart ℚ) (d / 3 + 1)).mkQ ∘ₗ Z :=
  have h := fun M hM => (integral_eq_lmo_of isReducedClosure_of_closesTo M hM).2.2
  ⟨(integral_universal_of h).1, (integral_universal_of h).2.1,
    fun Z hZ => Universality.isFiniteTypeOfDegree_iff_of h Z hZ⟩

end Aarhus
