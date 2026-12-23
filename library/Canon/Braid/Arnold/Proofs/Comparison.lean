import Canon.Braid.Arnold.Statements
import Canon.Lemmas.Braid.Arnold.Aspherical
import Canon.Lemmas.ConfigurationSpace.PoincarePolynomial
import Canon.Lemmas.EilenbergMacLane.FundamentalGroup
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The configuration space of the plane and the pure braid group: proofs

The comparison of the cohomology of the ordered configurations with that of the pure braid group,
and the Poincaré polynomial of both.
-/

open AlgebraicTopology DirectSum

-- keeps the instance on `ℂ` that the statements are elaborated with
attribute [local instance 10] CommCStarAlgebra.toNormedCommRing

namespace Braid

/-- The ordered configurations of the plane are a `K(P_n, 1)` with the cohomology ring of `P_n`.

Route: the page quotes Fox and Neuwirth, who find the presentation of the group and the asphericity
by a cell decomposition.  Departure: no cells are used.  As in the later proof of Fadell and
Neuwirth, forgetting the last point lifts homotopies (`ConfigurationSpace.exists_transport`) and the
fibre, the punctured plane, has no higher homotopy (`PuncturedPlane.subsingleton_homotopyGroup`), so
neither have the configurations (`ConfigurationSpace.subsingleton_homotopyGroup`).  Artin's
presentation of the group of the unordered configurations comes from the half twists of the
punctured disc (`ConfigurationSpace.exists_hom_bijective_natTuple`), and the ordered ones have the
pure braid group, as forgetting the order is a covering with the permutations as deck group
(`ConfigurationSpace.exists_pure_hom_bijective_natTuple`).  The cohomology of an aspherical space is
identified with that of its fundamental group on cochains, by filling simplices and prisms
(`IsEilenbergMacLaneOneB.exists_cohomology_equiv`). -/
theorem configurationSpace_isEilenbergMacLane_proved (n : ℕ) (hn : 1 ≤ n) :
    IsEilenbergMacLaneOneB (PureBraidGroup n) (TopCat.configurationSpace (Fin n) ℂ) ∧
      ∃ e : ∀ k : ℕ, singularCohomologyB ℤ (TopCat.configurationSpace (Fin n) ℂ) ℤ k ≃ₗ[ℤ]
          groupCohomology (Rep.trivial ℤ (PureBraidGroup n) ℤ) k,
        (∀ (p q : ℕ) (x : singularCohomologyB ℤ (TopCat.configurationSpace (Fin n) ℂ) ℤ p)
            (y : singularCohomologyB ℤ (TopCat.configurationSpace (Fin n) ℂ) ℤ q),
          e (p + q) (cupProductB (LinearMap.mul ℤ ℤ) x y) =
            groupCohomology.trivialCup p q (e p x) (e q y)) ∧
        ∀ (p : ℕ) (a : groupCohomology (Rep.trivial ℤ (PureBraidGroup n) ℤ) p),
          groupCohomology.trivialCup p 0 a (e 0 GradedMonoid.GOne.one) = a := by
  have _ := hn
  have hX := isEilenbergMacLaneOneB_configurationSpace n
  exact ⟨hX, hX.exists_cohomology_equiv ℤ⟩

open Polynomial in
/-- The Poincaré polynomial of the ordered configurations of the plane and of their fundamental
group.

Route: Arnold's proof takes the fibration that forgets the last point, whose fibre is the plane less
the other points, and the degeneration of its spectral sequence, the monodromy being trivial.
Departure: no spectral sequence is used. The points of a configuration are disjoint sections of the
plane, and removing one section after the other shows that the cohomology of the configurations of
one point more is free on `1` and the classes of the differences with the last point
(`ConfigurationSpace.bijective_addPointDegree`). So the Betti numbers follow a recursion
(`ConfigurationSpace.finrank_cohomology`), whose solution is the product of the linear factors
(`ConfigurationSpace.finrank_cohomology_intCast`, `ConfigurationSpace.finrank_cohomology_esymm`).
The numbers are computed over `ℚ` directly rather than from the integral basis. The fundamental
group at any point has the same cohomology
(`IsEilenbergMacLaneOneB.nonempty_cohomology_equiv_fundamentalGroup`), as the space is aspherical,
the cited theorem of Fadell and Neuwirth (`isEilenbergMacLaneOneB_configurationSpace`). -/
theorem finrank_cohomology_configurationSpace_proved (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    Module.Finite ℚ (singularCohomologyB ℚ (TopCat.configurationSpace (Fin n) ℂ) ℚ k) ∧
      (Module.finrank ℚ (singularCohomologyB ℚ (TopCat.configurationSpace (Fin n) ℂ) ℚ k) : ℤ) =
        (∏ i ∈ Finset.range (n - 1), (1 + C ((i : ℤ) + 1) * X)).coeff k ∧
      (Module.finrank ℚ (singularCohomologyB ℚ (TopCat.configurationSpace (Fin n) ℂ) ℚ k)) =
        ∑ s ∈ (Finset.Icc 1 (n - 1)).powersetCard k, ∏ i ∈ s, i ∧
      (n ≤ k → Module.finrank ℚ
        (singularCohomologyB ℚ (TopCat.configurationSpace (Fin n) ℂ) ℚ k) = 0) ∧
      ∀ x : TopCat.configurationSpace (Fin n) ℂ,
        Module.Finite ℚ (groupCohomology
          (Rep.trivial ℚ (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) x) ℚ) k) ∧
        (Module.finrank ℚ (groupCohomology
          (Rep.trivial ℚ (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) x) ℚ) k) : ℤ) =
          (∏ i ∈ Finset.range (n - 1), (1 + C ((i : ℤ) + 1) * X)).coeff k := by
  have hfin : Module.Finite ℚ
      (singularCohomologyB ℚ (TopCat.configurationSpace (Fin n) ℂ) ℚ k) :=
    (ConfigurationSpace.free_finite_cohomology ℚ n k).2
  have hcoeff : (Module.finrank ℚ
      (singularCohomologyB ℚ (TopCat.configurationSpace (Fin n) ℂ) ℚ k) : ℤ) =
        (∏ i ∈ Finset.range (n - 1), (1 + C ((i : ℤ) + 1) * X)).coeff k :=
    ConfigurationSpace.finrank_cohomology_intCast ℚ n k
  refine ⟨hfin, hcoeff, ConfigurationSpace.finrank_cohomology_esymm ℚ n k,
    fun hk => ConfigurationSpace.finrank_cohomology_eq_zero ℚ n k hn hk, fun x => ?_⟩
  have hX := isEilenbergMacLaneOneB_configurationSpace n
  obtain ⟨E⟩ := hX.nonempty_cohomology_equiv_fundamentalGroup ℚ x k
  exact ⟨Module.Finite.equiv E, by rw [← E.finrank_eq]; exact hcoeff⟩

end Braid
