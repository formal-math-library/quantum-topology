import Canon.AlgebraicTopology.CohomologyRing.Grading
import Canon.Braid.Arnold.Grading
import Canon.Braid.Pure
import Canon.GroupCohomology.TrivialCup
import Canon.RingTheory.GradedAlgebra.Isomorphism
import Canon.Topology.EilenbergMacLane
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.GradedAlgebra.RingHom
import Mathlib.RingTheory.TensorProduct.Free

/-!
# The cohomology of the configuration space of the plane and of the pure braid group

Arnold computed the integral cohomology ring of the space of `n` ordered distinct points of the
plane, an Eilenberg–MacLane space of the pure braid group.
-/

open AlgebraicTopology DirectSum

namespace Braid

/-- **Asphericity of the ordered configuration space of the plane** (Fadell–Neuwirth, Fox–Neuwirth).
For `n ≥ 1` the space `Conf_n(ℂ)` is a `K(P_n, 1)`, `P_n` the kernel of `B_n → S_n`, and so its
integral cohomology ring is isomorphic as a graded ring to that of the group `P_n` with trivial
coefficients `ℤ`.

Catalogue: qt-thm-w-asphericity-of-the-ordered-configuration-space-o
First proved or stated (we believe): Fadell, Neuwirth (1962), Configuration spaces [asphericity]; Artin (1925), Theorie der Zöpfe [fundamental group]; Fox, Neuwirth (1962), The braid groups [fundamental group]. -/
theorem configurationSpace_isEilenbergMacLane (n : ℕ) (hn : 1 ≤ n) :
    IsEilenbergMacLaneOneB (PureBraidGroup n) (TopCat.configurationSpace (Fin n) ℂ) ∧
      ∃ e : ∀ k : ℕ, singularCohomologyB ℤ (TopCat.configurationSpace (Fin n) ℂ) ℤ k ≃ₗ[ℤ]
          groupCohomology (Rep.trivial ℤ (PureBraidGroup n) ℤ) k,
        (∀ (p q : ℕ) (x : singularCohomologyB ℤ (TopCat.configurationSpace (Fin n) ℂ) ℤ p)
            (y : singularCohomologyB ℤ (TopCat.configurationSpace (Fin n) ℂ) ℤ q),
          e (p + q) (cupProductB (LinearMap.mul ℤ ℤ) x y) =
            groupCohomology.trivialCup p q (e p x) (e q y)) ∧
        ∀ (p : ℕ) (a : groupCohomology (Rep.trivial ℤ (PureBraidGroup n) ℤ) p),
          groupCohomology.trivialCup p 0 a (e 0 GradedMonoid.GOne.one) = a :=
  sorry

/-- **Arnold's presentation of the integral cohomology ring.** For `n ≥ 1` the classes satisfy
`ω_ij = ω_ji`.  Arnold's algebra `A_n` is graded by degree, and there is a homomorphism of graded
rings from it to the cohomology ring `H^*(Conf_n(ℂ); ℤ)` that sends `e_ij` to `ω_ij` and is an
isomorphism of graded rings.

Catalogue: qt-thm-w-arnold-s-presentation-of-the-integral-cohomology
First proved or stated (we believe): Arnold (1969), The cohomology ring of the colored braid group. -/
theorem arnoldAlgebra_equiv_cohomologyRing (n : ℕ) (hn : 1 ≤ n) :
    (∀ i j : Fin n, arnoldClass i j = arnoldClass j i) ∧
      DirectSum.IsInternal (ArnoldAlgebra.grading n) ∧
      ∃ Φ : GradedRingHom (ArnoldAlgebra.grading n)
          (singularCohomologyRing.grading ℤ (TopCat.configurationSpace (Fin n) ℂ)),
        (∀ i j : Fin n, i ≠ j → Φ (ArnoldAlgebra.gen i j) =
          DirectSum.of (fun d => singularCohomologyB ℤ (TopCat.configurationSpace (Fin n) ℂ) ℤ d) 1
            (arnoldClass i j)) ∧
        Φ.IsIsomorphism :=
  sorry

/-- **Torsion-freeness** (Arnold). For `n ≥ 1` every integral cohomology group of `Conf_n(ℂ)` is a
free `ℤ`-module; in particular it has no non-zero element of finite order.

Catalogue: qt-thm-w-torsion-freeness-of-the-integral-cohomology-of-c
First proved or stated (we believe): Arnold (1969), The cohomology ring of the colored braid group. -/
theorem free_cohomology_configurationSpace (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    Module.Free ℤ (singularCohomologyB ℤ (TopCat.configurationSpace (Fin n) ℂ) ℤ k) ∧
      ∀ x : singularCohomologyB ℤ (TopCat.configurationSpace (Fin n) ℂ) ℤ k, x ≠ 0 →
        ¬ IsOfFinAddOrder x :=
  sorry

open Polynomial in
/-- **The Poincaré polynomial** (Arnold). For `n ≥ 1` the rational cohomology groups of `Conf_n(ℂ)`
are finite-dimensional, and the dimension in degree `k` is the coefficient of `t^k` in
`(1 + t)(1 + 2t) ⋯ (1 + (n-1)t)`; equivalently it is the `k`-th elementary symmetric function of
`1, …, n-1`, and it vanishes for `k ≥ n`.  The same holds for the rational cohomology of the pure
braid group, the fundamental group of `Conf_n(ℂ)` at any base point.

Catalogue: qt-thm-w-poincare-polynomial-of-the-ordered-configuration
First proved or stated (we believe): Arnold (1969), The cohomology ring of the colored braid group. -/
theorem finrank_cohomology_configurationSpace (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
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
          (∏ i ∈ Finset.range (n - 1), (1 + C ((i : ℤ) + 1) * X)).coeff k :=
  sorry

end Braid
