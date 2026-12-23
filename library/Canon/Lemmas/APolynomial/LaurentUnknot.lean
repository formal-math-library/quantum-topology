/-
The Laurent A-polynomial of the unknot.
-/
import Canon.Lemmas.APolynomial.CyclicCharacters
import Canon.Lemmas.APolynomial.GreatCircle
import Canon.Lemmas.APolynomial.PeripheralLift

/-!
# The Laurent A-polynomial of the unknot

For a group `G` with an isomorphism `e` to the infinite cyclic group and an element `m` that `e`
sends to the generator:

* `APolynomial.peripheralLift_of_mulEquiv_int`: the lift of the restrictions of all characters to
  the pair `(m, 1)` is the line `λ = 1` without its point on the axis `μ = 0`;
* `APolynomial.isLaurentAPolynomial_of_mulEquiv_int`,
  `APolynomial.isComponentAPolynomial_of_mulEquiv_int`: the Laurent polynomial `λ - 1` is an
  A-polynomial of `(G, m, 1)`, and an A-polynomial of the only component.

For the great circle of the 3-sphere this gives `Knot.isLaurentAPolynomial_greatCircle` and
`Knot.isComponentAPolynomial_greatCircle`.
-/

open scoped Manifold LaurentPolynomial

namespace APolynomial

open MvPolynomial CharacterVariety

variable {G : Type*} [Group G]

/-- For a group with an isomorphism to the infinite cyclic group that sends `m` to the generator,
the lift of the restrictions of all characters to the pair `(m, 1)` is the line `λ = 1` without
its point on the axis `μ = 0`. -/
theorem peripheralLift_of_mulEquiv_int (e : G ≃* Multiplicative ℤ) {m : G}
    (hm : e m = Multiplicative.ofAdd 1) :
    peripheralLift m 1 (Set.univ : Set (characterSet G)) = {v | v 0 = 1 ∧ v 1 ≠ 0} :=
  setOf_forall_traceFunction_eq_of_mulEquiv_int e hm

/-- For a group with an isomorphism to the infinite cyclic group that sends `m` to the generator,
the Laurent polynomial `λ - 1` is an A-polynomial of the group with the pair `(m, 1)`. -/
theorem isLaurentAPolynomial_of_mulEquiv_int (e : G ≃* Multiplicative ℤ) {m : G}
    (hm : e m = Multiplicative.ofAdd 1) :
    IsLaurentAPolynomial m 1 (LaurentPolynomial.T 1 - 1) := by
  have h := isLaurentAPolynomial_toLaurent (m := m) (ℓ := (1 : G)) PlaneLocus.squarefree_X_sub_one
    (by rw [peripheralLift_of_mulEquiv_int e hm, ← purePart_zeroLocus_vanishingIdeal,
      PlaneLocus.purePart_one_puncturedLine])
  rwa [map_sub, toLaurent_X_zero, map_one] at h

/-- For a group with an isomorphism to the infinite cyclic group that sends `m` to the generator,
the Laurent polynomial `λ - 1` is an A-polynomial of the set of all characters, the only
irreducible component, with the pair `(m, 1)`. -/
theorem isComponentAPolynomial_of_mulEquiv_int (e : G ≃* Multiplicative ℤ) {m : G}
    (hm : e m = Multiplicative.ofAdd 1) :
    IsComponentAPolynomial m 1 Set.univ (LaurentPolynomial.T 1 - 1) := by
  have h := isComponentAPolynomial_toLaurent (m := m) (ℓ := (1 : G)) (C := Set.univ)
    (by rw [irreducibleComponents_of_mulEquiv_int e]; rfl)
    (exists_traceFunction_ne_of_mulEquiv_int e hm) PlaneLocus.squarefree_X_sub_one
    (by rw [peripheralLift_of_mulEquiv_int e hm, PlaneLocus.zeroLocus_vanishingIdeal_puncturedLine,
      PlaneLocus.zeroLocus_span_X_sub_one])
  rwa [map_sub, toLaurent_X_zero, map_one] at h

end APolynomial

namespace Knot

open Metric

/-- The Laurent polynomial `λ - 1` is an A-polynomial of the unknot, the great circle of the
3-sphere. -/
theorem isLaurentAPolynomial_greatCircle :
    IsLaurentAPolynomial SphereTube.greatCircle (LaurentPolynomial.T 1 - 1) := by
  refine ⟨_, _, _, SphereTube.isPeripheralPair_tube_zero, ?_⟩
  rw [SphereTube.parallelClass_tube_zero]
  exact APolynomial.isLaurentAPolynomial_of_mulEquiv_int (SphereTube.groupEquiv _)
    SphereTube.groupEquiv_meridianClass_tube_zero

/-- The Laurent polynomial `λ - 1` is an A-polynomial of the only irreducible component of the
character variety of the unknot, the set of all characters of the group of the great circle at
the base point of its untwisted tube. -/
theorem isComponentAPolynomial_greatCircle :
    IsComponentAPolynomial SphereTube.greatCircle
      (Set.univ : Set (CharacterVariety.characterSet
        (FundamentalGroup SphereTube.greatCircle.complement ((SphereTube.tube 0).basePoint 0))))
      (LaurentPolynomial.T 1 - 1) := by
  refine ⟨_, _, SphereTube.isPeripheralPair_tube_zero, ?_⟩
  rw [SphereTube.parallelClass_tube_zero]
  exact APolynomial.isComponentAPolynomial_of_mulEquiv_int (SphereTube.groupEquiv _)
    SphereTube.groupEquiv_meridianClass_tube_zero

end Knot
