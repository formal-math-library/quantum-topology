/-
Odd and even Khovanov homology with coefficients in the field with two elements: proof.
-/
import Canon.Khovanov.Odd.ModTwo.Statements
import Canon.Lemmas.Khovanov.Odd.ModTwoComparison
import Canon.Lemmas.Khovanov.Odd.TypeAssignments

/-!
# Proof that odd and even Khovanov homology agree modulo two

Modulo two the exterior algebra on the circles is the algebra of the even theory, and signs and
arrows disappear from the differential.
-/

namespace OddKhovanov

/-- **Odd and even Khovanov homology coincide over `𝔽₂`**, proved.

Route: anticommuting signs exist (`OddKhovanov.exists_isAnticommuting`); in the basis of enhanced
states the odd differential over a ring with `2 = 0` has the matrix of Khovanov's differential
(`KhovanovOdd.repr_differential_chainBasis`), which identifies the homologies in every bidegree
(`KhovanovOdd.nonempty_homology_linearEquiv_of_two_eq_zero`).  Departure: the source states the
equality through the universal coefficient theorem; the complexes over `ZMod 2` are compared
directly. -/
theorem nonempty_homology_zmodTwo_linearEquiv_proved (D : Diagram.PD) (o : D.Orientation)
    (a : Arrows D) :
    (∃ ε, IsAnticommuting a ε) ∧
      ∀ ε, IsAnticommuting a ε → ∀ i j : ℤ,
        Nonempty (homology (ZMod 2) D o a ε i j ≃ₗ[ZMod 2]
          KhovanovB.homology (ZMod 2) D o i j) :=
  ⟨exists_isAnticommuting a, fun ε _ i j =>
    KhovanovOdd.nonempty_homology_linearEquiv_of_two_eq_zero (by decide) o a ε i j⟩

end OddKhovanov
