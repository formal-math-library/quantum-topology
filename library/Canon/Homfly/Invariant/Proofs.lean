/-
Existence and uniqueness of the HOMFLY polynomial: proof.
-/
import Canon.Homfly.Invariant.Statements
import Canon.Lemmas.Homfly.LinkInvariant
import Canon.Lemmas.LinkPoly.HomflyExistence

/-!
# Existence and uniqueness of the HOMFLY polynomial: proof
-/

namespace Homfly

open LaurentPolynomial in
/-- There is exactly one HOMFLY polynomial with values in `ℤ[a, a⁻¹, z, z⁻¹]`.

Route: for existence the source refers to the five groups of authors of [HOM] and to [PT], see
also Lickorish's book; this is the proof of Lickorish and Millett.  A function on oriented link
diagrams with the skein relation, the value `1` on the diagram of the unknot without crossings and
invariance under the Reidemeister moves is built by induction on the number of crossings, from
based and ordered diagrams: `LinkPoly.exists_isHomflyPT`, with
`δ = (a - a⁻¹) z⁻¹` for the value of a split unknotted component.  Reidemeister's theorem, which
that proof cites to pass from diagrams to links, is
`Diagram.PD.IsDiagramOfSphere.planarChain`, and the passage is
`Homfly.exists_isHomflyPolynomial_of_isHomflyPT`: the three links of a skein triple in a ball
have diagrams that differ at one crossing (`Knot.IsSkeinTriple.isLinkSkeinTriple`), and there
the relation of the function on diagrams applies (`Homfly.linkSkein_of_isHomflyPT`).
Uniqueness, an exercise in the source, is `Homfly.IsHomflyPolynomial.ext`, from
`Knot.skein_unique_ball_toSphere`: every link is reduced to trivial links by crossing changes
made in balls (`Knot.skein_induction_ball_toSphere`), the values on the trivial links follow
from the triple of a curl (`Knot.exists_isSkeinTriple_unlink_ball`), and `z` is not a zero
divisor.
Departures: the diagrams of the cited proof are planar-diagram codes placed on generic
projections, so its skein triples and Reidemeister moves are moves of codes; that the unit is
the variable `a` is not used, the proof holds for every unit of the ring. -/
theorem existsUnique_isHomflyPolynomial_proved :
    ∃! P, IsHomflyPolynomial
      (Units.mkOfMulEqOne (LaurentPolynomial.C (LaurentPolynomial.T 1))
        (LaurentPolynomial.C (LaurentPolynomial.T (-1)))
        (by rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
          map_one]) : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ)
      (LaurentPolynomial.T 1) P := by
  generalize (Units.mkOfMulEqOne (C (T 1)) (C (T (-1))) _ :
    (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) = a
  have hz : (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) * T (-1) = 1 := by
    rw [← T_add, add_neg_cancel, T_zero]
  obtain ⟨F, hF⟩ := LinkPoly.exists_isHomflyPT a (T 1)
    (((a : LaurentPolynomial (LaurentPolynomial ℤ)) -
      ((a⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
        LaurentPolynomial (LaurentPolynomial ℤ))) * T (-1))
    (by linear_combination ((a : LaurentPolynomial (LaurentPolynomial ℤ)) -
      ((a⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
        LaurentPolynomial (LaurentPolynomial ℤ))) * hz)
  obtain ⟨P, hP, -⟩ :=
    exists_isHomflyPolynomial_of_isHomflyPT (IsUnit.of_mul_eq_one _ hz).isRegular.left hF
  exact ⟨P, hP, fun P' hP' =>
    IsHomflyPolynomial.ext hP' hP⟩

end Homfly
