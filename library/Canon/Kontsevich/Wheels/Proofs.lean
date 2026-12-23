/-
Proof of the Wheels formula for the framed Kontsevich integral of the unknot.
-/
import Canon.Kontsevich.Wheels.Statements
import Canon.StrandChord.Associator.Proofs.KnizhnikZamolodchikov
import Canon.Lemmas.Jacobi.Wheeling.WheelsClosure
import Canon.Lemmas.Kontsevich.Rationality.Final
import Canon.Lemmas.Kontsevich.Wheels.Unknot
import Canon.Lemmas.Kontsevich.Wheels.ZigzagDeframe
import Canon.Lemmas.StrandChord.CoilIdentity
import Canon.Lemmas.StrandChord.PlatHump
import Canon.Lemmas.StrandChord.ZigzagUnit

/-!
# The Wheels formula: proof

The final framed Kontsevich integral of a Morse unknot with framing zero is the closure `ν` of the
inverse of the zigzag of the Knizhnik–Zamolodchikov associator, a series of chord diagrams on a
circle. The inverse zigzag of any associator satisfies the cabling identity
`ψ^(n) (ν # exp (Θ / 2n)) = ν # exp (n Θ / 2)` for all `n ≥ 1`, and a series on one strand with
constant term `1` that satisfies this identity closes to the symmetrization `χ(Ω)` of the wheels
element, by the Wheeling theorem.
-/

open scoped Manifold

-- The statement is elaborated without `TopCat.of.chartedSpace` in scope; with it the space
-- `ℝ³` gets its structure of a manifold over itself by another path.
attribute [local instance 2000] chartedSpaceSelf

namespace Kontsevich

open StrandChord CompletedChordAlgebra ChordDiagram

/-- **The Wheels formula**, proved. For a Morse knot `K` in `ℝ³` isotopic to the unknot, with
framing zero, the final framed Kontsevich integral, read as a series of closed Jacobi diagrams on
a circle, is the symmetrization `χ(Ω)` of the wheels element.

Route: the source is Section 5 of Bar-Natan, Le and Thurston (Theorem 3); the book proves its
Theorem 11.4.1 by the same argument in 11.4.3 and 11.4.4, where Lemma 11.4.3 is Lemma 5.3 of the
paper and formula (11.4.4.1) is its formula (14). The argument is followed on the side of Jacobi
diagrams; its knot theory is replaced by algebra of associators. The results it cites are these.
(1) The Wheeling theorem: `Jacobi.wheeling_of_isWheelMap`.
(2) Formula (14), `ψ^(n) (ν # exp (Θ / 2n)) = ν # exp (n Θ / 2)` for `n ≥ 1`, which the source
draws from the fact that the `n`-fold connected cable of the unknot is an unknot with a new
framing and from the connected cabling formula of its Theorem 1: it is
`StrandChord.closurePerm_pull_inverse_zigzag_mul_exp`, for the inverse `ν` of the zigzag of any
associator; see departure (b).
(3) Lemma 3.7, that `ψ^(n)` multiplies a diagram with `k` legs by `n ^ k`:
`Jacobi.cabling_symmetrizationAt`, with `Jacobi.ofChordSpace_closurePerm_pull` for the passage
from chord diagrams to Jacobi diagrams.
(4) Formula (12), `Δ Ω = Ω ⊗ Ω` up to link relations:
`Jacobi.TangleSpace.component_wheelsAt_mul_wheelsAt_sub_mem`; Lemma 5.1 in the form of formula
(13), the pseudo-linearity of `log Ω` after the boundary-connected projection:
`Jacobi.diffOp_of_component_wheelsElement_eq_zero`.
(5) Lemma 5.3, the bound on the number of legs: `Jacobi.wheelingMap_prod_mem_legSpan`; the
adjunction of Lemma 4.2, which its proof cites, is `Jacobi.legFree_diffOp_union`.
(6) Exercise 5.4, `χ⁻¹ (exp (Θ / 2)) = Ω ⊔ exp (⌢ / 2)`, by Lemma 6.3:
`Jacobi.diffOp_component_wheelsElement_strut_pow`, summed over the terms of `Ω` in
`Jacobi.wheelingMap_strut_pow`. The source leaves this computation as an exercise and finds the
part of `ν` with as many legs as its degree from the integral of the Hopf link instead (its
Section 4; 11.3.6 of the book); that way is not used here.
(7) The comparison of the two sides of (14) as polynomials in `n` and the evaluation at `n = 0`:
`Jacobi.eq_symmetrizationAt_component_wheelsElement_of_cabling`, and
`Jacobi.ofCompletedChordSpace_circleClosure_eq` for series of chord diagrams on one strand.
Departures. (a) The source takes for `ν` the value on the unknot of the framed Kontsevich
integral of Le and Murakami. Here the statement is about the final framed integral of a Morse
knot, which is first computed: it is the inverse of the integral of the hump, lifted by the
deframing section (`Kontsevich.finalFramedIntegral_eq_inverse_of_isotopic_unknot`); the integral
of the hump is the plat closure, for the Knizhnik–Zamolodchikov associator, of the braid word
`σ₁ σ₀ σ₁⁻¹` on four strands (`Kontsevich.integral_hump_eq_comb`, the limit
`Kontsevich.Plat.tendsto_term` on the plat of `Kontsevich.Plat.exists_plat_unknot_four`); this
plat closure is the class of the closure of the zigzag of the associator
(`StrandChord.Plat.comb_humpWord`); and the deframing section sends that class back to the
closure of the zigzag (`Kontsevich.toFramed_toReduced_circleClosure_zigzag`), because the
Knizhnik–Zamolodchikov series does not change when a multiple of a chord that commutes with
both of its arguments is added to both (`StrandChord.lift_component_phi_add_chord`). That the
Knizhnik–Zamolodchikov associator is an associator is
`StrandChord.isAssociator_kzAssociator_proved`. (b) No cable of a knot is formed. Formula (14) is
proved for every associator from its braid group representation: the closure of the image of the
braid `σ₀ σ₁ ⋯ σ_{m-1}` times `ν` cabled along all the `m + 1` strands is `ν # exp (m Θ / 2)`,
each crossing being a stabilisation (`StrandChord.BraidRep.closurePerm_component_braidRep_coil`);
the `(m + 1)`-st power of this braid is the full twist, whose image is the exponential of the sum
of all chords between distinct strands (`StrandChord.BraidRep.left_braidRep_coil_pow`); and an
element whose product with its images under the powers of the cyclic permutation of the strands
is the `(m + 1)`-st power of a central invariant element has the closure of that element along
the cycle (`StrandChord.closurePerm_component_mul_eq_of_prod_eq`). (c) The source evaluates the
two sides of (14), Laurent polynomials in `n`, at `n = 0`; here the two sides in degree `d`,
multiplied by `n ^ d`, are shown to be polynomials in `n` that agree at all positive integers
(`PolynomialModule.eq_of_forall_eval_natCast_succ_eq`), hence are equal, and their coefficients
of `n ^ d`, the terms without `n` of the two sides of (14), are compared. -/
theorem ofCompletedChordSpace_finalFramedIntegral_unknot_proved
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.IsMorse) (hO : K.IsotopicB Knot.unknot) :
    Jacobi.ofCompletedChordSpace ℂ (finalFramedIntegral K 0)
      = Jacobi.completedSymmetrization ℂ (Jacobi.wheelsElement ℂ) := by
  have hΦ : IsAssociator ℂ kzAssociator := isAssociator_kzAssociator_proved.1
  have hu : IsUnit (zigzag ℂ kzAssociator) := isUnit_zigzag hΦ
  have e : finalFramedIntegral K 0 = circleClosure ℂ (Ring.inverse (zigzag ℂ kzAssociator)) := by
    rw [finalFramedIntegral_eq_inverse_of_isotopic_unknot K hK hO, integral_hump_eq_comb hΦ]
    have hC := Plat.comb_humpWord hΦ
    rw [show Plat.humpWord = Plat.platWord [((0 : Fin (2 - 1)), true)] from rfl] at hC
    rw [hC, toFramed_toReduced_circleClosure_zigzag]
    have h1 : circleClosure ℂ (zigzag ℂ kzAssociator) *
        circleClosure ℂ (Ring.inverse (zigzag ℂ kzAssociator)) = 1 := by
      rw [← circleClosure_mul, Ring.mul_inverse_cancel _ hu, circleClosure_one]
    have hu' : IsUnit (circleClosure ℂ (zigzag ℂ kzAssociator)) := IsUnit.of_mul_eq_one _ h1
    calc Ring.inverse (circleClosure ℂ (zigzag ℂ kzAssociator))
        = Ring.inverse (circleClosure ℂ (zigzag ℂ kzAssociator)) *
            (circleClosure ℂ (zigzag ℂ kzAssociator) *
              circleClosure ℂ (Ring.inverse (zigzag ℂ kzAssociator))) := by rw [h1, mul_one]
      _ = circleClosure ℂ (Ring.inverse (zigzag ℂ kzAssociator)) := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ hu', one_mul]
  rw [e]
  exact Jacobi.ofCompletedChordSpace_circleClosure_eq ℂ _ (component_zero_inverse_zigzag hΦ)
    fun m d => closurePerm_pull_inverse_zigzag_mul_exp hΦ m d

end Kontsevich
