/-
Proof of the rationality of the Kontsevich integral.
-/
import Canon.Kontsevich.Normalized.Statements
import Canon.Lemmas.Kontsevich.Rationality.Final
import Canon.StrandChord.Associator.Proofs.TwistClassification

/-!
# Rationality of the Kontsevich integral: proof

Every link is isotopic to plats of a braid word whose Kontsevich integrals tend to the plat
closure of the word for the Knizhnik–Zamolodchikov associator. The plat closure does not depend
on the associator, there is a rational associator, and the plat closure for a rational
associator is rational. Hence the Kontsevich integral of a Morse link is rational, and with it
the final, the normalised and the final framed integrals
(`Kontsevich.isRational_of_isAssociator`).
-/

open scoped Manifold

namespace Kontsevich

/-- Rationality of the Kontsevich integral: the integral of the hump has rational coefficients,
and so have, for a Morse link in `ℝ³` with any number of components, the Kontsevich integral, the
final integral, the normalised integral and, for every framing, the final framed integral.

Route: the book states Theorem 10.4.1 without proof and sketches the argument in Section 10.4.5
as `Z(K) = Z_comb(K) = Z_{Φ_ℚ}(K)`; Le and Murakami draw their corollary from their Theorem 8 in
the same way. That argument is followed, with plats of braid words in the place of parenthesised
tangles. The results it cites are these.
(1) The theorem of Section 10.3.4, that the combinatorial integral for the
Knizhnik–Zamolodchikov associator is the Kontsevich integral, which the book derives from the
limit formula of Theorem 10.3.7, is `Kontsevich.Plat.tendsto_term`: as the scale `ε` of the
plats of a braid word tends to zero, every term of their Kontsevich integral tends to the term
of the plat closure `StrandChord.Plat.comb` of the word for that associator. The formula of
Theorem 10.3.7, with its regularising factors, is
`Kontsevich.Plat.asympEq_dilate_holBetween_hierFamily`: the holonomy of the braid between the
caps and the cups is asymptotically the braid group representation of the associator between
two regularising factors. Formula (10.3.8.1) for the associating tangles is
`Kontsevich.Plat.asympEq_slabHol_letter_slide_up` with
`Kontsevich.Plat.asympEq_slabHol_letter_slide_down`, the crossings are
`Kontsevich.Plat.asympEq_slabHol_letter_turn`, and the critical points are
`Kontsevich.Plat.mem_negligible_aboveCoeff_hier` with
`Kontsevich.Plat.mem_negligible_belowCoeff_hier`.
(2) The theorem of Le and Murakami quoted in Section 10.4.5, that the combinatorial integrals of
two associators coincide on links, is `StrandChord.Plat.comb_eq`. It rests on Theorem 8 of their
paper, that two associators differ by a twist (`StrandChord.exists_symmetric_twist`), on the
conjugation formula for the twisted braid group representation
(`StrandChord.left_braidRep_twist`), and on the disappearance of the conjugating elements under
caps and cups (`StrandChord.map_left_braidRep_eq_of_hasCap_of_hasCup`).
(3) Drinfeld's theorem, that there is an associator with rational coefficients, is
`StrandChord.exists_rational_associator_proved`; that the Knizhnik–Zamolodchikov associator is
an associator is `StrandChord.isAssociator_kzAssociator_proved`. The combinatorial integral for
a rational associator is rational: `StrandChord.Plat.isRational_comb`, from
`StrandChord.isRational_left_braidRep`.
(4) The invariance of the final integral under isotopy, which Chapter 8 of the book proves for
knots, is used for links: `Kontsevich.LinkInvariance.finalIntegral_eq_of_isotopic`.
The parts are put together in `Kontsevich.isRational_of_isAssociator`, through
`Kontsevich.isRational_of_pictures` and `Kontsevich.isRational_of_tendsto`.
Departures. (a) The sources define the combinatorial integral for parenthesised tangles cut into
elementary pieces. Here a link is first made a closed braid, by Alexander's theorem
(`Knot.Link.exists_isotopic_braided`, `Braid.IsBraided.exists_isClosure`), and the closed braid
is laid down as a plat, with all maxima above and all minima below a braid on twice as many
strands (`Kontsevich.Plat.exists_isotopicB_presents_parallel`,
`Kontsevich.Plat.isotopicB_of_presents_parallelDatum_wordDatum`, `Kontsevich.Plat.exists_plat`);
the combinatorial integral is the closure, by these caps and cups, of the braid group
representation of the associator. (b) The book proves Theorem 10.3.7 piece by piece, by the
multiplicativity of the integral of tangles. Here the whole plat is one family of Morse links,
in which the strands of the braid stand at the powers `ε ^ j` of the scale, and the limit of
each term of its integral is computed (`Kontsevich.Plat.tendsto_term_of_isMorseLike`,
`Kontsevich.Plat.tendsto_kappa_holBetween_comb`): the closing map of the plat removes the
regularising factors, and the contributions of the caps and of the cups tend to zero or are
killed by the one-term relation. (c) The sources compute the Kontsevich integral of the link
itself. Here the limit is taken degree by degree and tested against linear functionals, as the
space of chord diagrams carries no topology; the plats at all small scales are isotopic Morse
links with the same numbers of critical points, so by (4) they have one Kontsevich integral,
which is the limit (`Kontsevich.integral_eq_of_tendsto`,
`Kontsevich.exists_isotopicB_integral_eq_of_tendsto`), and a Morse link has the final integral
of its plats. (d) The final and the normalised integral divide by powers of the integral of the
hump, which is rational as well: the unknot is the plat of the braid word `σ₁ σ₀ σ₁⁻¹` on four
strands, with four critical points (`Kontsevich.Plat.exists_plat_unknot_four`), so the integral
of the hump is the limit for that word (`Kontsevich.integral_hump_eq_of_tendsto`); rationality
then passes to the two integrals by `Kontsevich.isRational_finalIntegral` and
`Kontsevich.isRational_normalizedIntegral`. (e) Le and Murakami construct the invariant of
framed links combinatorially from the associator. Here the final framed integral is built from
the Kontsevich integral, and their corollary, the last of the four statements, follows from the
others by `Kontsevich.isRational_finalFramedIntegral`. (f) A link without components has the
diagram without chords as its integral (`Kontsevich.isRational_integral_link_zero`). -/
theorem normalizedIntegral_isRational_proved {k : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (hL : L.IsMorse) :
    ((integral hump).IsRational ∧ (integral L).IsRational) ∧ (finalIntegral L).IsRational ∧
      normalizedIntegral L ∈ {x : ChordDiagram.Completed ℂ k | x.IsRational} ∧
      ∀ w : Fin k → ℤ, (finalFramedIntegral L w).IsRational := by
  obtain ⟨Ψ, hrat, hΨ, -⟩ := StrandChord.exists_rational_associator_proved
  have hKZ := StrandChord.isAssociator_kzAssociator_proved.1
  obtain ⟨hZ, hI, hI', hF⟩ := isRational_of_isAssociator hKZ ⟨Ψ, hrat, hΨ⟩ L hL
  refine ⟨⟨?_, hZ⟩, hI, hI', hF⟩
  rw [integral_hump_eq_comb hKZ]
  exact StrandChord.Plat.isRational_comb_of_exists hKZ ⟨Ψ, hrat, hΨ⟩ _ _

end Kontsevich
