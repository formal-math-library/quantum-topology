/-
Proof of Kontsevich's theorem on the normalised Kontsevich integral.
-/
import Canon.Kontsevich.Normalized.Statements
import Canon.Lemmas.Kontsevich.Universal
import Canon.Lemmas.Kontsevich.Invariance.Final

/-!
# Kontsevich's theorem: proof

The Kontsevich integral separates the round unknot from the hump, which are isotopic. The final
integral takes the same value on isotopic Morse knots
(`Kontsevich.Invariance.finalIntegral_eq_of_isotopic`), and the normalised integral is the final
one times the integral of the hump. The term of degree `n` of the final integral is a Vassiliev
invariant of order at most `n` whose symbol sends every chord diagram with `n` chords to its
class; hence two Morse knots have the same final integral exactly when all Vassiliev invariants
agree on them (`Kontsevich.normalizedIntegral_invariant_and_eq_iff_vassiliev_of`).
-/

open scoped Manifold

namespace Kontsevich

attribute [local instance 2000] chartedSpaceSelf

/-- Kontsevich's theorem on the Kontsevich integral of Morse knots in `ℝ³`: the integral itself
is not an isotopy invariant; the final and the normalised integral take the same values on
isotopic Morse knots; and two Morse knots have the same final integral, or the same normalised
integral, exactly when all Vassiliev invariants agree on them.

Route: the source states the theorem without proof and attributes it to Kontsevich; the proof
followed is that of Chapter 8 of the book of Chmutov, Duzhin and Mostovoy. Part (1). The integral
of the round unknot is `1` (`Kontsevich.Invariance.integral_roundUnknot`), that of the hump is
not, by the computation of Section 8.3 (`Kontsevich.integral_ne_one_of_eq_hump`), and the two
knots are isotopic (`Kontsevich.Invariance.isotopic_roundUnknot_hump`). Part (2).
Proposition 8.5.1, the convergence of the integral, is
`Kontsevich.Invariance.isConvergent_of_isMorse`. Theorem 8.6.1, the invariance of the integral
in the class of Morse knots, is `Kontsevich.Invariance.integral_eq_of_isMorse_family`.
Formula (8.2.2.1) of Section 8.7 is `Kontsevich.Invariance.exists_birth_factor_of` with
`Kontsevich.Invariance.finalIntegral_eq_of_isotopic_of`; together with
`Kontsevich.Invariance.exists_generic_isotopy` they give
`Kontsevich.Invariance.finalIntegral_eq_of_isotopic`. The normalised integral of a Morse knot is
the integral of the hump times its final integral
(`Kontsevich.normalizedIntegral_eq_mul_finalIntegral`), and the integral of the hump is
invertible, so two Morse knots have the same normalised integral exactly when they have the same
final integral (`Kontsevich.normalizedIntegral_eq_iff`).
Part (3). Formula (8.8.1.1) of the proof of Theorem 8.8.1 is
`Kontsevich.exists_finalIntegral_isSymbol_of`: the term of degree `n` of the final integral is a
Vassiliev invariant of order at most `n` whose symbol sends every chord diagram to its class.
Proposition 8.8.3, that every Vassiliev invariant factors through the final integral, is
`Vassiliev.mem_span_weightFunctional`, which gives one implication
(`Vassiliev.apply_eq_of_apply_eq`); the other one is Section 8.8.2 with the fact that the linear
functionals on the space of chord diagrams of order `n` separate its points
(`Vassiliev.eq_of_forall_isVassilievOfOrderLE`). The three parts are put together in
`Kontsevich.normalizedIntegral_invariant_and_eq_iff_vassiliev_of`. Departures. (1) The source
proves (8.8.1.1) for tangles, by the multiplicativity of the integral of tangles and a local
computation at a double point; here the resolutions of a singular knot are taken to be Morse
knots with one height function that differ in disjoint slabs, and the alternating sum is treated
directly. (2) The source moves a knot into general position without proof; here an isotopy
between Morse knots is replaced by one with finitely many births and deaths of pairs of critical
points and finitely many coincidences of critical levels. (3) The source proves Theorem 8.6.1 by
cutting a Morse knot into tangles, by Stokes' theorem for horizontal deformations and by a
separate estimate for the movements of critical points; here the integral of a Morse knot is
written as a sum over the words of pairs of its monotone arcs
(`Kontsevich.Invariance.integral_term_eq_of_presents`), the integral cut off near the critical
levels is differentiated along a family of Morse knots
(`Kontsevich.Invariance.PictureFamily.IsRegularOn.hasDerivAt_term`, where the four-term relation
and Arnold's identity enter), the cut is removed by the estimates
`Kontsevich.Invariance.PictureFamily.IsMorseLikeOn.exists_rate` and
`Kontsevich.Invariance.PictureFamily.IsMorseLikeOn.exists_lam` (where the one-term relation
enters), and the finitely many times at which two critical values coincide are passed by
continuity (`Kontsevich.Invariance.PictureFamily.IsMorseLikeOn.continuousOn_term`). (4) The
source obtains formula (8.2.2.1) from the multiplicativity of the integral of tangles; here the
knot after a birth of two critical points is joined through Morse knots to a knot with a small
zigzag inserted into a straight piece (`Kontsevich.Invariance.exists_birth_geometry`), whose
integral is the integral of the knot without the zigzag times the series of the zigzag, by a
limit as the zigzag shrinks (`Kontsevich.Invariance.integral_eq_series_mul_of_isInsert`); there
are two series, for an ascending and a descending strand, and the normalisation by the hump
removes both. -/
theorem normalizedIntegral_invariant_and_eq_iff_vassiliev_proved :
    (∃ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsMorse ∧ K'.IsMorse ∧ K.IsotopicB K' ∧ integral K ≠ integral K') ∧
    (∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsMorse → K'.IsMorse → K.IsotopicB K' →
        finalIntegral K = finalIntegral K' ∧ normalizedIntegral K = normalizedIntegral K') ∧
    ∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsMorse → K'.IsMorse →
        (finalIntegral K = finalIntegral K' ↔
          ∀ (d : ℕ) (v : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → ℂ),
            Knot.Link.IsVassilievOfOrderLE d v → v K = v K') ∧
        (normalizedIntegral K = normalizedIntegral K' ↔
          ∀ (d : ℕ) (v : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → ℂ),
            Knot.Link.IsVassilievOfOrderLE d v → v K = v K') :=
  normalizedIntegral_invariant_and_eq_iff_vassiliev_of
    fun _ _ hK hK' h => Invariance.finalIntegral_eq_of_isotopic hK hK' h

end Kontsevich
