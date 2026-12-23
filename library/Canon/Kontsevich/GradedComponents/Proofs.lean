/-
Proof that the graded components of the final Kontsevich integral are Vassiliev invariants.
-/
import Canon.Kontsevich.GradedComponents.Statements
import Canon.Lemmas.Kontsevich.GradedOrder
import Canon.Lemmas.Kontsevich.Invariance.Final
import Canon.Lemmas.Kontsevich.Invariance.BridgeMorse
import Canon.Lemmas.Kontsevich.KnotInvariant

/-!
# The graded components of the final Kontsevich integral are Vassiliev invariants: proof

The final Kontsevich integral is an isotopy invariant of Morse knots
(`Kontsevich.Invariance.finalIntegral_eq_of_isotopic`) and the Kontsevich integral of a Morse
knot converges (`Kontsevich.Invariance.isConvergent_of_isMorse`).  With these two facts the
alternating sum of the final integrals of the resolutions of a singular knot with more than `n`
double points has no term of degree `n`
(`Kontsevich.exists_isVassilievOfOrderLE_finalIntegral_of`).  The final integral of a knot that
is not a Morse knot is its value on the Morse knots isotopic to it
(`Kontsevich.finalIntegral_eq_of_isotopicB`), and every knot is isotopic to a Morse knot
(`Knot.Link.exists_isotopic_isMorse`).
-/

open scoped Manifold

namespace Kontsevich

attribute [local instance 2000] chartedSpaceSelf

/-- The component of degree `n` of the final Kontsevich integral of knots in `ℝ³` is a Vassiliev
invariant of order at most `n`.

Route: the source reads the claim off the proof of its Theorem 8.8.1, where a singular knot with
`n` double points is shown to have a final integral that starts in degree `n` (formula
(8.8.1.1)); this uses that the final integral `I` of Section 8.7.2 is an invariant of knots
(Theorem 8.6.1 and Section 8.7) and that the integral converges (Proposition 8.5.1). Formula
(8.8.1.1), in the form in which it is used, is `Kontsevich.sum_term_eq_zero_of_slabs` with
`Vassiliev.exists_horizontal_pushoff`, put together in
`Kontsevich.exists_isVassilievOfOrderLE_finalIntegral_of`. The resolution of the statement is
arbitrary; that the alternating sum vanishes for it as soon as it does for the push-offs is
`Vassiliev.sum_resolution_eq_zero_of_sum_resolution_eq_zero`. The lemma gives a function of all
knots that is the final integral on Morse knots and whose components are Vassiliev invariants;
it is the final integral on every knot, because both are isotopy invariants
(`Kontsevich.finalIntegral_eq_of_isotopicB`) and every knot is isotopic to a Morse knot
(`Knot.Link.exists_isotopic_isMorse`). Theorem 8.6.1 is
`Kontsevich.Invariance.integral_eq_of_isMorse_family`; Section 8.7 is
`Kontsevich.Invariance.exists_birth_factor_of` with
`Kontsevich.Invariance.finalIntegral_eq_of_isotopic_of`; together with
`Kontsevich.Invariance.exists_generic_isotopy` they give
`Kontsevich.Invariance.finalIntegral_eq_of_isotopic`. Proposition 8.5.1 is
`Kontsevich.Invariance.isConvergent_of_isMorse`. Departures. (1) The source proves (8.8.1.1)
for tangles, by the multiplicativity of the integral of tangles and a local computation at a
double point; here the resolutions of a singular knot are taken to be Morse knots with one
height function that differ in disjoint slabs, and the alternating sum is treated directly.
(2) The source moves a knot into general position without proof; here an isotopy between Morse
knots is replaced by one with finitely many births and deaths of pairs of critical points and
finitely many coincidences of critical levels. (3) The source proves Theorem 8.6.1 by cutting a
Morse knot into tangles, by Stokes' theorem for horizontal deformations and by a separate estimate
for the movements of critical points; here the integral of a Morse knot is written as a sum over the
words of pairs of its monotone arcs (`Kontsevich.Invariance.integral_term_eq_of_presents`), the
integral cut off near the critical levels is differentiated along a family of Morse knots
(`Kontsevich.Invariance.PictureFamily.IsRegularOn.hasDerivAt_term`, where the four-term relation and
Arnold's identity enter), the cut is removed by the estimates
`Kontsevich.Invariance.PictureFamily.IsMorseLikeOn.exists_rate` and
`Kontsevich.Invariance.PictureFamily.IsMorseLikeOn.exists_lam` (where the one-term relation enters),
and the finitely many times at which two critical values coincide are passed by continuity
(`Kontsevich.Invariance.PictureFamily.IsMorseLikeOn.continuousOn_term`). (4) The source obtains
formula (8.2.2.1) from the multiplicativity of the integral of tangles; here the knot after a birth
of two critical points is joined through Morse knots to a knot with a small zigzag inserted into a
straight piece (`Kontsevich.Invariance.exists_birth_geometry`), whose integral is the integral of
the knot without the zigzag times the series of the zigzag, by a limit as the zigzag shrinks
(`Kontsevich.Invariance.integral_eq_series_mul_of_isInsert`); there are two series, for an ascending
and a descending strand, and the normalisation by the hump removes both
(`Kontsevich.Invariance.finalIntegral_eq_of_isotopic_of`). -/
theorem isVassilievOfOrderLE_finalIntegral_proved (n : ℕ) :
    Knot.Link.IsVassilievOfOrderLE n
      ((fun x => x n : ChordDiagram.Completed ℂ 1 → ChordDiagram.ReducedSpace.degree ℂ 1 n) ∘
        (finalIntegral :
          Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 →
            ChordDiagram.Completed ℂ 1)) := by
  obtain ⟨I, hM, hV⟩ := exists_isVassilievOfOrderLE_finalIntegral_of
    (fun _ _ hK hK' h => Invariance.finalIntegral_eq_of_isotopic hK hK' h)
    (fun _ hK => Invariance.isConvergent_of_isMorse hK)
  have hI : I = finalIntegral := by
    funext K
    obtain ⟨K', h, hK'⟩ := K.exists_isotopic_isMorse
    have h1 : I K = I K' := funext fun m => (hV m).1 K K' h
    rw [h1, hM K' hK', finalIntegral_eq_of_isotopicB h]
  rw [← hI]
  exact hV n

end Kontsevich
