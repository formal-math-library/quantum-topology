/-
Proofs of the universality of the final Kontsevich integral.
-/
import Canon.Kontsevich.Universality.Statements
import Canon.Lemmas.Kontsevich.Universal
import Canon.Lemmas.Kontsevich.Invariance.Final

/-!
# Universality of the Kontsevich integral: proofs

The final Kontsevich integral takes the same value on isotopic Morse knots
(`Kontsevich.Invariance.finalIntegral_eq_of_isotopic`), and the Kontsevich integral of a Morse
knot converges (`Kontsevich.Invariance.isConvergent_of_isMorse`). With these two facts there is a
function of all knots that is the final integral on the Morse knots and whose term of degree `n`
is, for every `n`, a Vassiliev invariant of order at most `n` with the symbol that sends every
chord diagram to its class (`Kontsevich.exists_finalIntegral_isSymbol_of`). The two statements
follow from the existence of such a function by the theory of the symbol
(`Kontsevich.finalIntegral_universal_of`, `Kontsevich.exists_finalIntegral_degree_isSymbol_of`).
-/

open scoped Manifold

namespace Kontsevich

open ChordDiagram Knot

attribute [local instance 2000] chartedSpaceSelf

/-- The final Kontsevich integral is a knot invariant, the unframed weight systems of order `n`
applied to its term of degree `n` give Vassiliev invariants of order at most `n`, and these span
the Vassiliev invariants of knots.

Route: the sources state the theorem in prose; Chmutov, Duzhin and Mostovoy prove it in Sections
8.7.2 and 8.8 of their book. That the final integral depends only on the knot is deduced there from
the invariance of the integral among Morse knots (Theorem 8.6.1) and from formula (8.2.2.1) for the
insertion of a hump (Section 8.7): here `Kontsevich.Invariance.finalIntegral_eq_of_isotopic`, which
puts together `Kontsevich.Invariance.integral_eq_of_isMorse_family` for Theorem 8.6.1,
`Kontsevich.Invariance.exists_birth_factor_of` for formula (8.2.2.1),
`Kontsevich.Invariance.exists_generic_isotopy` and
`Kontsevich.Invariance.finalIntegral_eq_of_isotopic_of`. The convergence of the integral
(Proposition 8.5.1) is `Kontsevich.Invariance.isConvergent_of_isMorse`. Claim (1) is read off
formula (8.8.1.1) in the proof of Theorem 8.8.1, by which the final integral of a singular knot with
`n` double points is its chord diagram plus terms of higher degree: here
`Kontsevich.exists_finalIntegral_isSymbol_of`, which puts together
`Kontsevich.exists_isVassilievOfOrderLE_finalIntegral_of` for the terms of lower degree and
`Kontsevich.isSymbol_finalIntegral_of` for the term of degree `n`. Claim (2) is Proposition 8.8.3,
proved there by induction on the order from Theorem 8.8.1: here
`Vassiliev.mem_span_weightFunctional` and `Vassiliev.exists_isVassilievOfOrderLE_of_mem_span`; the
symbol of a Vassiliev invariant is a weight system (Vassiliev's half of Theorem 4.2.1) by
`Vassiliev.braidSymbol_mem_unframedWeightSystem`. All are put together in
`Kontsevich.finalIntegral_universal_of`. Departures. (1) The function of the statement is the final
integral of any Morse knot isotopic to the given knot, and zero if there is none. There is one for
every knot: this is the case without double points of
`Kontsevich.Invariance.exists_slabFrame_of_singularLink`, which the proof uses for the symbol of the
term of degree zero. (2) The source proves (8.8.1.1) for tangles, by a local computation at one
double point and the multiplicativity of the integral of tangles; here the positive resolutions of a
singular knot are taken to be Morse knots with one height function that differ in disjoint slabs,
one for each double point (`Kontsevich.Invariance.exists_slabFrame_of_singularLink`), and the
alternating sum of their integrals is computed in the lowest degree
(`Kontsevich.Invariance.SlabFrame.IsAdmissible.sum_integral_term`). (3) The source moves a knot into
general position without proof; here an isotopy between Morse knots is replaced by one with finitely
many births and deaths of pairs of critical points and finitely many coincidences of critical
levels. (4) The source proves Theorem 8.6.1 by cutting a Morse knot into tangles and formula
(8.2.2.1) by the multiplicativity of the integral of tangles; here the integral of a Morse knot is a
sum over the words of pairs of its monotone arcs
(`Kontsevich.Invariance.integral_term_eq_of_presents`), which is differentiated along a family of
Morse knots, and a birth of two critical points is compared with the insertion of a small zigzag
into a straight piece of the knot (`Kontsevich.Invariance.exists_birth_geometry`). (5) Proposition
8.8.3 gives a linear function on the completed space of chord diagrams; here the invariant is
written as a finite linear combination of the invariants of weight systems, as the statement asks.
-/
theorem finalIntegral_universal_proved :
    ∃ J : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → Completed ℂ 1,
      (∀ K, K.IsMorse → J K = finalIntegral K) ∧
      (∀ K K', K.IsotopicB K' → J K = J K') ∧
      (∀ (n : ℕ) (w : unframedWeightSystem ℂ n),
        Link.IsVassilievOfOrderLE n fun K => weightFunctional ℂ n w (J K n)) ∧
      ∀ u : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → ℂ,
        (∃ d, Link.IsVassilievOfOrderLE d u) ↔
          u ∈ Submodule.span ℂ {v | ∃ (n : ℕ) (w : unframedWeightSystem ℂ n),
            v = fun K => weightFunctional ℂ n w (J K n)} :=
  finalIntegral_universal_of fun _ _ hK hK' h => Invariance.finalIntegral_eq_of_isotopic hK hK' h

/-- The term of degree `n` of the final Kontsevich integral is a Vassiliev invariant of order at
most `n` whose symbol sends every chord diagram with `n` chords to its class, and an unframed
weight system `w` of order `n` applied to it gives an invariant with the symbol `w`, of order
exactly `n` if `w` is not zero.

Route: Chmutov, Duzhin and Mostovoy read claims (1) and (2) off the proof of their
Theorem 8.8.1 (Section 8.8.2): by formula (8.8.1.1) the final integral of a singular knot with
`n` double points is its chord diagram plus terms of higher degree. Here this is
`Kontsevich.exists_finalIntegral_isSymbol_of`, which puts together
`Kontsevich.exists_isVassilievOfOrderLE_finalIntegral_of` for the terms of lower degree and
`Kontsevich.isSymbol_finalIntegral_of` for the term of degree `n`. It rests on the invariance of
the final integral (Theorem 8.6.1 and Section 8.7 of the book), here
`Kontsevich.Invariance.finalIntegral_eq_of_isotopic`, which puts together
`Kontsevich.Invariance.integral_eq_of_isMorse_family`,
`Kontsevich.Invariance.exists_birth_factor_of`, `Kontsevich.Invariance.exists_generic_isotopy`
and `Kontsevich.Invariance.finalIntegral_eq_of_isotopic_of`, and on the convergence of the
integral (Proposition 8.5.1), here `Kontsevich.Invariance.isConvergent_of_isMorse`. Claim (3) is
Theorem 8.8.1 itself: the symbol of the composite is `Vassiliev.isSymbol_weightFunctional`, and
an invariant whose symbol of order `n` is not zero is not zero and not of lower order by
`Vassiliev.not_isVassilievOfOrderLE_of_isSymbol`. All are put together in
`Kontsevich.exists_finalIntegral_degree_isSymbol_of`. Departures. (1) The function of the
statement is the term of degree `n` of the final integral of any Morse knot isotopic to the
given knot, and zero if there is none. There is one for every knot: this is the case without
double points of `Kontsevich.Invariance.exists_slabFrame_of_singularLink`, which the proof
uses for the symbol when `n = 0`. (2) The source proves (8.8.1.1) for tangles, by a local
computation at one double point and the multiplicativity of the integral of tangles; here the
positive resolutions of a singular knot are taken to be Morse knots with one height function
that differ in disjoint slabs, one for each double point
(`Kontsevich.Invariance.exists_slabFrame_of_singularLink`), and the alternating sum of their
integrals is computed in the lowest degree
(`Kontsevich.Invariance.SlabFrame.IsAdmissible.sum_integral_term`). (3) The source moves a knot
into general position without proof; here an isotopy between Morse knots is replaced by one with
finitely many births and deaths of pairs of critical points and finitely many coincidences of
critical levels. (4) The source proves Theorem 8.6.1 by cutting a Morse knot into tangles and
formula (8.2.2.1) by the multiplicativity of the integral of tangles; here the integral of a
Morse knot is a sum over the words of pairs of its monotone arcs
(`Kontsevich.Invariance.integral_term_eq_of_presents`), which is differentiated along a family
of Morse knots, and a birth of two critical points is compared with the insertion of a small
zigzag into a straight piece of the knot (`Kontsevich.Invariance.exists_birth_geometry`). -/
theorem exists_finalIntegral_degree_isSymbol_proved (n : ℕ) :
    ∃ v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 →
        ReducedSpace.degree ℂ 1 n,
      (∀ K, K.IsMorse → v K = finalIntegral K n) ∧
      Link.IsVassilievOfOrderLE n v ∧
      Vassiliev.IsSymbol n v (unframedClass ℂ n) ∧
      ∀ w : unframedWeightSystem ℂ n,
        Link.IsVassilievOfOrderLE n (fun K => weightFunctional ℂ n w (v K)) ∧
        Vassiliev.IsSymbol n (fun K => weightFunctional ℂ n w (v K)) w.1 ∧
        (w ≠ 0 → (fun K => weightFunctional ℂ n w (v K)) ≠ 0 ∧
          ∀ m, m < n → ¬ Link.IsVassilievOfOrderLE m fun K => weightFunctional ℂ n w (v K)) :=
  exists_finalIntegral_degree_isSymbol_of
    (fun _ _ hK hK' h => Invariance.finalIntegral_eq_of_isotopic hK hK' h) n

end Kontsevich
