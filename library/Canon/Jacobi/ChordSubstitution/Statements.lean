/-
The configuration space invariant as a substitution in the Kontsevich integral: statements.
-/
import Canon.Jacobi.ChordSubstitution
import Canon.Jacobi.ChordSubstitution.Coefficients
import Canon.Jacobi.EdgeSubstitution
import Canon.Jacobi.KnotCorrectedSeries
import Canon.Jacobi.OneTermPart
import Canon.Jacobi.TwoLegged.HigherPart
import Canon.Kontsevich.Framed

/-!
# Comparison of the configuration space invariant with the Kontsevich integral

* `Jacobi.anomalyCorrectedSeries_eq_chordSubstitution`: the corrected series of a knot is the
  image of its Kontsevich integral under the substitution of twice the anomaly for chords.
* `Jacobi.exists_chordSubstitution_anomalyCorrectedSeries`: the corrected series is the
  automorphism `ψ(2α) = χ ∘ Ψ ∘ χ⁻¹` applied to the Kontsevich integral, with real coefficients
  and before the one-term relation.

The first has the map that puts a series in the place of each chord, the second Lescop's map, which
puts it into the edges of open diagrams.  For a series of connected diagrams with two legs they are
one map, by `Jacobi.isLescopAutomorphism_iff`.
-/

open scoped Manifold

open StatementNotions

namespace Jacobi

/-- **Poirier's comparison**, in the series `Â` of Jacobi diagrams on the circle modulo the one-term
relation.  For every series `β` of connected diagrams with two legs, `β'` its part of degree at
least two and `s` the strut, `ψ(β)` is the map that the substitution of `s + β'` for chords gives
on `Â`, where the chord is zero and `β` is `β'`: the classes of a deframed series of chord diagrams
go to the classes of its substituted series.  It is a linear automorphism, keeps the filtration
with the identity on the associated graded space, and is the identity when `β` has no term of
degree at least two.  The anomaly is the symmetrization of such a series, `2α` in Poirier's
normalisation, and for every knot `K` the corrected series is `ψ(2α)` applied to the Kontsevich
integral `Z_K(K)`; every knot is isotopic to a Morse knot, on which that integral is computed.  In
particular the two series are equal for every knot if the anomaly vanishes in every degree at
least two.

Catalogue: qt-thm-w-poirier-s-comparison-of-the-chernsimons-configur
Convention: over `ℂ`; Poirier's `2α` is `bottTaubesAnomaly` (degree one: the chord); `Z_K(K)`: that of any Morse knot isotopic to `K`, asserted to exist; a class of `Â` is read by its deframed representative, these covering `Â`, which determines `ψ(β)`.
First proved or stated (we believe): Lescop (2000), About the uniqueness of the Kontsevich integral; Poirier (1999), The limit configuration space integral for tangles and the Kontsevich integral [assuming anomaly vanishes in higher degrees]. -/
theorem anomalyCorrectedSeries_eq_chordSubstitution :
    (∀ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      ∃ K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K.IsotopicB K' ∧ K'.IsMorse) ∧
    (∀ β : GradedCompletion (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk),
      IsTwoLegged ℂ β → ∃! Φ, IsPerChordSubstitution ℂ β Φ) ∧
    (∃ ψ : GradedCompletion (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk) →
        (((n : ℕ) → ClosedSpace.FIQuotient ℂ n) →ₗ[ℂ] ((n : ℕ) → ClosedSpace.FIQuotient ℂ n)),
      (∀ (β : GradedCompletion (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk))
        (hβ : IsTwoLegged ℂ β),
        Function.Bijective (ψ β) ∧
        (∀ N x, (∀ d < N, x d = 0) → (∀ d < N, ψ β x d = 0) ∧ ψ β x N = x N) ∧
        ((∀ i, 2 ≤ i → GradedCompletion.component
            (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk) i β = 0) →
          ψ β = LinearMap.id) ∧
        ∀ Φ, IsPerChordSubstitution ℂ (openStrut ℂ + (higherPart ℂ β hβ).1) Φ →
          ∀ (y : ChordDiagram.Completed ℂ 1) (x : ChordDiagram.Space.Completed ℂ 1),
            (∀ d, (x d : ChordDiagram.Space ℂ 1) = ChordDiagram.unframedSection ℂ 1 (y d)) →
              ψ β (fun n => oneTermPart ℂ n (ofCompletedChordSpace ℂ x)) =
                fun n => oneTermPart ℂ n (Φ (ofCompletedChordSpace ℂ x))) ∧
      ∃ β, IsTwoLegged ℂ β ∧ completedSymmetrization ℂ β = bottTaubesAnomaly ℂ ∧
        ∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
          K.IsotopicB K' → K'.IsMorse →
            (fun n => oneTermPart ℂ n (anomalyCorrectedSeries ℂ K)) =
              ψ β fun n => oneTermPart ℂ n
                (ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K' 0))) ∧
    ((∀ i, 2 ≤ i → oneTermPart ℂ i (bottTaubesAnomaly ℂ) = 0) →
      ∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K.IsotopicB K' → K'.IsMorse → ∀ n, oneTermPart ℂ n (anomalyCorrectedSeries ℂ K) =
          oneTermPart ℂ n (ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K' 0))) :=
  sorry

/-- **Altschuler–Freidel, Poirier, Lescop: the configuration space invariant and the Kontsevich
integral**, with real coefficients.  A series `β` of connected diagrams with two legs is `c s + β'`
with the strut `s` and `β'` of degree at least two.  There is exactly one continuous linear map
`Ψ_β` of `B` that puts `d` copies of `β` into the edges of each connected component of degree `d`,
wherever they are put; it replaces each strut by `β`.  The map `ψ(β) = χ ∘ Ψ_β ∘ χ⁻¹` of `A(S¹; ℝ)`
is an automorphism for `c ≠ 0`, and for `c = 1` it is the identity on the associated graded space.
The anomaly `2α` is the symmetrization of exactly one such series, with `c = 1`.  For every knot `K`
the zero-framed Kontsevich integral `Z_K(K)`, computed on any Morse knot isotopic to `K`, has real
coefficients and `Z_CS(K) exp (-I(K; θ) α) = ψ(2α)(Z_K(K))`, so `Z_CS(K) = ψ(2α)(Z_K(K))` when the
Gauss integral vanishes.  If moreover `α_i = 0` for every `i ≥ 2`, then `ψ(2α)` is the identity and
the corrected series is the Kontsevich integral.

Catalogue: qt-thm-w-altschulerfreidel-comparison-of-the-configuratio
First proved or stated (we believe): Lescop (2002), About the uniqueness of the Kontsevich integral [comparison with the Kontsevich integral]; Poirier (1999), The limit configuration space integral for tangles and the Kontsevich integral [agreement via higher-degree anomaly vanishing].
See more: ohtsuki-problems-invariants p.60
Convention: `bottTaubesAnomaly` is `2α`, the sum over diagrams on the line that the source calls `α`; `Z_K(K)` is that of any Morse knot isotopic to `K`; `A([0,1]; ℝ)` is read in `A(S¹; ℝ)` by closing the line; integrals are over the open configuration spaces, which have full measure in the compactified ones; such a Morse knot and the realness of the coefficients of `Z_K(K)` are asserted. -/
theorem exists_chordSubstitution_anomalyCorrectedSeries :
    (∀ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      ∃ K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K.IsotopicB K' ∧ K'.IsMorse) ∧
    (∀ β : GradedCompletion (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.asterisk),
      IsTwoLegged ℝ β →
        (∃! Ψ, IsEdgeInsertion ℝ β Ψ) ∧
        (∀ Ψ, IsEdgeInsertion ℝ β Ψ → ∀ x, Ψ (openStrut ℝ * x) = β * Ψ x) ∧
        (∃! ψ, IsLescopAutomorphism ℝ β ψ) ∧
        ∃ c : ℝ, β - c • openStrut ℝ ∈ GradedCompletion.degreeGE
            (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.asterisk) 2 ∧
          ∀ ψ, IsLescopAutomorphism ℝ β ψ →
            (c ≠ 0 → Function.Bijective ψ) ∧
            (c = 1 → ∀ N, ∀ x ∈ GradedCompletion.degreeGE
                (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle) N,
              ψ x - x ∈ GradedCompletion.degreeGE
                (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle) (N + 1))) ∧
    (∃! β : GradedCompletion (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.asterisk),
      IsTwoLegged ℝ β ∧ completedSymmetrization ℝ β = bottTaubesAnomaly ℝ) ∧
    ∀ (β : GradedCompletion (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.asterisk)) ψ,
      IsTwoLegged ℝ β → completedSymmetrization ℝ β = bottTaubesAnomaly ℝ →
      IsLescopAutomorphism ℝ β ψ →
      β - openStrut ℝ ∈ GradedCompletion.degreeGE
          (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.asterisk) 2 ∧
      (∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K.IsotopicB K' → K'.IsMorse →
          ∃ z : GradedCompletion (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle),
            circleSeriesBaseChange Complex.ofRealHom z =
                ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K' 0) ∧
              anomalyCorrectedSeries ℝ K = ψ z ∧
              (gaussSelfLinking K = 0 → knotConfigurationSeries ℝ K = ψ z)) ∧
      ((∀ i, 2 ≤ i →
          GradedCompletion.component (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle) i
            (bottTaubesAnomaly ℝ) = 0) →
        ψ = LinearMap.id ∧
        ∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
          K.IsotopicB K' → K'.IsMorse →
            circleSeriesBaseChange Complex.ofRealHom (anomalyCorrectedSeries ℝ K) =
              ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K' 0)) :=
  sorry

end Jacobi
