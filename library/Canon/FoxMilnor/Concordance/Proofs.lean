/-
The Fox–Milnor obstruction to a knot being concordant to the unknot: proof.
-/
import Canon.FoxMilnor.Concordance.Statements
import Canon.FoxMilnor.Proofs
import Canon.Lemmas.FoxMilnor.ConcordanceSlice

/-!
# The Fox–Milnor obstruction in the knot concordance group: proof

A knot of the `3`-sphere that is concordant to the unknot is topologically slice: the
concordance, capped off by a disc, is a smooth slice disc, and smooth slice discs are locally
flat.  So the obstruction follows from the Fox–Milnor theorem for topologically slice knots in
the `3`-sphere and from its corollary on the determinant, both proved in
`Canon.FoxMilnor.Proofs`.
-/

open scoped Manifold
open LaurentPolynomial

namespace FoxMilnor

/-- The Fox–Milnor obstruction in the knot concordance group, proved.

Route: the sources obtain the obstruction as the contrapositive of the Fox–Milnor theorem
(Beke–Hayden, Theorem 3.15; Friedl–Nagel–Orson–Powell, Theorem 15.2) and of its corollary on
the determinant (Beke–Hayden, Corollary 3.16), a knot concordant to the unknot being slice.  The
same is done here.

* The Fox–Milnor theorem is used in the form `FoxMilnor.fox_milnor_sphere_proved`, for
  topologically slice locally flat knots of the `3`-sphere, and its corollary in the form
  `FoxMilnor.determinant_eq_odd_sq_of_isTopologicallySlice_proved`; see their routes for the
  departures from the published proof.
* A knot concordant to the unknot is topologically slice
  (`Knot.Concordant.isTopologicallySlice`): the concordance capped off by a disc is a smooth
  slice disc, and smooth slice discs are locally flat.  The sources take this for granted.
* A parametrized smooth knot is a locally flat knot, and its Alexander polynomials are those of
  the complement of its image (`FoxMilnor.not_concordant_and_not_isTopologicallySlice_of_forall`,
  which combines this with the previous step). -/
theorem not_concordant_unknot_of_no_factorization_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (Δ : ℤ[T;T⁻¹]) (hΔ : Alexander.IsAlexanderPolynomial ↥(K.carrier)ᶜ Δ) :
    ((¬ ∃ (f : ℤ[T;T⁻¹]) (k : ℤ), Δ = T k * f * invert f ∨ Δ = -(T k * f * invert f)) →
        ¬ Knot.Concordant K Knot.unknot.toSphere ∧
        ¬ TopManifold.IsTopologicallySlice
          ({p | ∃ q ∈ K.carrier, (q : EuclideanSpace ℝ (Fin 4)) = p} :
            Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1))) ∧
      (¬ IsSquare |eval₂ (RingHom.id ℤ) (-1) Δ| →
        ¬ Knot.Concordant K Knot.unknot.toSphere ∧
        ¬ TopManifold.IsTopologicallySlice
          ({p | ∃ q ∈ K.carrier, (q : EuclideanSpace ℝ (Fin 4)) = p} :
            Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1))) := by
  constructor
  · intro hn
    refine not_concordant_and_not_isTopologicallySlice_of_forall
      (P := fun Δ => ∃ (f : ℤ[T;T⁻¹]) (k : ℤ),
        Δ = T k * f * invert f ∨ Δ = -(T k * f * invert f)) ?_ K hΔ hn
    intro K' hK' hs Δ' hΔ'
    obtain ⟨f, -, n, h⟩ := fox_milnor_sphere_proved K' hK' hs Δ' hΔ'
    exact ⟨f, n, by simpa only [mul_assoc] using h⟩
  · intro hn
    refine not_concordant_and_not_isTopologicallySlice_of_forall
      (P := fun Δ => IsSquare |eval₂ (RingHom.id ℤ) (-1) Δ|) ?_ K hΔ hn
    intro K' hK' hs Δ' hΔ'
    obtain ⟨m, -, h⟩ := determinant_eq_odd_sq_of_isTopologicallySlice_proved K' hK' hs Δ' hΔ'
    exact ⟨m, by rw [h, sq]⟩

end FoxMilnor
