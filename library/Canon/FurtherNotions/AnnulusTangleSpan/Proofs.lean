/-
The closures of oriented tangles and the closures of braids span the same submodule of the skein of
the annulus: proof.
-/
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.PermutationSpan
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.TangleSpan
import Canon.FurtherNotions.AnnulusTangleSpan.Statements

/-!
# Closures of tangles are combinations of closures of braids: proof

Over the lower half plane a closure of an oriented `n`-tangle consists of `n` parallel arcs. Its
crossings lie over the upper half plane, so they can be switched and smoothed there until knots
remain that lie above one another and are isotopic to the closed braids of the words `σ₁ ⋯ σ_m`.
Products of these are closures of braids, and the winding number around the annulus shows that
braids on `n` strands suffice.
-/

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

open Set Homfly.Annulus

/-- **The closures of oriented `n`-tangles and the closures of braids on `n` strands span the same
submodule of the skein of the annulus**: proof of
`ComparisonTheorems.AnnulusClosure.map_tangleClosureSpan`.

Route: Turaev's theorem that the closures of oriented tangles are polynomials in the closed braids
of the words `σ₁ ⋯ σ_m` is `exists_bands_mem`, by the induction over diagrams `mk_mem_of_crossesUp`;
the grading of these closures by the number of strands is `mk_mem_closureSpan_sup`, with the winding
number of a closure in `IsClosure.hasWinding`; that closures of braids are closures of tangles is
`closureSpan_le`; the image of the Hecke algebra under the closure map is
`Homfly.Annulus.range_closure`, and its spanning set of positive permutation braids is used in
`closureSpan_eq_span_permutationBraid`. Departures: the source reads the statement off the theorem
that the skein of the rectangle is the Hecke algebra; here the closures are resolved in the annulus,
where `z` need not be invertible. -/
theorem map_tangleClosureSpan_proved (R : Type*) [CommRing R] (x v : Rˣ) (z : R) (n : ℕ) :
    (∀ δ : R, z * δ = ↑v⁻¹ - v →
      (tangleClosureSpan x v z n).map (circleRelations x v z δ).mkQ =
        (closureSpan x v z n).map (circleRelations x v z δ).mkQ) ∧
      closureSpan x v z n = Submodule.span R (Set.range fun π : Equiv.Perm (Fin n) =>
        braidClosure x v z (positivePermutationBraid π)) :=
  ⟨fun _ hδ => map_tangleClosureSpan_eq x v n hδ, closureSpan_eq_span_permutationBraid x v z n⟩

end ComparisonTheorems.AnnulusClosure
