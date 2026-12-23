/-
Proof of the gluing formula for the topological vertex.
-/
import Canon.AlgebraicGeometry.GromovWitten.VertexGluing.Statements
import Canon.Lemmas.GromovWitten.Proofs.HodgeValues
import Canon.Lemmas.TopologicalVertex.Gluing.Assembly

/-!
# The gluing formula for the topological vertex: proof

Virtual localisation writes the connected series as connected graph sums, the exponential formula
makes all graphs out of them, and at every fixed point the Hodge integrals are the framed vertex.
The framed vertices of the two ends of a curve are glued by orthogonality of characters.
-/

noncomputable section

namespace GromovWitten

open SymmetricFunction TopologicalVertex

/-- The gluing formula for the topological vertex, proved.

Route: virtual localisation, after Li–Liu–Liu–Zhou. The invariants are connected graph sums over the
Hodge integrals, which are the numbers of the recursions of Witten, Kontsevich and Mumford
(`hasHodgeNumbers`, `ToricTriangulation.sum_coeff_connectedEdges_eq_connectedSeries`). Their
exponential is the sum over all graphs (`GraphSum.allEdges_eq_completeOfPowerSum`); this factorises
over the fixed points into Hodge amplitudes, which are the framed vertices
(`TopologicalVertex.HodgeSide.hodgeAmplitude_eq_markingAmplitude`), and orthogonality of the
characters glues them (`ToricTriangulation.sum_amplitude_eq_couplingExpansion`). Departures: the
cited page deduces the formula from the equality with Donaldson–Thomas theory by capped
localisation and from the vertex for the latter, neither of which is used; the Mariño–Vafa formula
is proved for one leg and carried to three legs by continuation in the framings, with no relative
Gromov–Witten theory; rationality of the invariants is read off the formula. -/
theorem exponentialCoeff_eq_gluingCoeff_proved (X : ToricTriangulation) :
    (∀ lam : YoungDiagram, Even lam.kappa ∧ lam.transpose.kappa = -lam.kappa) ∧
      (∀ μ : YoungDiagram, {η | skewSchur ℚ μ η ≠ 0}.Finite) ∧
      (∀ lam μ ν : YoungDiagram, crystalVertex lam μ ν = crystalVertex μ ν lam) ∧
      X.invariantCurveMonoid ≤ X.secondHomology.toAddSubmonoid ∧
      ∃ N : ℕ → X.secondHomology → ℚ,
        (∀ (g : ℕ) (β : X.secondHomology), β ≠ 0 →
          X.gwInvariant g β = algebraMap ℚ EquivariantField (N g β)) ∧
        (∀ (g : ℕ) (β : X.secondHomology),
          (β : ℤ × ℤ →₀ ℤ) ∉ X.invariantCurveMonoid → N g β = 0) ∧
        ∀ (S : X.SourceChoice) (β : X.secondHomology),
          {L | X.IsGluingLabelling L ∧
              ToricTriangulation.labellingClass S L = (β : ℤ × ℤ →₀ ℤ)}.Finite ∧
            HahnSeries.map (exponentialCoeff N β) (algebraMap ℚ ℂ) =
              phaseExpansion (X.gluingCoeff S β) := by
  obtain ⟨N, hN, h0, hexp⟩ := ToricTriangulation.exists_exponentialCoeff_eq
    (X := X) fun S β => ToricTriangulation.decompositionSum_eq_couplingExpansion S β
  refine ⟨fun lam => ⟨?_, kappa_transpose lam⟩, fun μ => ?_, fun lam μ ν => ?_,
    X.invariantCurveMonoid_le, N, fun g β hβ =>
      (ToricTriangulation.gwInvariant_eq_graphNumber (hasHodgeNumbers g) (by simpa using hβ)).trans
        (hN g β hβ), h0,
    fun S β => ⟨X.finite_setOf_labelling S _, hexp S β⟩⟩
  · rw [YoungDiagram.kappa]
    refine Finset.even_sum _ fun i _ => ?_
    rw [Int.even_mul]
    rcases Int.even_or_odd (lam.rowLen i : ℤ) with h | ⟨k, hk⟩
    · exact Or.inl h
    · exact Or.inr ⟨k - i, by omega⟩
  · refine (finite_setOf_card_le μ.card).subset fun η hη => ?_
    by_contra hle
    exact hη (if_neg fun hsub : η ≤ μ => hle (Finset.card_le_card hsub))
  · rw [crystalVertex, crystalVertex, Continuation.vertex_rotate]

end GromovWitten
