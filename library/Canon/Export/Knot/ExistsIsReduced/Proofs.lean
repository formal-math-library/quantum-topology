import Canon.Export.Knot.ExistsIsReduced.Statements
import Canon.Bridge.Proofs.Export.Knot.ArcPatterns

/-!
# Reduction of acyclic normal patterns: proof
-/

namespace Export

/-- An acyclic pattern on a pseudomanifold reduces to a normal, reduced and acyclic one with no
more weight, less if it was not reduced, and the same parity on every edge.

Route: reduction of normal patterns (Haken) is the theorem
`Canon.TetraComplex.Pattern.exists_isReduced`: two neighbours of an edge on one curve of a
tetrahedron are removed repeatedly, which keeps acyclicity. It is carried over by
`Export.ArcPattern.exists_reduction`, through the translation of points and arcs of
`Export.ArcPattern.Corresponds`. Departure: normality of the result is added here, since in a pure
complex an arc returning to its side is a curve meeting an edge twice. -/
theorem exists_isReduced_proved {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
    (hK : IsPseudomanifold K) (P : ArcPattern K) (_hn : P.IsNormal) (hP : P.IsAcyclic) :
    ∃ Q : ArcPattern K, Q.IsNormal ∧ Q.IsReduced ∧ Q.IsAcyclic ∧ Q.weight ≤ P.weight ∧
      (¬ P.IsReduced → Q.weight < P.weight) ∧
        ∀ m : Finset V, ∃ j : ℕ, Q.count m + 2 * j = P.count m := by
  obtain ⟨Q, hr, h⟩ := ArcPattern.exists_reduction hK P hP
  refine ⟨Q, fun F x hx he => ?_, hr, h⟩
  obtain ⟨t, ht, ht4, hFt⟩ := hK.exists_tetrahedron F hx.1
  exact Q.partner_ne F x hx (hr t ht ht4 x hx.2.2.1 _ (Q.partner_mem F x hx).2.2.1
    (hx.2.2.2.trans hFt) (.rel _ _ ⟨F, hFt, hx, rfl⟩) he.symm).symm

end Export
