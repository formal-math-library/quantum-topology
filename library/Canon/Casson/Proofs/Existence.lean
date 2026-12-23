import Canon.Bridge.Proofs.Casson.Transfer
import Canon.Casson.Statements
import Canon.Other.Proofs.Manifold.Casson.Basic.Proofs

/-!
# Existence and uniqueness of the Casson invariant: proof

The invariant of the other part of the library is carried over by `Casson.isCassonInvariant_toOurs`, and
`Casson.IsCassonInvariant.eq_toOurs` says that no other function has the axioms.

## Main results

* `Casson.existsUnique_invariant_proved`
-/

open scoped Manifold ContDiff

namespace Casson

/-- **Casson's theorem.**

Route: the source quotes the theorem without proof; Casson builds the invariant from
representations in `SU(2)`. Departure: it is `Canon.existsUnique_cassonInvariant_proved`, a sixth
of the linear coefficient of Habiro's unified invariant, transferred by
`Casson.isCassonInvariant_toOurs`, as surgery is unique up to diffeomorphism
(`Manifold3.IsOrientedDehnSurgery.exists_diffeomorph`). Uniqueness is proved as usual: by the
theorem of Lickorish and Wallace every homology sphere comes from the sphere by surgery on an
algebraically split link with framings `±1`
(`Canon.OrientedHomologySphere.exists_splitLink_framedSurgery`), so unit surgeries on knots join it
to the sphere, by diffeomorphisms alone (`Casson.eq_of_splitLink_of_diffeomorph`). -/
theorem existsUnique_invariant_proved :
    ∃! lam : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M],
        Manifold.Orientation (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) M → ℤ,
      IsCassonInvariant lam := by
  obtain ⟨f, hf, -⟩ := Canon.existsUnique_cassonInvariant_proved.2
  exact ⟨toOurs f, isCassonInvariant_toOurs hf, fun _ h => h.eq_toOurs hf⟩

end Casson
