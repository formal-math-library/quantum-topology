/-
The graded LMO invariant inverts the surgery map, assembled from the single degrees.
-/
import Canon.Lemmas.FiniteTypeFoundations.Associator.GroupLike
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.BracketClasses
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.SurgeryMap
import Canon.FurtherTheorems.LMOFunctor.SurgeryMap.Statements

/-!
# The graded LMO invariant inverts the surgery map: proof

In each degree a linear map sends a diagram without struts to the class of the surgery bracket of
all its realisations, and the leading term of the LMO invariant sends this class back to the diagram
up to a sign.  These maps together are the surgery map, because a diagram with a strut has no
realisation.

## Main results

* `FurtherTheorems.LMOFunctor.exists_gr_surgeryMap_eq_proved`
-/

noncomputable section

namespace FurtherTheorems.LMOFunctor

open FiniteTypeFoundations

/-- **The graded LMO invariant inverts the surgery map.**

Route: a topological realisation of a diagram is split by fission into Y-graphs,
`exists_isFissionBeside_isCutAtlas` and `exists_isLinkedFamily`, whose leaves link as the half-edges
of the diagram do, `IsLinkedFamily.isLeafBracket`.  The functor laws `lmoValueLaws` and the
value of a Y-graph `exists_pairValue_standard` then give the leading term of the bracket,
`exists_value_of_isLeafBracket`, and so the two maps in one degree,
`exists_gr_surgeryMap_degreewise`.  The maps of all degrees form the surgery map by
`isSurgeryMap_of_bracket`.
Departure: the theorem on the surgery map is not used.  The map `Gr` is an isomorphism by
`isDegreeLE_iff_exists_linearMap_lmo_graded`, and the surgery map is its inverse up to signs, so
that its being well defined and onto needs no calculus of claspers. -/
theorem exists_gr_surgeryMap_eq_proved :
    (∃ Φ : StrandChord.CompletedChordAlgebra ℚ (Fin 3),
      StrandChord.IsAssociator ℚ Φ ∧ StrandChord.IsGroupLike Φ) ∧
    ∃ σ τ : ℤˣ, ∀ Φ : StrandChord.CompletedChordAlgebra ℚ (Fin 3),
      StrandChord.IsAssociator ℚ Φ → StrandChord.IsGroupLike Φ →
      ∀ (g f : ℕ) (w v : NonAssocWord Unit), w.length = g → v.length = f →
      ∀ M₀ : LagrangianClass g f, ∃ z : yGraphClass M₀ → topSubstantial ℚ g f,
        (∀ (c : yGraphClass M₀) (y : topSubstantial ℚ g f), IsLMOValue Φ w v c.1.1 y ↔ y = z c) ∧
        ∃ (Gr : ∀ i, YGraded M₀ i ≃ₗ[ℚ] JacobiSeries.strutlessPart ℚ (Fin g ⊕ Fin f) i)
          (𝔖 : ∀ i, JacobiSeries.strutlessPart ℚ (Fin g ⊕ Fin f) i ≃ₗ[ℚ] YGraded M₀ i),
          (∀ (i : ℕ) (x : yFiltration M₀ i), (Gr i (Submodule.Quotient.mk x)).1 =
            Finsupp.linearCombination ℚ (fun c =>
              JacobiSeries.iDegreePart ℚ _ i (JacobiSeries.yPart ℚ _ (z c).1)) x.1) ∧
          IsSurgeryMap M₀ (fun i => 𝔖 i) ∧
          ∀ (i l : ℕ) (D : Jacobi.Diagram (Fin i) (Fin l)) (col : Fin l → Fin g ⊕ Fin f),
            DiagramSpace.IsSubstantial Set.univ D col →
            ∃ a : JacobiSeries.strutlessPart ℚ (Fin g ⊕ Fin f) i,
              a.1 = JacobiSeries.ofDiagram ℚ D col ∧
              ∀ (c : yGraphClass M₀) (M : Cobordism g f), Quot.mk _ M = c.1.1 →
                (∃ (P : Cobordism.InteriorPiece M)
                  (C : Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)),
                  IsTopologicalRealisation D col P C) ∧
                ∀ (P : Cobordism.InteriorPiece M)
                  (C : Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)),
                  IsTopologicalRealisation D col P C →
                    (∃ x : yFiltration M₀ i, (∀ y, IsClasperBracket M₀ P C y ↔ y = x.1) ∧
                      𝔖 i a = Submodule.Quotient.mk x) ∧
                    Gr i (𝔖 i a) = ((-1) ^ Nat.card (ConnectedComponents C.carrier) *
                      σ ^ i * τ ^ ((3 * i - l) / 2)) • a := by
  obtain ⟨σ, τ, main⟩ := exists_gr_surgeryMap_degreewise
  refine ⟨exists_isAssociator_isGroupLike_rat, σ, τ, ?_⟩
  intro Φ hΦ hΦ' g f w v hw hv M₀
  obtain ⟨z, unique_z, degree⟩ := main Φ hΦ hΦ' g f w v hw hv M₀
  choose Gr 𝔖 value_Gr diagram using degree
  refine ⟨z, unique_z, Gr, 𝔖, value_Gr, isSurgeryMap_of_bracket fun i l D col hD => ?_, diagram⟩
  -- the classes of the brackets
  obtain ⟨a, ha, real⟩ := diagram i l D col hD
  exact ⟨a, ha, isBracketClass_of_forall_iff fun c M hM P C hC => ((real c M hM).2 P C hC).1⟩

end FurtherTheorems.LMOFunctor

end
