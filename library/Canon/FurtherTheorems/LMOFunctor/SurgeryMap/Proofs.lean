/-
The graded LMO invariant inverts the surgery map.
-/
import Canon.Lemmas.FiniteTypeFoundations.Associator.GroupLike
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.SurgeryMap
import Canon.FurtherTheorems.LMOFunctor.SurgeryMap.Statements

/-!
# The graded LMO invariant inverts the surgery map: proof

A topological realisation of a Jacobi diagram is cut into Y-graphs at its edges between nodes.  The
leading term of the LMO invariant of surgery along these Y-graphs comes from the classes of their
leaves, which are those of the half-edges of the diagram.

## Main results

* `FurtherTheorems.LMOFunctor.exists_gr_surgeryMap_eq_proved`
-/

noncomputable section

namespace FurtherTheorems.LMOFunctor

open FiniteTypeFoundations

/-- **The graded LMO invariant inverts the surgery map.**

Route: fission of a graph clasper into Y-graphs is `exists_isFissionBeside_isCutAtlas` for one
component and `exists_isLinkedFamily` for all of them, with the sign of the bracket.  The linking of
the leaves, old ones and twins, is `IsLinkedFamily.isLeafBracket` with the linking number of two
twins, `linksWith_cutLoop`, and `IsLeafBracket.exists_wiring`.  The functor laws are
`lmoValueLaws`, the value of a Y-graph `exists_pairValue_standard`, the composition of substantial
series `LinkingCalculus.zMap_pairBracket_sub_mem`; together they give the value of the bracket,
`exists_value_of_isLeafBracket`, and with it the two maps in one degree,
`exists_gr_surgeryMap_degreewise`.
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
  refine ⟨exists_isAssociator_isGroupLike_rat, ?_⟩
  obtain ⟨σ, τ, h⟩ := exists_gr_surgeryMap_degreewise
  refine ⟨σ, τ, fun Φ hΦ hG g f w v hw hv M₀ => ?_⟩
  obtain ⟨z, hz, h⟩ := h Φ hΦ hG g f w v hw hv M₀
  choose Gr 𝔖 hGr h𝔖 using h
  refine ⟨z, hz, Gr, 𝔖, hGr, fun i l D col a ha c M hM P C hC => ?_, h𝔖⟩
  have hD : DiagramSpace.IsSubstantial Set.univ D col := fun l l' hl _ => by
    obtain ⟨_, _, _, hleg, -⟩ := hC
    obtain ⟨p, hp⟩ := hleg l
    exact Sum.inl_ne_inr (hp.symm.trans hl)
  obtain ⟨a', ha', h⟩ := h𝔖 i l D col hD
  obtain rfl : a' = a := Subtype.ext (ha'.trans ha.symm)
  obtain ⟨⟨x, hx, hSx⟩, -⟩ := (h c M hM).2 P C hC
  exact ⟨x, (hx x.1).2 rfl, hSx⟩

end FurtherTheorems.LMOFunctor

end
