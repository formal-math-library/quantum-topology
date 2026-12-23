/-
The statement that the graded LMO invariant inverts the surgery map, after Cheptea–Habiro–Massuyeau,
A functorial LMO invariant for Lagrangian cobordisms, Theorem 7.11.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Normalization
import Canon.Kontsevich.Combinatorial.Associator
import Canon.FurtherTheorems.LMOFunctor.SurgeryMap

/-!
# The graded LMO invariant inverts the surgery map: statement
-/

noncomputable section

namespace FurtherTheorems.LMOFunctor

open FiniteTypeFoundations

/-- **The graded LMO invariant inverts the surgery map.**  Fix a Drinfeld associator with rational
coefficients, and such exist, words `w`, `v` of lengths `g`, `f` and the Y-equivalence class of a
Lagrangian cobordism `M₀` from `F_g` to `F_f`.  Every member `c` has one normalised LMO invariant
`z c`.  There are isomorphisms in both directions between the graded space of the Y-filtration, with
the pieces `F_i / F_{i+1}`, and the space of diagrams without struts, graded by the number `i` of
trivalent vertices.

* The map `Gr` is induced by the Y-reduced invariant: it sends the class of a combination of members
  to the part of internal degree `i` of the same combination of their Y-reduced invariants.
* The map `𝔖` is the surgery map.  Every diagram has a topological realisation in every member, and
  each realisation has exactly one surgery bracket.  This bracket lies in the step `F_i` of the
  filtration, and `𝔖` sends the diagram to its class.

They are inverse to each other up to an explicit sign: if `D` has `i` trivalent vertices, `l` legs
and so `e = (3 * i - l) / 2` edges between trivalent vertices, then
`Gr (𝔖 D) = (-1) ^ c * σ ^ i * τ ^ e * D` for the number `c` of connected components of a realisation
`C`, with two signs `σ` and `τ` chosen once for all.

Catalogue: qt-thm-w-part-lmo-functor-homology-cylinders-2
Convention: the associator is rational and group-like; the graded spaces are taken one degree at a time; the printed sign has `σ = τ = -1`, but these two depend on the sense of the Borromean rings and of the clasps in surgery along claspers, which the source gives by figures. -/
theorem exists_gr_surgeryMap_eq :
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
                      σ ^ i * τ ^ ((3 * i - l) / 2)) • a :=
  sorry

end FurtherTheorems.LMOFunctor

end
