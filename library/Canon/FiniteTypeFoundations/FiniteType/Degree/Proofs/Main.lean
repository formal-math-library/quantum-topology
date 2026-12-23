/-
Proof of universality of the LMO functor for invariants of finite type.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Statements
import Canon.FurtherTheorems.LMOFunctor.SurgeryMap.Proofs

/-!
# Universality of the LMO functor for invariants of finite type

The lowest terms of the Y-reduced invariant invert the surgery map up to signs, and the graded
quotients that they read give the invariants of finite type.

## Main results

* `FiniteTypeFoundations.isDegreeLE_iff_exists_linearMap_lmo_proved`.
-/

noncomputable section

namespace FiniteTypeFoundations

open FurtherTheorems.LMOFunctor

/-- **Universality of the LMO functor for invariants of finite type.**

Route: the source cites the calculus of claspers for the surgery map. The fission of a graph
clasper into Y-graphs is `FurtherTheorems.LMOFunctor.exists_isFissionBeside_isCutAtlas` for one
component and, with the sign of the bracket, `FurtherTheorems.LMOFunctor.exists_isLinkedFamily` for
all. Surgeries along disjoint Y-graphs factor through the standard pair: `surgeriesFactor_pair`
and, with the classes of the leaves, `exists_leafFactor`; the relations AS and IHX are
`WordPresentation.pairRelations`; the invariants of degree at most `n` and the graded quotients are
`isDegreeLE_iff_exists_linearMap_lmo_graded`. Its results on the functor are `lmoValueLaws` (the
functor laws), `readsLinking` (the struts of a value), `exists_pairValue_standard` (the value of a
Y-graph) and `LinkingCalculus.zMap_pairBracket_sub_mem` (the lowest term of a bracket, by the
composition of substantial series). That the graded invariant inverts the surgery map up to signs
is `FurtherTheorems.LMOFunctor.exists_gr_surgeryMap_eq_proved`.
Departure: the surgery map is, up to signs, the inverse of the reading by the lowest terms, so its
well-definedness needs no calculus of claspers. -/
theorem isDegreeLE_iff_exists_linearMap_lmo_proved
    (Φ : StrandChord.CompletedChordAlgebra ℚ (Fin 3)) (hΦ : StrandChord.IsAssociator ℚ Φ)
    (hΦ' : StrandChord.IsGroupLike Φ) {g f : ℕ} (w v : NonAssocWord Unit) (hw : w.length = g)
    (hv : v.length = f) (M₀ : LagrangianClass g f) :
    (∀ (c : yGraphClass M₀) (M : Cobordism g f), Quot.mk _ M = c.1.1 →
      ∀ (P : Cobordism.InteriorPiece M) (k : ℕ)
        (G : Fin k → Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier))
        (U : Fin k → Set P.space.carrier)
        (κ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → P.space.carrier),
        (∀ i, (G i).IsYGraph ∧ (G i).IsSurgeryTube (U i) (κ i)) →
        Pairwise (fun i j => Disjoint (U i) (U j)) →
          ∃ d : yGraphClass M₀, (∃ R : Cobordism g f,
              M.IsSurgeryAlong P (fun x : (Σ i : Fin k, Fin (G i).numEdges × Bool) => κ x.1 x.2)
                R) ∧
            ∀ R : Cobordism g f,
              M.IsSurgeryAlong P (fun x : (Σ i : Fin k, Fin (G i).numEdges × Bool) => κ x.1 x.2)
                R → Quot.mk _ R = d.1.1) ∧
    ∃ z : yGraphClass M₀ → topSubstantial ℚ g f,
      (∀ (c : yGraphClass M₀) (y : topSubstantial ℚ g f),
        IsLMOValue Φ w v c.1.1 y ↔ y = z c) ∧
      (∀ (n : ℕ) (u : yGraphClass M₀ → ℚ),
        IsDegreeLE (yGraphClass M₀) n u ↔
          ∃ φ : topSubstantial ℚ g f →ₗ[ℚ] ℚ,
            (∀ x : topSubstantial ℚ g f,
              x.1 ∈ JacobiSeries.iFilter ℚ (Fin g ⊕ Fin f) (n + 1) → φ x = 0) ∧
            ∀ c : yGraphClass M₀, u c = φ (z c)) ∧
      (∀ i : ℕ, IsDegreeLE (yGraphClass M₀) i fun c =>
        JacobiSeries.iDegreePart ℚ _ i (JacobiSeries.yPart ℚ _ (z c).1)) ∧
      ∃ (Gr : ∀ i, YGraded M₀ i ≃ₗ[ℚ] JacobiSeries.strutlessPart ℚ (Fin g ⊕ Fin f) i)
        (𝔖 : ∀ i, JacobiSeries.strutlessPart ℚ (Fin g ⊕ Fin f) i ≃ₗ[ℚ] YGraded M₀ i),
        (∀ (i : ℕ) (x : yFiltration M₀ i), (Gr i (Submodule.Quotient.mk x)).1 =
          Finsupp.linearCombination ℚ (fun c =>
            JacobiSeries.iDegreePart ℚ _ i (JacobiSeries.yPart ℚ _ (z c).1)) x.1) ∧
        IsSurgeryMap M₀ (fun i => 𝔖 i) ∧
        ∀ (i l : ℕ) (D : Jacobi.Diagram (Fin i) (Fin l)) (col : Fin l → Fin g ⊕ Fin f),
          DiagramSpace.IsSubstantial Set.univ D col →
          (∃ a : JacobiSeries.strutlessPart ℚ (Fin g ⊕ Fin f) i,
            a.1 = JacobiSeries.ofDiagram ℚ D col ∧ (Gr i (𝔖 i a) = a ∨ Gr i (𝔖 i a) = -a)) ∧
          ∀ (c : yGraphClass M₀) (M : Cobordism g f), Quot.mk _ M = c.1.1 →
            (∃ (P : Cobordism.InteriorPiece M)
              (C : Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)),
              IsTopologicalRealisation D col P C) ∧
            ∀ (P : Cobordism.InteriorPiece M)
              (C : Clasper.GraphClasper P.space.orientation (∅ : Set P.space.carrier)),
              IsTopologicalRealisation D col P C → ∃! x, IsClasperBracket M₀ P C x := by
  obtain ⟨hsurg, -, hiff, hgraded⟩ :=
    isDegreeLE_iff_exists_linearMap_lmo_graded Φ hΦ hΦ' w v hw hv M₀
  obtain ⟨-, σ, τ, h⟩ := exists_gr_surgeryMap_eq_proved
  obtain ⟨z, hz, Gr, 𝔖, hGr, h𝔖, hD⟩ := h Φ hΦ hΦ' g f w v hw hv M₀
  refine ⟨hsurg, z, hz, fun n u => (hiff n u).trans <| exists_congr fun φ =>
    and_congr_right fun _ => forall_congr' fun c => ?_,
    fun i => (hgraded z (fun c => (hz c _).2 rfl) i).1, Gr, 𝔖, hGr, h𝔖, fun i l D col hcol => ?_⟩
  · simp only [hz, forall_eq]
  · obtain ⟨a, ha, hreal⟩ := hD i l D col hcol
    refine ⟨⟨a, ha, ?_⟩, fun c M hM => ⟨(hreal c M hM).1, fun P C hC =>
      let ⟨x, hx, _⟩ := ((hreal c M hM).2 P C hC).1;
      ⟨x.1, (hx x.1).2 rfl, fun y hy => (hx y).1 hy⟩⟩⟩
    obtain ⟨M, hM⟩ := Quot.exists_rep M₀.1
    obtain ⟨⟨P, C, hC⟩, hsign⟩ := hreal ⟨M₀, .refl _⟩ M hM
    rw [(hsign P C hC).2]
    rcases Int.units_eq_one_or ((-1) ^ Nat.card (ConnectedComponents C.carrier) * σ ^ i *
      τ ^ ((3 * i - l) / 2)) with h1 | h1
    · exact .inl (by rw [h1]; exact Subtype.ext (one_smul _ _))
    · exact .inr (by rw [h1]; exact Subtype.ext (neg_one_smul ℤ _))

end FiniteTypeFoundations

end
