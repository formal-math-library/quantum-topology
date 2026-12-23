import Canon.FiniteTypeFoundations.FiniteType.Degree
import Canon.FiniteTypeFoundations.FiniteType.Filtration
import Canon.FiniteTypeFoundations.LMOFunctor.Normalization
import Canon.Kontsevich.Combinatorial.Associator
import Canon.FurtherTheorems.LMOFunctor.SurgeryMap

/-!
# Universality of the LMO functor for invariants of finite type: statement

On a Y-equivalence class of Lagrangian cobordisms the rational invariants of degree at most `n`
are the linear functions of the LMO invariant truncated at internal degree `n`, and the lowest
terms of the Y-reduced invariant invert, up to a sign, the surgery map from Jacobi diagrams to
the graded space of the Y-filtration.
-/

noncomputable section

namespace FiniteTypeFoundations

open FurtherTheorems.LMOFunctor

/-- **Universality of the LMO functor for invariants of finite type.**  Fix a Drinfeld
associator `Φ`, words `w`, `v` of lengths `g`, `f` and the Y-equivalence class `S` of a Lagrangian
cobordism `M₀` from `F_g` to `F_f`.  In `S` surgery along any finite family of disjoint Y-graphs
has results, all of them one member of `S`, and every member `M` has one value `Z̃(M)`; write
`Z̃^Y_i` for the internal-degree-`i` part of its Y-reduction.

* A map `u : S → ℚ` has degree at most `n` if and only if it is `M ↦ φ (Z̃(M))` for a linear map
  `φ` which vanishes on the series of internal degree above `n`, that is, a linear map on the
  truncation `Z̃_{≤ n}`.
* `Z̃^Y_i` has degree at most `i`, and the map `Gr i` that its linear extension induces from
  `G_i = F_i / F_{i+1}` to `A^Y_i` is an isomorphism.  So is the surgery map `𝔖 i : A^Y_i → G_i`,
  which sends every diagram to the class of the bracket of its topological realisations; these
  exist in every member of `S`, and each has exactly one bracket.  Up to sign `Gr` inverts `𝔖`: the
  composite `Gr ∘ 𝔖` sends every diagram to itself or to its negative.

Catalogue: qt-thm-w-universality-of-the-lmo-functor-for-finite-type
Convention: the associator is rational and group-like; the words are auxiliary, held fixed; topological cobordisms, smooth claspers in interior pieces; the sign of `Gr ∘ 𝔖` depends on the sense of the Borromean rings and clasps in surgery along claspers, which the source gives by figures.
First proved or stated (we believe): Cheptea, Habiro, Massuyeau (2007), A functorial LMO invariant for Lagrangian cobordisms; Le (1996), An invariant of integral homology 3-spheres which is universal for all finite type invariants [case of homology cubes]; Habegger (2000), Milnor, Johnson and tree-level perturbative invariants [homology cylinders, as vector spaces]. -/
theorem isDegreeLE_iff_exists_linearMap_lmo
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
              IsTopologicalRealisation D col P C → ∃! x, IsClasperBracket M₀ P C x :=
  sorry

end FiniteTypeFoundations
