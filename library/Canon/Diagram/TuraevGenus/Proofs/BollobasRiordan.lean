import Canon.Diagram.TuraevGenus.Statements
import Canon.Lemmas.Diagram.AllARibbonGraph
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Diagram.DualState
import Canon.Lemmas.Diagram.UnitCircleStateSum
import Canon.Lemmas.RibbonGraph.BoundaryBound
import Canon.Lemmas.RibbonGraph.BracketSpecialisation

/-!
# The bracket as a specialisation of the Bollobás–Riordan polynomial: proof

The spanning subgraphs of the all-`A` ribbon graph correspond to the states by sending a state to
the set of its crossings with the `B`-smoothing, and then boundary circles are state circles.
-/

open LaurentPolynomial LinkPoly StateCircles

namespace Diagram

namespace PD

variable {D : PD} {χ : D.Dart → Bool}

/-- Route: Dasbach, Futer, Kalfagianni, Lin and Stoltzfus argue by induction on the crossings, by
deletion and contraction of an edge.  When all edges are loops they compare the subgraph expansion
with the bracket as a sum over states, which is `LinkPoly.algebraMap_unitCircleBracket`.
Departures: here that comparison is made for every diagram, without induction; so the factor of a
nugatory crossing, the skein relation of the bracket and the two axioms of the Bollobás–Riordan
polynomial for an edge are not used.  A state goes to the set of crossings with the `B`-smoothing;
its circles are the boundary circles of the subgraph, `Diagram.PD.numBoundary_allARibbonGraph`, its
linked all-`A` circles are the components, `Diagram.PD.numComponentsOn_allARibbonGraph`, and the
exponents are compared in `Combinatorics.RibbonGraph.bracketTerm_eq`.  The colouring exists by
`Diagram.PD.IsPlanar.exists_checkerboard`.  Diagrams in several pieces are treated directly, with
the components counted in the prefactor; the connected case is the case `k = 1`. -/
theorem unitCircleBracket_eq_bollobasRiordan_proved (D : PD)
    (hD : 0 < D.numCrossings ∨ 0 < D.loops) :
    (∃ χ : Fin D.numCrossings × ZMod 4 → Bool, D.IsCheckerboardColouring χ) ∧
      ∀ (χ : Fin D.numCrossings × ZMod 4 → Bool) (hχ : D.IsCheckerboardColouring χ),
        let G := D.allARibbonGraph χ hχ
        let V : ℤ := (Nat.card (D.Circle fun _ : Fin D.numCrossings => false) : ℤ)
        let E : ℤ := (Nat.card G.Edge : ℤ)
        let k : ℤ := (G.underlyingGraph.numComponentsB : ℤ)
        let A : FractionRing ℤ[T;T⁻¹] := algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T 1)
        let δ : FractionRing ℤ[T;T⁻¹] := -A ^ 2 - A ^ (-2 : ℤ)
        let R : FractionRing ℤ[T;T⁻¹] :=
          MvPolynomial.aeval ![-A ^ 4, A ^ (-2 : ℤ) * δ, δ⁻¹ ^ 2] G.bollobasRiordan
        algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (unitCircleBracket D) =
            A ^ (E - 2 * V + 2 * k) * δ ^ (k - 1) * R ∧
          (D.IsConnected →
            algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (unitCircleBracket D) =
              A ^ (E - 2 * V + 2) * R) := by
  refine ⟨D.isPlanar.exists_checkerboard, fun χ hχ => ?_⟩
  intro G V E k A δ R
  have hA : A ≠ 0 := algebraMap_T_ne_zero
  have hδmap : algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (-T 2 - T (-2)) = δ := by
    rw [map_sub, map_neg, algebraMap_T_eq_zpow 2, algebraMap_T_eq_zpow (-2)]
    rfl
  have hδ : δ ≠ 0 := hδmap ▸ algebraMap_loopValue_ne_zero
  have hx : -A ^ 4 - 1 = A ^ 2 * δ := by
    rw [Combinatorics.RibbonGraph.neg_pow_four_sub_one hA]
    rfl
  obtain ⟨e, he⟩ := exists_allARibbonGraph_edgeEquiv hχ
  have hE : E = (D.numCrossings : ℤ) := by
    show (Nat.card G.Edge : ℤ) = (D.numCrossings : ℤ)
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  let K : Finset D.Crossing → ℕ := fun U =>
    StateCircles.numComponentsB D.edge (D.smooth fun _ => true) (D.smooth fun _ => false)
        (Prod.fst : D.Dart → D.Crossing) U + D.loops
  have hk : k = (K Finset.univ : ℤ) :=
    congrArg Nat.cast (numComponentsB_underlyingGraph_allARibbonGraph hχ)
  have main : algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (unitCircleBracket D) =
      A ^ (E - 2 * V + 2 * k) * δ ^ (k - 1) * R := by
    let : Fintype (D.allARibbonGraph χ hχ).Edge := Fintype.ofFinite _
    rw [algebraMap_unitCircleBracket hD, hδmap]
    simp only [R, Combinatorics.RibbonGraph.bollobasRiordan, map_sum, map_mul, map_pow, map_sub,
      map_one, MvPolynomial.aeval_X, Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.finsetCongr e) _ _ fun F => ?_).symm
    set U := Equiv.finsetCongr e F with hU
    have hFU : ∀ h, G.edgeOf h ∈ (F : Set G.Edge) ↔ h.1.1 ∈ U := by
      intro h
      rw [hU, ← he h, Equiv.finsetCongr_apply]
      simp
      rfl
    have hcard : F.card = U.card := by simp [hU]
    have huniv : ∀ h, G.edgeOf h ∈ (Set.univ : Set G.Edge) ↔
        h.1.1 ∈ (Finset.univ : Finset D.Crossing) :=
      fun h => by simp
    have h1 := card_circle_le_numComponentsB_add (D := D) U
    have h2 := numComponentsB_add_loops_le (D := D) U
    have h3 : K Finset.univ ≤ K U := by
      refine Nat.add_le_add_right (Setoid.card_quotient_le_of_le (Setoid.eqvGen_mono ?_)) _
      rintro p q ⟨d, _, hp, hq⟩
      exact ⟨d, Finset.mem_univ _, hp, hq⟩
    have h4 := D.numCircles_subgraph_le U
    have h5 : Nat.card (D.Circle fun _ => false) = D.numCircles fun _ => false := by
      obtain ⟨e', -⟩ := D.exists_circle_equiv fun _ => false
      rw [← Nat.card_congr e', Nat.card_sum, Nat.card_fin, numCircles_eq]
      rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, ← pow_mul]
    rw [Nat.two_mul_div_two_of_even (G.even_exponent F)]
    rw [rank_allARibbonGraph hχ _ _ huniv, rank_allARibbonGraph hχ _ _ hFU,
      nullity_allARibbonGraph hχ F U hFU hcard, numComponentsOn_allARibbonGraph hχ _ _ hFU,
      numBoundary_allARibbonGraph hχ _ _ hFU]
    simp only [← zpow_natCast]
    rw [← hE]
    refine Combinatorics.RibbonGraph.bracketTerm_eq hA hδ hx (j := (K U : ℤ)) ?_ ?_ ?_
    · rw [hk]
      simp only [K] at h3 ⊢
      omega
    · rw [show V = (D.numCircles (fun _ => false) : ℤ) from congrArg Nat.cast h5]
      simp only [K]
      omega
    · simp only [K]
      omega
  refine ⟨main, fun hc => ?_⟩
  have h1 : k = 1 := by
    rw [hk]
    exact_mod_cast hc.numComponentsB_univ_add_loops
  rw [main, h1]
  simp

end PD

end Diagram
