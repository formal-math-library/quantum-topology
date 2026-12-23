import Canon.Grid.MinusHomology.Statements
import Canon.Lemmas.Grid.LabelledCromwell
import Canon.Lemmas.Grid.MarkedMinusHomology
import Canon.Lemmas.Grid.MinusHatInvariant

/-!
# Invariance of the minus and hat versions of grid homology: proof

The statement is `Grid.Diagram.minusHomology_addEquiv_of_presentsAt`.  Two grid diagrams of one
link with numbered components are joined by grid moves that keep track of the components
(`Grid.Diagram.lMoveEquiv_of_presentsAt`), and every such move preserves the minus and the hat
homology, the marked columns and the numbering of the components being carried along
(`Grid.Diagram.isMoveInvariant_minusHatEquiv`, `Grid.Diagram.IsMoveInvariant.of_lMoveEquiv`).
The isomorphism of the minus homologies so obtained is additive and commutes with the variables
of the chosen `O`s, so it is linear over their polynomial ring
(`Grid.Diagram.markedLinearEquiv`).
-/

open scoped Manifold

namespace Grid

namespace Diagram

/-- Invariance of the minus and hat versions of grid homology
(`Grid.Diagram.minusHomology_addEquiv_of_presentsAt`).

Route: the published proof (end of Section 4.2) calls the result a formal consequence of Theorem
1.2, whose proof cites Cromwell's theorem, the uniqueness of sign assignments (Theorem 4.2),
commutation invariance (Proposition 4.24) and stabilization invariance (Lemma 4.31 with the proof of
Proposition 3.8), and for the choice of the `O`s Lemma 4.21. Cromwell's theorem is used with
numbered components, `Grid.Diagram.lMoveEquiv_of_presentsAt`: the two diagrams are joined by grid
moves that carry a labelling of the columns by the numbers of the components; it is proved from
Markov's theorem with numbered components (`Braid.lMarkovEquiv_of_isotopic_closedBraids`), the
closed braid of a grid diagram (`Grid.Diagram.exists_isClosedBraidFrom_isotopic`) and the passage
from labelled Markov moves to labelled grid moves (`Grid.Diagram.lMoveEquiv_of_lMarkovEquiv`).  Each
move preserves the relation `Grid.Diagram.MinusHatEquiv`, the conclusion of the statement for marked
diagrams with the isomorphism of modules written as an additive isomorphism that commutes with the
variables of the marked columns: the relation is invariant under the grid moves
(`Grid.Diagram.isMoveInvariant_minusHatEquiv`), and such a relation holds between diagrams joined by
labelled grid moves (`Grid.Diagram.IsMoveInvariant.of_lMove`,
`Grid.Diagram.IsMoveInvariant.of_lMoveEquiv`).  An additive isomorphism that commutes with the
marked variables is linear over the polynomial ring in these variables
(`Grid.Diagram.markedLinearEquiv`, `Grid.Diagram.map_markedLinearEquiv`). The uniqueness of sign
assignments is `Grid.SignAssignment.exists_gauge`; it gives
`Grid.Diagram.minusHatEquiv_of_isSignFunction`; a cyclic permutation is
`Grid.Diagram.minusHatEquiv_of_finCycle`; Proposition 4.24 is `Grid.Diagram.minusHatEquiv_of_swap`
for two columns, from the signed pentagon maps `Grid.Diagram.commPent`, `Grid.Diagram.commPent'` and
the hexagon homotopies (`Grid.Diagram.commPent'_comp_commPent`,
`Grid.Diagram.commPent_comp_commPent'`), and `Grid.Diagram.IsMoveInvariant.of_rowSwap` for two rows,
by transposition (`Grid.Diagram.minusHatEquiv_transpose`); stabilization invariance is
`Grid.Diagram.minusHatEquiv_of_stabilizationX` next to an `X` and
`Grid.Diagram.IsMoveInvariant.of_stabilization` in general; Lemma 4.21 gives
`Grid.Diagram.minusHatEquiv_of_comp_eq`, the independence of the `O` chosen on each component.
Departures: Theorem 1.2, the invariance of the filtered complex
(`Grid.Diagram.filteredQuasiIsomorphic_of_presentsAt`), is not used.  The steps of its proof are
carried out on the associated graded complexes, which is all that the statement concerns.  A map of
these complexes that is bijective on homology, respects the marked variables and the bidegrees gives
both conclusions by `Grid.Diagram.minusHatEquiv_of_quasiIso`: the hat version is reached by setting
the marked variables to zero one at a time (`MonomialGenerators.quasiIsoOn_killVars_comp`, resting
on the relative five lemma `SubquotientHomology.QuasiIsoOn.quotient`) in place of the source's
mapping cones.  For the stabilization, in place of the source's map `F` to the mapping cone of `U₁ -
U₂` and of its domains of types `L` and `R`, the chains of the diagram are embedded among those of
the stabilized diagram (followed, in one of the two patterns of the new `2 × 2` block, by the count
of the rectangles through the new `X`), and this map is shown to be bijective on homology by
explicit homotopies (`Grid.Diagram.StabX.signedStabOne`, `Grid.Diagram.StabX.signedStabTwo`,
`Grid.Diagram.StabX.minusHatEquiv`); a stabilization not next to an `X` is reduced to this case by
commutations and cyclic permutations. -/
theorem minusHomology_addEquiv_of_presentsAt_proved {n n' l : ℕ}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l)
    (G : Diagram n) (G' : Diagram n') (start : Fin l → Fin n) (start' : Fin l → Fin n')
    (hG : G.PresentsAt start K) (hG' : G'.PresentsAt start' K)
    (e : G.Component ≃ Fin l) (he : ∀ i, e (G.comp (start i)) = i)
    (e' : G'.Component ≃ Fin l) (he' : ∀ i, e' (G'.comp (start' i)) = i)
    (S : SignAssignment n) (S' : SignAssignment n') :
    (∃ Φ : G.markedMinusHomology ℤ S.sign start ≃ₗ[MvPolynomial (Fin l) ℤ]
        G'.markedMinusHomology ℤ S'.sign start',
      ∀ (d : ℤ) (s : Fin l → ℚ),
        (G.minusHomologyPiece ℤ S.sign d (fun c => s (e c))).map Φ.toAddMonoidHom =
          G'.minusHomologyPiece ℤ S'.sign d (fun c => s (e' c))) ∧
    ∀ (d : ℤ) (s : Fin l → ℚ),
      Nonempty (G.gridHomology ℤ S.sign (Finset.univ.image start) d (fun c => s (e c)) ≃+
        G'.gridHomology ℤ S'.sign (Finset.univ.image start') d (fun c => s (e' c))) := by
  have hnext : ∀ {m : ℕ} (D : Diagram m) (c : Fin m), D.comp (D.next c) = D.comp c := by
    intro m D c
    exact Quotient.sound ((Equiv.Perm.SameCycle.refl _ _).apply_left)
  have h := lMoveEquiv_of_presentsAt K G G' start start' hG hG'
    (fun c => e (G.comp c)) (fun c => e' (G'.comp c))
    (fun c => by rw [hnext]) he (fun c => by rw [hnext]) he'
  obtain ⟨⟨Φ, hΦ, hpiece⟩, hhat⟩ :=
    (isMoveInvariant_minusHatEquiv ℤ).of_lMoveEquiv h e (fun _ => rfl) e' (fun _ => rfl)
      start he start' he' (S.isSignFunction ℤ) (S'.isSignFunction ℤ)
  -- an additive isomorphism that commutes with the chosen variables is linear over their ring
  exact ⟨⟨markedLinearEquiv Φ hΦ, fun d s => (map_markedLinearEquiv Φ hΦ _).trans (hpiece d s)⟩,
    hhat⟩

end Diagram

end Grid
