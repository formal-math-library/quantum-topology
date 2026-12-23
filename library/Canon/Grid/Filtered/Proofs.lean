/-
Proof of the invariance of the grid complex up to filtered quasi-isomorphism.
-/
import Canon.Grid.Filtered.Statements
import Canon.Lemmas.Grid.FilteredMoves
import Canon.Lemmas.Grid.LabelledCromwell
import Canon.Lemmas.Grid.MoveInvariantGlue

/-!
# Invariance of the grid complex up to filtered quasi-isomorphism: proof

The statement is `Grid.Diagram.filteredQuasiIsomorphic_of_presentsAt` (Theorem 1.2 of Manolescu,
Ozsváth, Szabó and Thurston).  Two grid diagrams of one link with numbered components are joined
by grid moves that keep track of the components (`Grid.Diagram.lMoveEquiv_of_presentsAt`), and
every such move gives a quasi-isomorphism of the filtered grid complexes, the marked columns and
the numbering of the components being carried along
(`Grid.Diagram.isMoveInvariant_filteredEquiv`, `Grid.Diagram.IsMoveInvariant.of_lMoveEquiv`).
-/

open scoped Manifold

namespace Grid

namespace Diagram

/-- Invariance of the grid complex up to filtered quasi-isomorphism
(`Grid.Diagram.filteredQuasiIsomorphic_of_presentsAt`).

Route: the published proof (Section 3.3 over the field with two elements, Section 4.2 with signs)
cites Cromwell's theorem, the remarks on cyclic permutations, commutation invariance
(Proposition 3.2, with signs Lemma 4.23 and Proposition 4.24) and stabilization invariance
(Proposition 3.8, with signs Lemmas 4.26 and 4.31); the statement also rests on the
independence of the sign assignment (Theorem 4.2) and of the `O` chosen on each component
(Lemma 2.11, Proposition 2.12 and Lemma 4.21).
Cromwell's theorem is used with numbered components, `Grid.Diagram.lMoveEquiv_of_presentsAt`:
the two diagrams are joined by grid moves that carry a labelling of the columns by the numbers
of the components.  The conclusion of the statement for marked diagrams is the relation
`Grid.Diagram.FilteredEquiv`, symmetric and transitive
(`Grid.FilteredQuasiIsomorphicAlong.symm`, `Grid.FilteredQuasiIsomorphicAlong.trans`), and
every labelled move preserves it (`Grid.Diagram.isMoveInvariant_filteredEquiv`,
`Grid.Diagram.IsMoveInvariant.of_lMoveEquiv`):
the uniqueness of sign assignments gives `Grid.Diagram.filteredEquiv_of_isSignFunction`;
a cyclic permutation is `Grid.Diagram.filteredEquiv_of_finCycle`; Lemma 4.23 and
Proposition 4.24 are `Grid.Diagram.filteredEquiv_of_swap` for two columns, through the signed
count of all pentagons `Grid.Diagram.commPent`, an anti-chain map
(`Grid.Diagram.rectOp_comp_commPent`), and `Grid.Diagram.IsMoveInvariant.of_rowSwap` for two
rows, by transposition (`Grid.Diagram.filteredEquiv_of_transpose`); stabilization invariance is
`Grid.Diagram.filteredEquiv_of_stabilizationX` next to an `X` and
`Grid.Diagram.IsMoveInvariant.of_stabilization` in general; Lemmas 2.11 and 4.21 give
`Grid.Diagram.filteredEquiv_of_comp_eq`, the independence of the `O` chosen on each component,
from the homotopy that counts the rectangles through an `X`
(`Grid.Diagram.exists_differential_homotopy_of_isSignFunction`).  The differential of the
statement is the signed count of rectangles of these lemmas, for a sign assignment by
`Grid.Diagram.gridDifferential_sign` and over the field with two elements by
`Grid.Diagram.gridDifferential_of_two_eq_zero`.
A comparison along the renamings of the variables gives a quasi-isomorphism over the polynomial
ring in `l` variables by `Grid.FilteredQuasiIsomorphicAlong.restrictScalars`.
Departures: Lemma 3.6 of the source, by which a filtered chain map that is an isomorphism on the
homology of the associated graded objects is a filtered quasi-isomorphism, is proved for
complexes with a basis of bihomogeneous generators (`FilteredBasis.quasiIso_level_of_graded`,
through the mapping cone and an induction on the Alexander multi-degrees) and is used for the
commutation as well as for the stabilization (`Grid.Diagram.filteredEquiv_of_gradedQuasiIso`):
the parts of the maps that preserve the Alexander gradings are the maps of the associated graded
complexes treated in the proof of the invariance of the homology groups, namely the count of the
pentagons without `X`, a homotopy equivalence through the counts of hexagons
(`Grid.Diagram.commPent'_comp_commPent`, `Grid.Diagram.commPent_comp_commPent'`), and the
stabilization maps (`Grid.Diagram.StabX.signedStabOne`, `Grid.Diagram.StabX.signedStabTwo`), so
that no homotopy inverse of the filtered pentagon map is needed, in place of the chain homotopy
equivalence of Proposition 3.2.
The commutation of two rows is reduced to that of two columns by the transposition, under which
the grid complex becomes the grid complex with every variable negated
(`Grid.FilteredQuasiIsomorphicAlong.of_negVars`).  For the choice of the `O`s, the two actions
of the polynomial ring are compared on the complex of triples `(x, z, w)` with differential
`(∂x, ∂z, x - z - ∂w)` (`Grid.PathObject`,
`Grid.FilteredQuasiIsomorphicAlong.of_homotopy_update`),
one component at a time.  For the stabilization, in place of the source's mapping cone `C'` and
of its map `F` counting the domains of types `L` and `R`, the grid complexes of the diagram and
of the stabilized diagram are compared directly (`Grid.Diagram.StabX.filteredEquiv`): the empty
rectangles of the stabilized diagram are sorted by their multiplicities at the four cells of the
new `2 × 2` block (`Grid.Diagram.stabOp`), and the filtered map is, in one of the two patterns
of the block, the count of the rectangles through the new `X` followed by the projection
`Grid.Diagram.stabProj`, and in the other the embedding `Grid.Diagram.stabEmbed`, each corrected
by a finite geometric series of pairs of rectangles through the block
(`Grid.Diagram.filteredStabProj`, `Grid.Diagram.filteredStabEmbed`; they commute with the
differentials up to sign by `Grid.StabBlockOne.comp_differential` and
`Grid.StabBlockTwo.differential_comp`, and the series are finite by
`Grid.Diagram.exists_pow_comp_stabOp_eq_zero`); an empty rectangle of the original diagram
through the split cell is the juxtaposition of three empty rectangles of the stabilized diagram
(`Grid.Diagram.StabX.stabOp_comp_stabEmbed_of_blockOne`,
`Grid.Diagram.StabX.stabOp_comp_stabEmbed_of_blockTwo`), and the signs of the two diagrams are
related in the manner of Lemma 4.26, the sign of such a rectangle being minus the product of the
signs of the three (`Grid.exists_signAssignment_isSignRestriction_three`); a stabilization not
next to an `X` is reduced to this case by commutations and cyclic permutations. -/
theorem filteredQuasiIsomorphic_of_presentsAt_proved {n n' l : ℕ}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l)
    (G : Diagram n) (G' : Diagram n') (start : Fin l → Fin n) (start' : Fin l → Fin n')
    (hG : G.PresentsAt start K) (hG' : G'.PresentsAt start' K)
    (e : G.Component ≃ Fin l) (he : ∀ i, e (G.comp (start i)) = i)
    (e' : G'.Component ≃ Fin l) (he' : ∀ i, e' (G'.comp (start' i)) = i) :
    (∀ (S : SignAssignment n) (S' : SignAssignment n'),
      FilteredQuasiIsomorphic (fun i : Fin l => Pi.single i (1 : ℚ))
        (G.markedGridComplex ℤ S.sign start e).2.1 (G.markedGridComplex ℤ S.sign start e).2.2
        (G.markedGridComplex ℤ S.sign start e).1
        (G'.markedGridComplex ℤ S'.sign start' e').2.1
        (G'.markedGridComplex ℤ S'.sign start' e').2.2
        (G'.markedGridComplex ℤ S'.sign start' e').1) ∧
      FilteredQuasiIsomorphic (fun i : Fin l => Pi.single i (1 : ℚ))
        (G.markedGridComplex (ZMod 2) (fun _ => 1) start e).2.1
        (G.markedGridComplex (ZMod 2) (fun _ => 1) start e).2.2
        (G.markedGridComplex (ZMod 2) (fun _ => 1) start e).1
        (G'.markedGridComplex (ZMod 2) (fun _ => 1) start' e').2.1
        (G'.markedGridComplex (ZMod 2) (fun _ => 1) start' e').2.2
        (G'.markedGridComplex (ZMod 2) (fun _ => 1) start' e').1 := by
  have hnext : ∀ {m : ℕ} (D : Diagram m) (c : Fin m), D.comp (D.next c) = D.comp c := by
    intro m D c
    exact Quotient.sound ((Equiv.Perm.SameCycle.refl _ _).apply_left)
  have h := lMoveEquiv_of_presentsAt K G G' start start' hG hG'
    (fun c => e (G.comp c)) (fun c => e' (G'.comp c))
    (fun c => by rw [hnext]) he (fun c => by rw [hnext]) he'
  have e2 : ∀ {m : ℕ} (D : Diagram m),
      D.gridDifferential (ZMod 2) (fun _ => 1) = D.differential (ZMod 2) (fun _ => 1) :=
    fun D => D.gridDifferential_of_two_eq_zero (ZMod 2) _ (by decide)
  refine ⟨fun S S' => ?_, ?_⟩
  · let := (MvPolynomial.rename start :
      MvPolynomial (Fin l) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ).toRingHom.toAlgebra
    let := (MvPolynomial.rename start' :
      MvPolynomial (Fin l) ℤ →ₐ[ℤ] MvPolynomial (Fin n') ℤ).toRingHom.toAlgebra
    refine FilteredQuasiIsomorphicAlong.restrictScalars (u := start) (u' := start')
      (A := Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) ℤ)
      (B := Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') ℤ)
      (levelA := fun s => G.alexanderFiltration ℤ fun c => s (e c))
      (levelB := fun s => G'.alexanderFiltration ℤ fun c => s (e' c))
      rfl rfl ?_
    rw [G.gridDifferential_sign ℤ S, G'.gridDifferential_sign ℤ S']
    exact (isMoveInvariant_filteredEquiv ℤ).of_lMoveEquiv h e (fun _ => rfl) e' (fun _ => rfl)
      start he start' he' (S.isSignFunction ℤ) (S'.isSignFunction ℤ)
  · let := (MvPolynomial.rename start :
      MvPolynomial (Fin l) (ZMod 2) →ₐ[ZMod 2]
        MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
    let := (MvPolynomial.rename start' :
      MvPolynomial (Fin l) (ZMod 2) →ₐ[ZMod 2]
        MvPolynomial (Fin n') (ZMod 2)).toRingHom.toAlgebra
    refine FilteredQuasiIsomorphicAlong.restrictScalars (u := start) (u' := start')
      (A := Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2))
      (B := Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') (ZMod 2))
      (levelA := fun s => G.alexanderFiltration (ZMod 2) fun c => s (e c))
      (levelB := fun s => G'.alexanderFiltration (ZMod 2) fun c => s (e' c))
      rfl rfl ?_
    rw [e2 G, e2 G']
    exact (isMoveInvariant_filteredEquiv (ZMod 2)).of_lMoveEquiv h e (fun _ => rfl) e'
      (fun _ => rfl) start he start' he'
      (isSignFunction_of_two_eq_zero (by decide) _) (isSignFunction_of_two_eq_zero (by decide) _)

end Diagram

end Grid
