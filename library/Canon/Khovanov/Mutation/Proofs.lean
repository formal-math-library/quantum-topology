/-
Mutation invariance of mod 2 and of odd Khovanov homology: proofs.
-/
import Canon.Khovanov.Mutation.Statements
import Canon.Lemmas.Khovanov.HomologyEuler
import Canon.Lemmas.Khovanov.Mutation.Mutant
import Canon.Lemmas.Khovanov.Mutation.TurnedPairHomology
import Canon.Lemmas.Khovanov.Odd.TypeAssignments
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.StatementNotions.Mutation.BracketIso

/-!
# Proofs that Khovanov homologies do not change under mutation

Mutants are isotopic to links of space that differ by a half turn in the unit cylinder, and these
have diagrams that differ by turning a disc; for such diagrams the odd complexes are isomorphic
over every ring.  Over the field with two elements odd and even homology agree, and a knot may be
given either direction.  Over that field the bracket and the Lee homology depend only on the
dimensions of the homology.
-/

open scoped Manifold

namespace KhovanovB

/-- The mod 2 homologies of a knot and of a mutant, either with any direction, are isomorphic. -/
theorem nonempty_linearEquiv_of_mutant_or_reverse
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : K.IsMutant K' ∨ K.IsMutant K'.reverse)
    {D D' : Diagram.PD} {o : D.Orientation} {o' : D'.Orientation}
    (hD : D.IsDiagramOfSphere o K) (hD' : D'.IsDiagramOfSphere o' K') (i j : ℤ) :
    Nonempty (homology (ZMod 2) D o i j ≃ₗ[ZMod 2] homology (ZMod 2) D' o' i j) := by
  rcases h with h | h
  · obtain ⟨M, M', hK, hK', ⟨T⟩⟩ := h.exists_turnedPair
    exact T.nonempty_evenHomologyEquiv hK hK' (ZMod 2) (by decide) hD hD' i j
  · obtain ⟨M, M', hK, hK', ⟨T⟩⟩ := h.exists_turnedPair
    obtain ⟨o'', ho⟩ := Diagram.PD.Orientation.exists_reverse o'
    obtain ⟨e⟩ :=
      T.nonempty_evenHomologyEquiv hK hK' (ZMod 2) (by decide) hD (hD'.reverse ho) i j
    obtain ⟨f⟩ := nonempty_linearEquiv_of_isDiagramOfSphere_knot (ZMod 2) hD' o'' i j
    exact ⟨e.trans f⟩

/-- The mod 2 homologies of a knot and of a knot related to it by mutation have the same
dimensions: a mutant gives two codes that differ by turning a disc with equal signs, whose odd
complexes are isomorphic, and odd and even homology agree where `2 = 0`. -/
theorem finrank_homology_eq_of_knot_mutant
    (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : K.IsMutant K' ∨ K.IsMutant K'.reverse ∨ K'.IsMutant K ∨ K'.IsMutant K.reverse)
    (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation)
    (hD : D.IsDiagramOfSphere o K) (hD' : D'.IsDiagramOfSphere o' K') (i j : ℤ) :
    Module.Finite (ZMod 2) (homology (ZMod 2) D o i j) ∧
      Module.Finite (ZMod 2) (homology (ZMod 2) D' o' i j) ∧
        Module.finrank (ZMod 2) (homology (ZMod 2) D o i j) =
          Module.finrank (ZMod 2) (homology (ZMod 2) D' o' i j) := by
  refine ⟨finiteDimensional_homology (ZMod 2) o i j,
    finiteDimensional_homology (ZMod 2) o' i j, ?_⟩
  rcases h with h | h | h | h
  · obtain ⟨e⟩ := nonempty_linearEquiv_of_mutant_or_reverse (Or.inl h) hD hD' i j
    exact e.finrank_eq
  · obtain ⟨e⟩ := nonempty_linearEquiv_of_mutant_or_reverse (Or.inr h) hD hD' i j
    exact e.finrank_eq
  · obtain ⟨e⟩ := nonempty_linearEquiv_of_mutant_or_reverse (Or.inl h) hD' hD i j
    exact e.finrank_eq.symm
  · obtain ⟨e⟩ := nonempty_linearEquiv_of_mutant_or_reverse (Or.inr h) hD' hD i j
    exact e.finrank_eq.symm

/-- **Wehrli's mutation theorem**, proved.

Route: homology over `𝔽₂` is compared as odd homology modulo 2: it does not depend on the
diagram (`KhovanovOdd.nonempty_homologyEquiv_of_isDiagramOfSphere`), a mutant is isotopic to a
turned pair (`Knot.Link.IsMutant.exists_turnedPair`), and such a pair has diagrams that differ by
turning a disc with equal signs (`Knot.TurnedPair.nonempty_evenHomologyEquiv`).  By delooping, with
powers of the sphere with three dots as coefficients, the formal bracket of a link diagram is the
constant complex of the code (`KhovanovB.Wehrli.nonempty_bracketIso`), and it and the Lee homology
are then fixed by the dimensions of the homology
(`KhovanovB.Wehrli.nonempty_homotopyEquiv_formalBracket`,
`KhovanovB.nonempty_leeHomologyIso_of_finrank_homology_eq`).  Departure: the source reduces all
mutations to crossed half turns about one axis and shows on the brackets of tangles, by their
invariance, their tensor products (both Bar-Natan's) and dots that migrate along an arc, that such a
turn changes nothing.  No tangle is taken here: the comparison of the odd complexes takes the place
of these results, and the bracket of the link is recovered from its homology. -/
theorem finrank_homology_eq_of_isMutant_proved :
    (∀ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation),
      D.IsDiagramOfSphere o L → D'.IsDiagramOfSphere o' L → ∀ i j : ℤ,
        Module.Finite (ZMod 2) (homology (ZMod 2) D o i j) ∧
          Module.finrank (ZMod 2) (homology (ZMod 2) D o i j) =
            Module.finrank (ZMod 2) (homology (ZMod 2) D' o' i j)) ∧
    (∀ (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      K.IsMutant K' ∨ K.IsMutant K'.reverse ∨ K'.IsMutant K ∨ K'.IsMutant K.reverse →
      ∀ (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation),
        D.IsDiagramOfSphere o K → D'.IsDiagramOfSphere o' K' → ∀ i j : ℤ,
          Module.finrank (ZMod 2) (homology (ZMod 2) D o i j) =
              Module.finrank (ZMod 2) (homology (ZMod 2) D' o' i j) ∧
            Nonempty (homology (ZMod 2) D o i j ≃ₗ[ZMod 2] homology (ZMod 2) D' o' i j)) ∧
    ∀ (n : ℕ) (L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      Wehrli.IsComponentPreservingMutant L L' →
      (∀ X X' : BarNatan.OrientedTangleDiagram [],
        X.toCode.1.IsDiagramOfSphere X.toCode.2 L → X'.toCode.1.IsDiagramOfSphere X'.toCode.2 L' →
          Nonempty (HomotopyEquiv (Wehrli.formalBracket X) (Wehrli.formalBracket X'))) ∧
      ∀ (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation),
        D.IsDiagramOfSphere o L → D'.IsDiagramOfSphere o' L' →
          (∀ i j : ℤ, Module.finrank (ZMod 2) (homology (ZMod 2) D o i j) =
            Module.finrank (ZMod 2) (homology (ZMod 2) D' o' i j)) ∧
          ∀ (σ : (Fin D.numCrossings → Bool) → Fin D.numCrossings → ℤ)
            (hσ : IsSignAssignment D σ)
            (σ' : (Fin D'.numCrossings → Bool) → Fin D'.numCrossings → ℤ)
            (hσ' : IsSignAssignment D' σ') (i : ℤ),
            Nonempty ((rankTwoComplex (0 : ZMod 2) 1 D o σ hσ).homology i ≅
              (rankTwoComplex (0 : ZMod 2) 1 D' o' σ' hσ').homology i) := by
  refine ⟨fun n L D D' o o' hD hD' i j => ⟨finiteDimensional_homology (ZMod 2) o i j, ?_⟩,
    fun K K' h D D' o o' hD hD' i j => ?_, fun n L L' h => ?_⟩
  · obtain ⟨ε, hε⟩ := OddKhovanov.exists_isAnticommuting (default : OddKhovanov.Arrows D)
    obtain ⟨ε', hε'⟩ := OddKhovanov.exists_isAnticommuting (default : OddKhovanov.Arrows D')
    obtain ⟨e⟩ := KhovanovOdd.nonempty_homology_linearEquiv_of_two_eq_zero
      (R := ZMod 2) (by decide) o default ε i j
    obtain ⟨e'⟩ := KhovanovOdd.nonempty_homology_linearEquiv_of_two_eq_zero
      (R := ZMod 2) (by decide) o' default ε' i j
    obtain ⟨f⟩ := KhovanovOdd.nonempty_homologyEquiv_of_isDiagramOfSphere (ZMod 2)
      (Knot.Link.IsotopicB.refl L) hD hD' hε hε' i j
    exact (e.symm.trans (f.trans e')).finrank_eq
  · obtain ⟨_, _, he⟩ := finrank_homology_eq_of_knot_mutant K K' h D D' o o' hD hD' i j
    exact ⟨he, ⟨LinearEquiv.ofFinrankEq _ _ he⟩⟩
  · obtain ⟨L₁, L₁', φ, a, h₁, ⟨hm, -⟩, h₂⟩ := h
    have hmut : L.IsMutant L' := ⟨L₁, L₁', φ, a, h₁, hm, h₂⟩
    obtain ⟨M, M', hK, hK', ⟨T⟩⟩ := hmut.exists_turnedPair
    have hrank : ∀ (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation),
        D.IsDiagramOfSphere o L → D'.IsDiagramOfSphere o' L' → ∀ i j : ℤ,
          Module.finrank (ZMod 2) (homology (ZMod 2) D o i j) =
            Module.finrank (ZMod 2) (homology (ZMod 2) D' o' i j) := by
      intro D D' o o' hD hD' i j
      obtain ⟨e⟩ := T.nonempty_evenHomologyEquiv hK hK' (ZMod 2) (by decide) hD hD' i j
      exact e.finrank_eq
    refine ⟨fun X X' hX hX' => ?_, fun D D' o o' hD hD' => ⟨hrank D D' o o' hD hD',
      fun σ hσ σ' hσ' i => ?_⟩⟩
    · exact Wehrli.nonempty_homotopyEquiv_formalBracket X X'
        (hrank _ _ _ _ hX hX')
    · exact nonempty_leeHomologyIso_of_finrank_homology_eq o o' (hrank D D' o o' hD hD') hσ hσ' i

/-- **Bloom's corollary for knots**, proved.

Route: as in the source this is the theorem on odd homology, read modulo 2.  A mutant is isotopic
to a turned pair (`Knot.Link.IsMutant.exists_turnedPair`), which has codes that differ by turning a
disc with equal signs (`Knot.TurnedPair.exists_codes`), and the odd homologies of these are
isomorphic (`Diagram.PD.DiscMutation.nonempty_homologyEquiv`).  From Ozsváth, Rasmussen and Szabó:
signs for the cube exist (`OddKhovanov.exists_isAnticommuting`), the odd homology does not depend on
the diagram (`KhovanovOdd.nonempty_homologyEquiv_of_isDiagramOfSphere`), and modulo 2 it is the even
one (`KhovanovOdd.nonempty_homology_linearEquiv_of_two_eq_zero`).

Departures: the source's propositions that the linking matrix of a resolution with one circle
determines the reduced complex are replaced by
`KhovanovOdd.nonempty_homologyEquiv_of_arrowKernel`, where the kernels of the arrows, compared
through the colours of the regions, determine the homology; reduced homology is not used. -/
theorem nonempty_homology_linearEquiv_of_isMutant_proved
    (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (h : K.IsMutant K' ∨ K.IsMutant K'.reverse)
    (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation)
    (hD : D.IsDiagramOfSphere o K) (hD' : D'.IsDiagramOfSphere o' K') (i j : ℤ) :
    Nonempty (homology (ZMod 2) D o i j ≃ₗ[ZMod 2] homology (ZMod 2) D' o' i j) :=
  nonempty_linearEquiv_of_mutant_or_reverse h hD hD' i j

end KhovanovB

namespace OddKhovanov

/-- **Odd Khovanov homology is mutation invariant**, proved.

Route: a mutant is isotopic to a turned pair in space (`Knot.Link.IsMutant.exists_turnedPair`),
which in general position gives codes that differ by turning a disc with equal signs
(`Knot.TurnedPair.exists_codes`); their complexes are isomorphic
(`Diagram.PD.DiscMutation.nonempty_homologyEquiv`).  From the paper of Ozsváth, Rasmussen and
Szabó: signs of types X and Y make the faces anticommute
(`OddKhovanov.isAnticommuting_of_isTypeXAssignment_or_isTypeYAssignment`), and neither they nor the
arrows nor the diagram change the homology
(`KhovanovOdd.nonempty_homologyEquiv_of_isDiagramOfSphere`).

Departures: Propositions 4 and 5 with Lemma 6 (the linking matrix of a one-circle resolution of a
connected diagram determines the reduced complex) and the splitting (1) of the unreduced homology
are not used; instead the relations between the arrows of every state are compared through a
checkerboard colouring (`KhovanovOdd.nonempty_homologyEquiv_of_arrowKernel`). -/
theorem nonempty_homology_addEquiv_of_isMutant_proved {n : ℕ}
    (L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : L.IsMutant L') (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation)
    (hD : D.IsDiagramOfSphere o L) (hD' : D'.IsDiagramOfSphere o' L')
    (a : Arrows D) (a' : Arrows D') (ε : Edge D → ℤˣ) (ε' : Edge D' → ℤˣ)
    (hε : IsTypeXAssignment a ε ∨ IsTypeYAssignment a ε)
    (hε' : IsTypeXAssignment a' ε' ∨ IsTypeYAssignment a' ε') (i j : ℤ) :
    Nonempty (homology ℤ D o a ε i j ≃+ homology ℤ D' o' a' ε' i j) := by
  obtain ⟨M, M', hK, hK', ⟨T⟩⟩ := h.exists_turnedPair
  obtain ⟨e⟩ := T.nonempty_oddHomologyEquiv hK hK' ℤ hD hD'
    (isAnticommuting_of_isTypeXAssignment_or_isTypeYAssignment hε)
    (isAnticommuting_of_isTypeXAssignment_or_isTypeYAssignment hε') i j
  exact ⟨e.toAddEquiv⟩

end OddKhovanov
