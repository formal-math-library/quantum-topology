/-
Invariance of the link homology of the universal rank two Frobenius system: proof.
-/
import Canon.Khovanov.RankTwoComplex.Statements
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Khovanov.RankTwoHomologyInternal
import Canon.Lemmas.Khovanov.RankTwoHomologyPart
import Canon.Lemmas.Khovanov.RankTwoInvariance
import Canon.Lemmas.Khovanov.RankTwoSignIso
import Canon.Lemmas.Khovanov.SignAssignmentOrder
import Canon.Lemmas.Reidemeister.Assembly

/-!
# Proof of the invariance of the link homology of the universal rank two system

Two sign assignments of one cube differ by signs of the states, so their complexes are
isomorphic.  Two diagrams of isotopic oriented links are joined by a chain of relabellings and
oriented Reidemeister moves through planar codes, and each step changes the complex of graded
modules by a homotopy equivalence that keeps the quantum degree.
-/

open CategoryTheory

open scoped Manifold

namespace KhovanovB

open RankTwo

attribute [local instance 2000] chartedSpaceSelf

/-- The variable `h` of `ℤ[h, t]` has degree `2`. -/
theorem X_zero_mem_universalGrading :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ∈ universalGrading 2 :=
  MvPolynomial.isWeightedHomogeneous_X ℤ _ 0

/-- The variable `t` of `ℤ[h, t]` has degree `4`. -/
theorem X_one_mem_universalGrading :
    (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ∈ universalGrading 4 :=
  MvPolynomial.isWeightedHomogeneous_X ℤ _ 1

/-- **Invariance of the link homology of Khovanov's universal system `F₅`**, proved.

Route: for each order of the crossings the signs are a sign assignment, as one reads the standard
signs through the order; two assignments differ by a sign at each vertex, which gives the
isomorphism (`KhovanovB.RankTwo.nonempty_rankTwoGradedComplexIso_of_signs`).  A diagram of a link
isotopic to `L` is a diagram of `L`, and two diagrams of one oriented link are joined by a chain
of relabellings and oriented Reidemeister moves through planar codes (Reidemeister's theorem,
`Diagram.PD.IsDiagramOf.planarChain`).  Along the chain the complexes are homotopy equivalent
(`KhovanovB.RankTwo.nonempty_homotopyEquiv_of_planarChain`), by one lemma for each move:
`KhovanovB.RankTwo.cubesEquivalent_of_addsOrientedCurl`,
`KhovanovB.RankTwo.cubesEquivalent_of_addsOrientedBigon` and
`KhovanovB.RankTwo.cubesEquivalent_of_flipsOrientedTriangle`.  The homology is the sum of its parts
of one degree as the differential keeps the degree, and the homotopy equivalence carries part
onto part.
Departures: the source takes the invariance from Bar-Natan's complexes of tangles and dotted
surfaces.  His relations between surfaces, his composition of tangles and his cone lemma for the
third move are not used; in their place each move is treated in the whole cube of resolutions, by
cancelling pairs of generators joined by the entries `1` and `-1`
(`KhovanovB.RankTwo.isHomotopyEquivalent_of_matching` and, for the third move,
`GradedMatrix.IsHomotopyEquivalent.of_sign_matchings`). -/
theorem nonempty_homotopyEquiv_rankTwoGradedComplex_proved :
    ∃ (hh : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ∈ universalGrading 2)
      (ht : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ∈ universalGrading 4),
      (∀ (D : Diagram.PD) (o : D.Orientation),
        (∀ π : Equiv.Perm (Fin D.numCrossings),
          IsSignAssignment D fun (s : Fin D.numCrossings → Bool) (c : Fin D.numCrossings) =>
            (-1 : ℤ) ^ (Finset.univ.filter fun k => π k < π c ∧ s k = true).card) ∧
        ∀ (σ σ' : (Fin D.numCrossings → Bool) → Fin D.numCrossings → ℤ)
          (hσ : IsSignAssignment D σ) (hσ' : IsSignAssignment D σ'),
          Nonempty (rankTwoGradedComplex _ _ universalGrading hh ht D o σ hσ ≅
            rankTwoGradedComplex _ _ universalGrading hh ht D o σ' hσ')) ∧
      ∀ (n : ℕ) (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n), L.IsotopicB L' →
        ∀ (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation),
          D.IsDiagramOf o L → D'.IsDiagramOf o' L' →
          ∀ (σ : (Fin D.numCrossings → Bool) → Fin D.numCrossings → ℤ)
            (σ' : (Fin D'.numCrossings → Bool) → Fin D'.numCrossings → ℤ)
            (hσ : IsSignAssignment D σ) (hσ' : IsSignAssignment D' σ'),
            Nonempty (HomotopyEquiv (rankTwoGradedComplex _ _ universalGrading hh ht D o σ hσ)
              (rankTwoGradedComplex _ _ universalGrading hh ht D' o' σ' hσ')) ∧
            ∀ i : ℤ,
              DirectSum.IsInternal (fun j : ℤ =>
                rankTwoHomologyPart _ _ universalGrading hh ht D o σ hσ i j) ∧
              ∃ e : (rankTwoComplex (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1)
                    D o σ hσ).homology i ≃ₗ[MvPolynomial (Fin 2) ℤ]
                  (rankTwoComplex (MvPolynomial.X 0) (MvPolynomial.X 1) D' o' σ' hσ').homology i,
                ∀ j : ℤ, (rankTwoHomologyPart _ _ universalGrading hh ht D o σ hσ i j).map
                    e.toLinearMap.toAddMonoidHom =
                  rankTwoHomologyPart _ _ universalGrading hh ht D' o' σ' hσ' i j := by
  refine ⟨X_zero_mem_universalGrading, X_one_mem_universalGrading, fun D o =>
    ⟨isSignAssignment_of_order D, fun σ σ' hσ hσ' =>
      nonempty_rankTwoGradedComplexIso_of_signs universalGrading _ _ o hσ hσ'⟩, ?_⟩
  intro n L L' hLL' D D' o o' hD hD' σ σ' hσ hσ'
  -- a diagram of a link isotopic to `L` is a diagram of `L`
  obtain ⟨P', hP', K', hK', hPK'⟩ := hD'
  have hD'L : D'.IsDiagramOf o' L := ⟨P', hP', K', hLL'.trans hK', hPK'⟩
  obtain ⟨q⟩ := nonempty_homotopyEquiv_of_planarChain (𝒜 := universalGrading)
    X_zero_mem_universalGrading X_one_mem_universalGrading hσ hσ' (hD.planarChain hD'L)
  exact ⟨⟨q⟩, fun i =>
    ⟨isInternal_rankTwoHomologyPart universalGrading _ _ D o σ hσ i,
      exists_homologyEquiv_map_part universalGrading _ _ q i⟩⟩

end KhovanovB
