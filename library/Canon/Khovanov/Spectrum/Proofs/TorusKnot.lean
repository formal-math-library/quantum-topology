/-
Proof of the theorem on the second Steenrod square of the torus knot T(3, 4).
-/
import Canon.Bridge.Proofs.LinkHomology.Square
import Canon.Bridge.Proofs.LinkHomology.TorusKnotSquare
import Canon.Khovanov.Spectrum.Statements
import Canon.Lemmas.Khovanov.SpectrumCohomologyVertex
import Canon.Lemmas.Khovanov.SpectrumExists
import Canon.Lemmas.Khovanov.SpectrumSteenrod

/-!
# The second Steenrod square of the torus knot `T(3, 4)`

* `KhovanovB.exists_sq_two_ne_zero_torusKnot_three_four_proved`: in the quantum grading eleven
  the square `Sq²` from the degree two is not zero, so the spectrum is no wedge of Moore spectra.
-/

open scoped Manifold

open CategoryTheory

namespace KhovanovB

-- `ZMod 2` as a commutative ring, as in the statement: the field structure is not found first.
attribute [local instance high] ZMod.commRing CommSemiring.toSemiring CommRing.toCommSemiring
  CommRing.toRing

/-- The standard diagram of `T(3, 4)` has a Khovanov spectrum in the quantum grading `11` whose
`Sq²` from the degree `2` is not zero. -/
theorem exists_isSpectrum_sq_two_ne_zero :
    ∃ X, IsSpectrum Diagram.PD.torusThreeFour Diagram.PD.torusThreeFourOrientation {11} X ∧
      Topology.FormalSuspension.sq 2 X 2 ≠ 0 := by
  obtain ⟨F, hF⟩ := exists_isBurnsideFunctor Diagram.PD.torusThreeFour
    Diagram.PD.torusThreeFourOrientation {11}
  obtain ⟨R⟩ := Burnside.nonempty_spatialRefinement (Burnside.chainLengthLE_cube _) F
    (Canon.LinkDiagram.torusThreeFour.numCrossings + 1) (Nat.le_succ _)
  refine ⟨_, ⟨F, hF, _, R, rfl⟩, Burnside.SpatialRefinement.sq_two_realization_ne_zero R
    (m := 2 + (Canon.LinkDiagram.torusThreeFour.numCrossings + 1)) le_self_add ?_
    (hF.hasSquare_torusThreeFour (Nat.lt_succ_self _) R.toCubeRefinement)⟩
  have h0 : (Finset.univ.filter fun c : Fin Diagram.PD.torusThreeFour.numCrossings =>
      Diagram.PD.torusThreeFour.sign Diagram.PD.torusThreeFourOrientation c = -1).card = 0 :=
    (Diagram.PD.card_sign_eq_neg_one_ofLinkOrientation _ _).trans
      Canon.LinkDiagram.numNegative_torusThreeFour
  show _ + (_ + -((_ : ℕ) : ℤ)) = (2 : ℤ)
  rw [h0]
  simp [Burnside.SpatialRefinement.realization]

/-- Proof of `KhovanovB.exists_sq_two_ne_zero_torusKnot_three_four`.

Route: as in the source, the value of the square on one diagram and the vanishing of the square on
wedges of Moore spaces. Every diagram has a spectrum (`KhovanovB.exists_isSpectrum`), and its
cohomology is Khovanov homology over any ring
(`KhovanovB.IsSpectrum.nonempty_reducedCohomology_linearEquiv_homology`). The code of the standard
diagram of `T(3, 4)` with eight crossings is a diagram of the torus knot
(`Diagram.PD.isDiagramOfSphere_torusThreeFour`); for the entry of Table 1, on one of its spectra
in the quantum grading `11` the square from the degree `2` is not zero
(`KhovanovB.exists_isSpectrum_sq_two_ne_zero`).

Departure: the source computes this entry by machine with its combinatorial formula (Theorem 2),
which is not used. Here the spatial refinement is compared with a refinement of a subquotient of
the Khovanov functor by constant nested intervals, on which the cup-`i` square of a cocycle is
evaluated on straight simplices, and the cup products are Steenrod's
(`Burnside.SpatialRefinement.sq_two_realization_ne_zero`).

The squares of the spectra of the diagrams of one link agree, which is the invariance of Corollary
2.11 (`KhovanovB.IsSpectrum.sq_ne_zero_of_isDiagramOfSphere`). Of Corollary 4.4 only the half that
the source applies is needed, without its conditions on the homology: the square of a wedge of
Moore spaces vanishes (`KhovanovB.IsSpectrum.sq_two_eq_zero_of_stablyEquivalent_mooreWedge`). -/
theorem exists_sq_two_ne_zero_torusKnot_three_four_proved :
    (∃ (D : Diagram.PD) (o : D.Orientation),
      D.IsDiagramOfSphere o (Knot.torusKnot 3 4 (by decide))) ∧
    (∃ i : ℤ, ∀ (D : Diagram.PD) (o : D.Orientation),
      D.IsDiagramOfSphere o (Knot.torusKnot 3 4 (by decide)) →
        (∃ X, IsSpectrum D o {11} X) ∧
        ∀ X, IsSpectrum D o {11} X →
          Nonempty (X.reducedCohomology (ZMod 2) (ZMod 2) i ≃ₗ[ZMod 2]
            homology (ZMod 2) D o i 11) ∧
          Nonempty (X.reducedCohomology (ZMod 2) (ZMod 2) (i + 2) ≃ₗ[ZMod 2]
            homology (ZMod 2) D o (i + 2) 11) ∧
          Topology.FormalSuspension.sq 2 X i ≠ 0) ∧
    ∀ (D : Diagram.PD) (o : D.Orientation),
      D.IsDiagramOfSphere o (Knot.torusKnot 3 4 (by decide)) →
        ∀ X, IsSpectrum D o {11} X →
          ¬ ∃ (ι : Type) (M : ι → PointedTopCat.{0}) (c : Limits.Cofan M)
            (_ : Limits.IsColimit c) (d : ℤ),
            (∀ a, ∃ (G : Type) (_ : AddCommGroup G) (n : ℕ),
              Topology.IsMooreSpace G n (M a).right) ∧
            X.StablyEquivalent ⟨c.pt, d⟩ := by
  obtain ⟨X₀, hX₀, hne⟩ := exists_isSpectrum_sq_two_ne_zero
  have hD₀ := Diagram.PD.isDiagramOfSphere_torusThreeFour
  have key : ∀ (D : Diagram.PD) (o : D.Orientation),
      D.IsDiagramOfSphere o (Knot.torusKnot 3 4 (by decide)) →
        ∀ X, IsSpectrum D o {11} X → Topology.FormalSuspension.sq 2 X 2 ≠ 0 :=
    fun _ _ hD _ hX => hX₀.sq_ne_zero_of_isDiagramOfSphere hX hD₀ hD hne
  refine ⟨⟨_, _, hD₀⟩, ⟨2, fun D o hD => ⟨exists_isSpectrum D o {11}, fun X hX =>
    ⟨hX.nonempty_reducedCohomology_linearEquiv_homology (ZMod 2) 2,
      hX.nonempty_reducedCohomology_linearEquiv_homology (ZMod 2) (2 + 2), key D o hD X hX⟩⟩⟩, ?_⟩
  rintro D o hD X hX ⟨ι, M, c, hc, d, hM, h⟩
  exact key D o hD X hX (hX.sq_two_eq_zero_of_stablyEquivalent_mooreWedge hc hM h 2)

end KhovanovB
