/-
Proof of Dowlin's spectral sequence.
-/
import Canon.KnotFloer.KhovanovSpectralSequence.Statements
import Canon.Lemmas.Dowlin.DesignedCore
import Canon.Lemmas.Dowlin.DesignedCube
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.HatHomology

/-!
# Dowlin's spectral sequence

Every knot has a braid word whose designed grid presents the mirror image.  The family of that
grid, resolved at every block, is a cube model over the closure diagram, so the tilde homology of
the grid is bounded by reduced Khovanov homology in every `δ`-grading, up to one shift; the
spectral sequence follows for grid homology by invariance, and for hat knot Floer homology, as this
is the grid homology with signs of every grid of the knot.

## Main results

* `KnotFloer.exists_spectralSequence_reducedKhovanov_hatHomology_mirror_proved`.
-/

open scoped Manifold DirectSum
open Grid
open FurtherNotions.KnotFloer (IsHatHomology exists_isHatHomology)

namespace KnotFloer

-- `E.page 2` takes the proof term of the statement's type, so that the two types are identical.
set_option linter.auxLemma false in
/-- **Dowlin's spectral sequence.**

Route: the cube of resolutions is built on grid diagrams and stands in for the complexes `C₂` of
singular diagrams and their oriented cube; hat knot Floer homology, counted by holomorphic disks on
Heegaard diagrams, is the signed homology of every grid by
`FurtherNotions.KnotFloer.IsHatHomology.nonempty_linearEquiv_gridHomology`, which also gives its
uniqueness, and exists by `FurtherNotions.KnotFloer.exists_isHatHomology`.  Sign assignments exist by
`Grid.nonempty_signAssignment`.  The grid of a braid word presenting the mirror image
(`Grid.BraidGrid.exists_designed_mirror`) has at every crossing a block whose weights vary in a
family; its resolution at all blocks has the homology of the weighted complex of the grid
(`Dowlin.Family.IsGraded.nonempty_pieceHomology_total_equiv`), over every state the algebra of the
circles (`Grid.BraidGrid.exists_cyclic_gen`, in place of the computation for complete resolutions)
and on every edge a nonzero map (`Dowlin.Family.vecMul_total_notMem_range`, in place of the
computation of the edge maps).  The spectral sequence of the cube filtration is used only through
its second page, as a bound of dimensions (`Dowlin.CubeModel.finrank_pieceHomology_le`), and is
compared with tilde homology by `KnotFloer.finrank_tilde_eq_pieceHomology`.  The invariance of
reduced Khovanov homology is `KhovanovB.finrank_reducedDiagonal_eq_of_isDiagramOfSphere`, that of
grid homology `KnotFloer.finrank_deltaGraded_gridHomology_eq_of_presents`.  A departure: the pages
after the second are not those of the cube filtration; a spectral sequence with the two given ends
is built from the inequality in every grading and the equal parity of the total dimensions
(`KnotFloer.exists_spectralSequence_of_finrank_le`).  So the relations of Murakami, Ohtsuki and
Yamada, the non-local ideal and the Kauffman states for singular diagrams, quasi-stabilisation and
the comparison theorem for spectral sequences, which are cited there, are not used. -/
theorem exists_spectralSequence_reducedKhovanov_hatHomology_mirror_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ (D : _root_.Diagram.PD) (o : D.Orientation) (_ : D.Edge), D.IsDiagramOfSphere o K) ∧
      (∀ (D D' : _root_.Diagram.PD) (o : D.Orientation) (o' : D'.Orientation),
        D.IsDiagramOfSphere o K → D'.IsDiagramOfSphere o' K → ∀ (p : D.Edge) (p' : D'.Edge)
          (h q : ℤ), Nonempty (KhovanovB.reducedHomology ℚ D o p h q ≃ₗ[ℚ]
            KhovanovB.reducedHomology ℚ D' o' p' h q)) ∧
      (∃ H, IsHatHomology ℚ K.sphereMirror H) ∧
      (∀ H H', IsHatHomology ℚ K.sphereMirror H → IsHatHomology ℚ K.sphereMirror H' →
        ∀ M A : ℤ, Nonempty (H M A ≃ₗ[ℚ] H' M A)) ∧
      ∀ (D : _root_.Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K → ∀ (p : D.Edge)
        (H : ℤ → ℤ → ModuleCat.{0} ℚ), IsHatHomology ℚ K.sphereMirror H →
          Module.Finite ℚ (⨁ hq : ℤ × ℤ, KhovanovB.reducedHomology ℚ D o p hq.1 hq.2) ∧
          Module.Finite ℚ (⨁ MA : ℤ × ℤ, H MA.1 MA.2) ∧
          ∃ (k : ℤ → ℤ)
            (E : CategoryTheory.SpectralSequence (ModuleCat.{0} ℚ)
              (fun r => ComplexShape.up' (k r)) 2),
            (∀ (r : ℤ) (hr : 2 ≤ r), Module.Finite ℚ (⨁ δ : ℤ, (E.page r hr).X δ)) ∧
            (∀ δ : ℤ, Nonempty
              ((E.page 2
                exists_spectralSequence_reducedKhovanov_hatHomology_mirror._proof_1).X δ ≃ₗ[ℚ]
              ⨁ hq : {hq : ℤ × ℤ // hq.2 - 2 * hq.1 = δ},
                KhovanovB.reducedHomology ℚ D o p hq.1.1 hq.1.2)) ∧
            ∃ s N : ℤ, E.CollapsesAt N ∧ ∀ (r : ℤ) (hr : 2 ≤ r), N ≤ r →
              ∀ δ : ℤ, Nonempty ((E.page r hr).X δ ≃ₗ[ℚ]
                ⨁ MA : {MA : ℤ × ℤ // 2 * MA.1 - 2 * MA.2 = δ + s}, H MA.1.1 MA.1.2) := by
  obtain ⟨hD, ⟨n, G, hG, ⟨S⟩⟩, h⟩ := spectralSequence_of_designedCube K fun m w hm S hG =>
    exists_isDesignedCube_of_presents m w hm S hG
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  refine ⟨hD, fun _ _ _ _ => KhovanovB.nonempty_reducedHomology_equiv_of_isDiagramOfSphere,
    exists_isHatHomology ℚ K.sphereMirror, fun _ _ hH hH' => hH.nonempty_linearEquiv hH',
    fun D o hD p H hH => ?_⟩
  have e := fun M A => (hH.nonempty_linearEquiv_gridHomology hG S 0 M A).some
  obtain ⟨k, E, hfin, htwo, s, N, hN, hlim⟩ := h D o hD p _ G hG S 0
  refine ⟨finite_directSum_reducedHomology o p, ?_, k, E, hfin, htwo, s, N, hN,
    fun r hr hNr δ => (hlim r hr hNr δ).map fun f =>
      f.trans (DFinsupp.mapRange.linearEquiv fun MA => (e MA.1.1 MA.1.2).symm)⟩
  have f : (⨁ MA : ℤ × ℤ, G.gridHomology ℚ S.sign {0} MA.1 fun _ => (MA.2 : ℚ)) ≃ₗ[ℚ]
      ⨁ MA : ℤ × ℤ, H MA.1 MA.2 := DFinsupp.mapRange.linearEquiv fun MA => (e MA.1 MA.2).symm
  have := GridConcordance.finite_directSum_gridHomology hG S 0
  exact Module.Finite.equiv f

end KnotFloer
