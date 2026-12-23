/-
The correlators of the construction of Fuchs, Runkel and Schweigert are well defined: the proof.
-/
import Canon.DefectTQFT.FRS.Correlator.Statements
import Canon.DefectTQFT.Proofs.FRS.DoubleExists
import Canon.DefectTQFT.Proofs.FRS.Mark.WideLoops
import Canon.DefectTQFT.Proofs.FRS.WellDefined
import Canon.DefectTQFT.Proofs.RT.Existence

/-!
# Well-definedness of correlators: the proof

A Reshetikhin–Turaev theory and a double of the world sheet exist.  One model serves all networks
of the prescription: each has the vectors of a network drawn in it along a net with plane faces.
Two such nets are related by moves near the marks, and each move keeps the vector.  So all choices
of the construction give one vector.

## Main results

* `DefectTQFT.FRS.existsUnique_correlator_proved`: the theorem.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj

namespace DefectTQFT.FRS

/-- **The correlator of a world sheet is well defined.**

Route: the Reshetikhin–Turaev theory, which the source takes from Turaev, exists by
`DefectTQFT.RT.exists_rtTheory`.  The moves between triangulations, cited in the source, are
`Net.related_of_planeFaces`: two nets with plane faces through the marked points are related by
changes in small discs, half discs and discs at the marks.  In place of the lemmas on the fusion and
the bubble move, inside and at the boundary, a change in a disc keeps the vector by
`fillingVector_eq_of_disc` and one in a half disc by `isHalfDiscInvariant`, both from the values of
planar Frobenius diagrams with the same linking (`FrobeniusNetwork.presentedVal_eq_of_same_linking`
and `FrobeniusNetwork.presentedVal_eq_of_same_linking_line`), which also cover the independence of
the other choices.  Departures: the networks are first normalised to one model
(`DefectTQFT.FRS.exists_model`); at a bulk insertion the invariance is in an annulus
(`isAnnulusInvariant`), where loops around the fragment are added (`hasWideLoops`). -/
theorem existsUnique_correlator_proved {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]
    [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsModularTensorCategory ℂ θ) {D : ℂ}
    (hD : D ^ 2 = TensorCat.premodularDim ℂ θ) {A : C} [FrobeniusObj A]
    (hA : TensorCat.IsSpecialSymmetricFrobenius ℂ θ A) (hmΔ : Δ[A] ≫ μ[A] = 𝟙 A)
    (hεη : η[A] ≫ ε[A] = TensorCat.ribbonDim θ A) :
    Nonempty (RTTheory ℂ θ D) ∧
      ∀ (Z : RTTheory ℂ θ D) (X : WorldSheet ℂ A),
        Nonempty (Double X) ∧ ∀ Xd : Double X, ∃! x, IsCorrelator Z Xd x := by
  -- an invertible S-matrix is non-degenerate
  have hθ' : TensorCat.IsModular ℂ θ := by
    classical
    obtain ⟨hP, hfin, hS⟩ := hθ
    exact ⟨hP, Finite.of_fintype _, Matrix.nondegenerate_iff_det_ne_zero.2
      ((Matrix.isUnit_iff_isUnit_det _).1 hS).ne_zero⟩
  obtain ⟨Z, -⟩ := RT.exists_rtTheory hθ' hD
  refine ⟨⟨Z⟩, fun Z X => ⟨Double.nonempty X, fun Xd => ?_⟩⟩
  obtain ⟨P, hP⟩ := exists_normalModel_of_wideLoops Z hθ' hD Xd fun F m a h₀ b =>
    hasWideLoops Z hθ' hD hmΔ h₀ b
  exact hP.existsUnique_isCorrelator Z hθ' hD hA.symmetric hmΔ

end DefectTQFT.FRS
