import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.MateShadow
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ModelAdjunctions
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.StdCircles

/-!
# Births and deaths of standard circles

A framed class over the birth of a circle into a standard circle is the framed birth followed by a
whiskered isomorphism of states over an identification, and dually for deaths.

## Main results

* `CobordismLow.FramedModel.exists_eq_leftUnit_comp`: births.
* `CobordismLow.FramedModel.exists_eq_comp_rightCounit`: deaths.
-/

open CategoryTheory Bicategory
open Canon Canon.Bord2

noncomputable section

namespace CobordismLow.FramedModel

/-- The folded coevaluations and the turned ones have one oriented bordism. -/
theorem oriented_coevFold_eq_stateTurn (k : ℤˣ) (n : ℤ) :
    (coevFold k).oriented = (stateTurn n).oriented := by
  rw [oriented_stateTurn]
  exact Canon.MooreBordism.ext rfl
    ((toSubmanifold_oriented_coevFold k).trans toSubmanifold_oriented_coev.symm)

/-- A turned coevaluation as a 1-morphism of the framed bicategory. -/
abbrev stateArrow (n : ℤ) : FramedPoints.empty ⟶ pairEnd := stateTurn n

/-- A class over the birth of a circle into a standard circle is the framed birth followed by a
whiskered isomorphism of states. -/
theorem exists_eq_leftUnit_comp {n : ℤ}
    (θ : 𝟙 FramedPoints.empty ⟶ stateArrow n ≫ evArrow)
    (hθ : HEq (FramedTwoCell.oriented θ) (circleBirth (1 : ℤˣ))) :
    ∃ j : coevFoldArrow 1 ⟶ stateArrow n, IsIso j ∧
      FramedTwoCell.oriented j = eqToHom (oriented_coevFold_eq_stateTurn 1 n) ∧
        θ = leftUnit ≫ j ▷ evArrow := by
  obtain ⟨j, hj, hj'⟩ := FramedTwoCell.exists_eq_unit_comp_whiskerRight_of_heq adjLeft
    (h := stateArrow n) (oriented_coevFold_eq_stateTurn 1 n) θ
    (hθ.trans heq_oriented_leftUnit.symm)
  exact ⟨j, FramedTwoCell.isIso_of_oriented_eq_eqToHom (reachesEnds_coevFold 1) j _ hj', hj', hj⟩

/-- A class over the death of a standard circle is a whiskered isomorphism of states followed by
the framed death. -/
theorem exists_eq_comp_rightCounit {n : ℤ}
    (θ : stateArrow n ≫ evArrow ⟶ 𝟙 FramedPoints.empty)
    (hθ : HEq (FramedTwoCell.oriented θ) (circleDeath (1 : ℤˣ))) :
    ∃ j : stateArrow n ⟶ coevFoldArrow (-1), IsIso j ∧
      FramedTwoCell.oriented j = eqToHom (oriented_coevFold_eq_stateTurn (-1) n).symm ∧
        θ = j ▷ evArrow ≫ rightCounit := by
  obtain ⟨j, hj, hj'⟩ := FramedTwoCell.exists_eq_whiskerRight_comp_counit_of_heq adjRight
    (h := stateArrow n) (oriented_coevFold_eq_stateTurn (-1) n).symm θ
    (hθ.trans heq_oriented_rightCounit.symm)
  exact ⟨j, FramedTwoCell.isIso_of_oriented_eq_eqToHom (reachesEnds_stateTurn n) j _ hj', hj', hj⟩

end CobordismLow.FramedModel
