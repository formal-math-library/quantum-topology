import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.PlanarPairing
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Disc.UnitCell

/-!
# The unit cell of the planar steps

The tent below the upper level is the unit cell of the adjunction of the falling step with the
rising one.

## Main results

* `FieldTheoryResults.TVRT.isUnitCell_planar`
-/

open CategoryTheory Simplicial Opposite
open Canon Canon.MultiSimplicialSpace Canon.Bordism

noncomputable section

namespace FieldTheoryResults.TVRT

/-- **The tent below the upper level is the unit of falling ⊣ rising.** -/
theorem isUnitCell_planar (r : ℕ) :
    IsUnitCell (X := planarTypes 0 r) (fallingStep r) (risingStep r)
      (squareWalk r 1 1 (seq [2, 1, 2]) (seq [0, 2]) (by decide)) := by
  refine ⟨valleyLoop r, hillLoop r, lineWalk r 2 zigzag (seq [0, 1, 2]) (by decide),
    lineWalk r 2 zigzag (seq [1, 2, 3]) (by decide),
    squareWalk r 1 1 (seq [0, 0, 1, 0]) (seq [1, 3]) (by decide),
    ⟨map_lineWalk _ (by decide) 0 (by decide), map_lineWalk _ (by decide) 0 (by decide),
      map_lineWalk _ (by decide) 0 (by decide)⟩,
    ⟨map_lineWalk _ (by decide) 0 (by decide), map_lineWalk _ (by decide) 2 (by decide),
      map_lineWalk _ (by decide) 0 (by decide)⟩,
    ⟨lineWalk r 3 zigzag (seq [0, 1, 2, 3]) (by decide),
      squareWalk r 2 1 (seq [2, 1, 2, 0]) (seq [0, 2, 3]) (by decide),
      squareWalk r 2 1 (seq [2, 0, 1, 0]) (seq [0, 1, 3]) (by decide),
      map_lineWalk _ (by decide) 0 (by decide), map_lineWalk _ (by decide) 0 (by decide),
      ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩,
    ⟨lineWalk r 3 zigzag (seq [1, 2, 3, 4]) (by decide),
      squareWalk r 2 1 (seq [0, 0, 2, 1, 2]) (seq [1, 2, 4]) (by decide),
      squareWalk r 2 1 (seq [0, 0, 1, 0, 2]) (seq [1, 3, 4]) (by decide),
      map_lineWalk _ (by decide) 0 (by decide), map_lineWalk _ (by decide) 2 (by decide),
      ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩
  -- first triangle: the prism with the unit
  · exact horizontal_squareWalk (r := r) (a := 2) (a' := 1) (b := 1)
      (h := by decide) (R := seq [2, 1, 2, 0]) (μ := seq [0, 2, 3])
      (SimplexCategory.δ (2 : Fin 3)) (by decide : IsWalk 1 1 (seq [2, 1, 2]) (seq [0, 2])) 0
      (by decide)
  · exact (horizontal_squareWalk (R' := seq [2, 0]) (μ' := seq [0, 1]) _ (by decide) 2
      (by decide)).trans (degenerate_lineWalk (h := by decide) _ 0 (by decide)).symm
  · refine (vertical_squareWalk (R' := seq [1, 1, 1, 0]) (μ' := seq [0, 2, 3]) _ (by decide) 0
      (by decide)).trans (Eq.trans (squareWalk_eq_of_monotone
        (by decide : IsWalk 2 0 (seq [1, 0]) (seq [0, 0, 1])) (Or.inr (by decide)) (by decide)) ?_)
    exact (degenerate_map_lineWalk (h := by decide) _ (by decide) 0 (by decide)).symm
  · exact (vertical_squareWalk (R' := zigzag) (μ' := seq [0, 2, 3]) _ (by decide) 0
      (by decide)).trans
        (degenerate_map_lineWalk (h := by decide) _ (by decide) 0 (by decide)).symm
  -- the prism with the counit
  · exact (horizontal_squareWalk (R' := seq [2, 0]) (μ' := seq [0, 1]) _ (by decide) 0
      (by decide)).trans (degenerate_lineWalk (h := by decide) _ 0 (by decide)).symm
  · exact horizontal_squareWalk (r := r) (a := 2) (a' := 1) (b := 1)
      (h := by decide) (R := seq [2, 0, 1, 0]) (μ := seq [0, 1, 3])
      (SimplexCategory.δ (0 : Fin 3)) (by decide : IsWalk 1 1 (seq [0, 0, 1, 0]) (seq [1, 3])) 0
      (by decide)
  · exact (vertical_squareWalk (R' := zigzag) (μ' := seq [0, 1, 3]) _ (by decide) 0
      (by decide)).trans
        (degenerate_map_lineWalk (h := by decide) _ (by decide) 0 (by decide)).symm
  · refine (vertical_squareWalk (R' := seq [1, 0, 0, 0]) (μ' := seq [0, 1, 3]) _ (by decide) 0
      (by decide)).trans (Eq.trans (squareWalk_eq_of_monotone
        (by decide : IsWalk 2 0 (seq [1, 0]) (seq [0, 1, 1])) (Or.inr (by decide)) (by decide)) ?_)
    exact (degenerate_map_lineWalk (h := by decide) _ (by decide) 0 (by decide)).symm
  -- their composite is straightened
  · refine ⟨squareWalk r 1 2 (seq [3, 1, 2, 0]) (seq [0, 3]) (by decide),
      identity (fallingStep r), ?_, ?_, ?_, rfl⟩
    · exact (vertical_squareWalk _ (by decide : IsWalk 1 1 (seq [2, 1, 2, 0]) (seq [0, 3])) 0
        (by decide)).trans (horizontal_squareWalk _ _ 0 (by decide)).symm
    · exact (vertical_squareWalk _ (by decide : IsWalk 1 1 (seq [2, 0, 1, 0]) (seq [0, 3])) 0
        (by decide)).trans (horizontal_squareWalk _ _ 0 (by decide)).symm
    · refine (vertical_squareWalk (R' := seq [2, 1, 1, 0]) (μ' := seq [0, 3]) _ (by decide) 0
        (by decide)).trans (Eq.trans (squareWalk_eq_of_monotone
        (by decide : IsWalk 1 1 (seq [2, 0]) (seq [0, 1])) (Or.inr (by decide)) (by decide)) ?_)
      exact (degenerate_lineWalk (h := by decide) _ 0 (by decide)).symm
  -- second triangle: the prism with the unit
  · exact (horizontal_squareWalk (R' := seq [0, 0, 2]) (μ' := seq [1, 2]) _ (by decide) 0
      (by decide)).trans (degenerate_lineWalk (h := by decide) _ 0 (by decide)).symm
  · exact horizontal_squareWalk (r := r) (a := 2) (a' := 1) (b := 1)
      (h := by decide) (R := seq [0, 0, 2, 1, 2]) (μ := seq [1, 2, 4])
      (SimplexCategory.δ (0 : Fin 3)) (by decide : IsWalk 1 1 (seq [2, 1, 2]) (seq [0, 2])) 2
      (by decide)
  · refine (vertical_squareWalk (R' := seq [0, 0, 1, 1, 1]) (μ' := seq [1, 2, 4]) _ (by decide) 0
      (by decide)).trans (Eq.trans (squareWalk_eq_of_monotone
        (by decide : IsWalk 2 0 (seq [0, 0, 1]) (seq [1, 2, 2])) (Or.inl (by decide))
          (by decide)) ?_)
    exact (degenerate_map_lineWalk (h := by decide) _ (by decide) 0 (by decide)).symm
  · exact (vertical_squareWalk (R' := zigzag) (μ' := seq [1, 2, 4]) _ (by decide) 0
      (by decide)).trans
        (degenerate_map_lineWalk (h := by decide) _ (by decide) 0 (by decide)).symm
  -- the prism with the counit
  · exact horizontal_squareWalk (r := r) (a := 2) (a' := 1) (b := 1)
      (h := by decide) (R := seq [0, 0, 1, 0, 2]) (μ := seq [1, 3, 4])
      (SimplexCategory.δ (2 : Fin 3)) (by decide : IsWalk 1 1 (seq [0, 0, 1, 0]) (seq [1, 3])) 0
      (by decide)
  · exact (horizontal_squareWalk (R' := seq [0, 0, 2]) (μ' := seq [1, 2]) _ (by decide) 2
      (by decide)).trans (degenerate_lineWalk (h := by decide) _ 0 (by decide)).symm
  · exact (vertical_squareWalk (R' := zigzag) (μ' := seq [1, 3, 4]) _ (by decide) 0
      (by decide)).trans
        (degenerate_map_lineWalk (h := by decide) _ (by decide) 0 (by decide)).symm
  · refine (vertical_squareWalk (R' := seq [0, 0, 0, 0, 1]) (μ' := seq [1, 3, 4]) _ (by decide) 0
      (by decide)).trans (Eq.trans (squareWalk_eq_of_monotone
        (by decide : IsWalk 2 0 (seq [0, 0, 1]) (seq [1, 1, 2])) (Or.inl (by decide))
          (by decide)) ?_)
    exact (degenerate_map_lineWalk (h := by decide) _ (by decide) 0 (by decide)).symm
  -- their composite is straightened
  · refine ⟨squareWalk r 1 2 (seq [0, 0, 2, 1, 3]) (seq [1, 4]) (by decide),
      identity (risingStep r), ?_, ?_, ?_, rfl⟩
    · exact (vertical_squareWalk _ (by decide : IsWalk 1 1 (seq [0, 0, 2, 1, 2]) (seq [1, 4])) 0
        (by decide)).trans (horizontal_squareWalk _ _ 0 (by decide)).symm
    · exact (vertical_squareWalk _ (by decide : IsWalk 1 1 (seq [0, 0, 1, 0, 2]) (seq [1, 4])) 0
        (by decide)).trans (horizontal_squareWalk _ _ 0 (by decide)).symm
    · refine (vertical_squareWalk (R' := seq [0, 0, 1, 1, 2]) (μ' := seq [1, 4]) _ (by decide) 0
        (by decide)).trans (Eq.trans (squareWalk_eq_of_monotone
        (by decide : IsWalk 1 1 (seq [0, 0, 2]) (seq [1, 2])) (Or.inl (by decide))
          (by decide)) ?_)
      exact (degenerate_lineWalk (h := by decide) _ 0 (by decide)).symm

end FieldTheoryResults.TVRT

end
