/-
The square of a class of a four-manifold depends on the orientation.
-/
import Canon.Lemmas.FurtherTheory.DefiniteForm.DiscBundle
import Canon.Lemmas.Manifold3.Quadric.Bordism

/-!
# Squares and the orientation

The square of a rational class of a compact oriented four-manifold changes its sign with the
orientation, and it is multiplied by `4` when the class is doubled.  So a number that is the square
of a class is in general not the square for the other orientation, and its double is not the square
of the doubled class.  The disc bundle of the tangent bundle of the sphere is an example.

## Main result

* `Checks.SquareOrientation.exists_not_isCupSquare`
-/

open scoped Manifold
open AlgebraicTopology FloerAnalysis Manifold3

namespace Checks.SquareOrientation

/-- **A class of a filling of projective space, with its square `q`**: for the other orientation
`q` is not the square of the class, and `2 q` is not the square of its double. -/
theorem exists_not_isCupSquare :
    ∃ (o : Manifold.Orientation (𝓡 3) (SphereQuotient Quaternion.signSubgroup))
      (W : BordismB (BordismB.ClosedOrientedManifold.empty 3)
        { carrier := SphereQuotient Quaternion.signSubgroup, orientation := o })
      (c : relativeCohomology ℚ W.carrier ℚ (∅ : Set W.carrier) 2) (q : ℚ),
      IsCupSquare W.orientation c q ∧ ¬ IsCupSquare (-W.orientation) c q ∧
        ¬ IsCupSquare W.orientation ((2 : ℚ) • c) (2 * q) := by
  obtain ⟨W, j, -, hj, hinj, hr, ho, hint⟩ := Quadric.exists_bordism
  obtain ⟨a, ha⟩ := FurtherTheory.DiscBundle.exists_ne_zero W j hj hinj hr ho hint
  obtain ⟨q, hq, h⟩ := FurtherTheory.DiscBundle.exists_isCupSquare_neg W j hj hinj hr ho hint
    ⟨a, rfl⟩ ha
  refine ⟨_, W, _, q, h, fun h' => ?_, fun h' => ?_⟩
  · have := FurtherTheory.eq_of_isCupSquare h (isCupSquare_neg_orientation_iff.1 h')
    linarith
  · have := FurtherTheory.eq_of_isCupSquare h' (h.smul 2)
    linarith

end Checks.SquareOrientation
