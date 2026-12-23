/-
The shape of the bubbles of the circle.
-/
import Canon.Lemmas.BordismPresentation.Model.BubbleDiffeo
import Canon.Lemmas.BordismPresentation.Model.BubbleShape
import Canon.Lemmas.BordismPresentation.Model.Build

/-!
# The shape of the bubbles of the circle

For the data built from a pair of pants and a cofold, the bubble of two mapping cylinders has the
shape of two copies of `[0, 1] × m` glued along the double of `m` by the two isomorphisms on the
legs.

## Main results

* `BordismPresentation.Model.BuildInput.hasShape_bubble`: this shape.
-/

open CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented

noncomputable section

namespace BordismPresentation.Model.BuildInput

/-- **The shape of a bubble of the circle**: every doubled shape of the isomorphism of `m` which
is `px` and `py` on the legs. -/
theorem hasShape_bubble {I : BuildInput} (hI : I.IsCircleInput)
    (px py : CollarDiffeo (BordismB.cylinder circle) (BordismB.cylinder circle))
    (Q : CellShape (BordismB.cylinder circle) (BordismB.cylinder circle)) [T2Space Q.carrier]
    (Φ : Set.Icc (0 : ℝ) 1 × I.mul.carrier → Q.carrier)
    (h : IsDoubledShape (M := circle.sum circle) (N := circle) (S := I.mul)
      (legsDiffeo (M := circle) (M' := circle) (N := circle) I.mul px py) Q Φ) :
    HasShape (M := circle) (N := circle)
      (I.data.bubble (Class.ofDiffeo px) (Class.ofDiffeo py)) Q := by
  obtain ⟨W, q, hW, hq⟩ := hI.epsilon
  have key := Model.hasShape_bubble hq (fun p => ⟨p, rfl⟩) h
  refine Eq.mpr (congrArg (HasShape (M := circle) (N := circle) · Q)
    ((bubble_eq_ofDiffeo I.data px py).trans ?_)) key
  exact congrArg (fun t => cellReverse t ≫ Class.ofDiffeo _ ≫ t) hW.symm

end BordismPresentation.Model.BuildInput
