import Canon.Lemmas.Diagram.FramedOfPresents
import Canon.Lemmas.LinkPoly.CableInvariance
import Canon.Lemmas.LinkPoly.MultiBracket

/-!
# The multi-bracket of a framed knot

Detcherry, Kalfagianni and Yang (detcherry-kalfagianni-yang-tv-volume, p. 5) define the Kauffman
multi-bracket of a framed link in the 3-sphere. `LinkPoly.multiBracket` takes a diagram with its
blackboard framing. For knots it depends on the framed knot only: two
diagrams of isotopic knots with the same writhe have the same multi-bracket.

## Main results

* `Checks.MultiBracketKnot.multiBracket_eq`: the multi-bracket of a framed knot.
-/

open Diagram LaurentPolynomial LinkPoly
open scoped Manifold

namespace Checks.MultiBracketKnot

/-- **The multi-bracket of a framed knot.** Let the diagrams `P` and `P'` present isotopic knots of
the 3-sphere, and let them have the same writhe, so that their blackboard framings are the same.
Then every polynomial has the same multi-bracket on both. -/
theorem multiBracket_eq {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hP : P.IsDiagramOfSphere o K) (hP' : P'.IsDiagramOfSphere o' K') (hK : K.IsotopicB K')
    (hw : P.writhe o = P'.writhe o') (p : Polynomial ℤ[T;T⁻¹]) :
    multiBracket P (fun _ => p) = multiBracket P' fun _ => p := by
  obtain ⟨_⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 (PD.IsDiagramOfSphere.card_component hP)
  obtain ⟨_⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 (PD.IsDiagramOfSphere.card_component hP')
  rw [multiBracket, multiBracket, multiBracketAt_of_unique, multiBracketAt_of_unique]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [bracketAt_cable_eq_of_isDiagramOfSphere _ hP hP' hK hw k]

end Checks.MultiBracketKnot
