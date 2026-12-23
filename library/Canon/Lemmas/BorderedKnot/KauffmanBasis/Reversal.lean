/-
The reversed diagram, and why one component is asked.
-/
import Canon.Lemmas.BorderedKnot.KauffmanBasis.Glue
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Sphere

/-!
# Reversal and components

Reversing all directions of a marked sliced diagram of a knot gives one of the reversed knot; so
the directions are seen by `IsDiagramOf` exactly up to inversion of the knot.  A word of two
circles is closed and oriented and has three regions and no crossing, so the count of two regions
more than crossings needs the single component.

## Main results

* `BorderedKnot.MarkedSlicedDiagram.IsDiagramOf.reverse`: the reversed diagram.
* `BorderedKnot.MarkedSlicedDiagram.two_circles`: the word of two circles.
* `BorderedKnot.MarkedSlicedDiagram.word_ne_two_circles`: it is no marked diagram.
-/

open scoped Manifold

namespace BorderedKnot.MarkedSlicedDiagram

open Diagram BorderedKnot.Regions

/-- A diagram with every direction at the crossings turned round is a diagram of the reversed
knot. -/
theorem IsDiagramOf.reverse {D D' : MarkedSlicedDiagram}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : D.IsDiagramOf K) (hw : D'.word = D.word)
    (hd : ∀ n < (Sliced.toPD D.word).numCrossings * 4,
      Sliced.along D'.dir ((Sliced.dartEnds D.word).getD n (0, false, 0)) =
        !Sliced.along D.dir ((Sliced.dartEnds D.word).getD n (0, false, 0))) :
    D'.IsDiagramOf K.reverse := by
  obtain ⟨o, ho, L, hK, hL⟩ := h
  obtain ⟨o', ho'⟩ := PD.Orientation.exists_reverse o
  unfold IsDiagramOf
  rw [hw]
  refine ⟨o', fun c i => ?_, L.reverse, ?_, hL.reverse ho'⟩
  · have hi : i.val < 4 := i.isLt
    rw [ho', ho, hd _ (by omega)]
  · rw [Knot.Link.toSphere_reverse]
    exact hK.reverse

/-- The word of two circles, one below the other, is closed and oriented, has two components and
no crossing, and the gluing of its intervals keeps three classes apart: outside, the upper disc
and the lower one. -/
theorem two_circles :
    IsClosedRowDiagram [[.max], [.min], [.max], [.min]] ∧
      Sliced.IsOrientation [[.max], [.min], [.max], [.min]]
        [[], [true, false], [], [true, false], []] ∧
      (Sliced.leaders [[.max], [.min], [.max], [.min]]).length = 2 ∧
      ∃ f : ℕ → ℕ → Fin 3,
        (∀ j < 4, ∀ a ≤ lineCount [[.max], [.min], [.max], [.min]] j,
          ∀ b ≤ lineCount [[.max], [.min], [.max], [.min]] (j + 1),
            topNode (piece [[.max], [.min], [.max], [.min]] j)
                (place [[.max], [.min], [.max], [.min]] j) a =
              botNode (piece [[.max], [.min], [.max], [.min]] j)
                (place [[.max], [.min], [.max], [.min]] j) b →
            f j a = f (j + 1) b) ∧
        f 0 0 ≠ f 1 1 ∧ f 0 0 ≠ f 3 1 ∧ f 1 1 ≠ f 3 1 := by
  refine ⟨by decide, by decide, by decide,
    fun j a => if a = 1 ∧ j = 1 then 1 else if a = 1 ∧ j = 3 then 2 else 0, ?_, by decide⟩
  decide +kernel

/-- Two circles are the word of no marked diagram, for one without crossings has two regions. -/
theorem word_ne_two_circles (D : MarkedSlicedDiagram) :
    D.word ≠ [[.max], [.min], [.max], [.min]] := by
  intro hw
  obtain ⟨-, -, hl, -⟩ := two_circles
  have := D.oneComponent
  rw [hw] at this
  omega

end BorderedKnot.MarkedSlicedDiagram
