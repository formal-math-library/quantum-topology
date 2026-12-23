import Canon.Geometry.Manifold.Bordism.PlanarDiagram.Twist
import Canon.Lemmas.ComplementaryLemmas.PlanarDiagram.NoTwist
import Canon.Lemmas.ComplementaryLemmas.PlanarDiagram.TwistCrossing
import Canon.Lemmas.ComplementaryLemmas.PlanarDiagram.TwistDisc

/-!
# Tests for twist graphics and special edges

* A disc lies over the square with one Morse point, a cap. The twist arc and the special edge go
  down from the Morse point (`exists_twistGraphic_disc`, `isSpecialStem_disc`). Where there is a
  Morse point, there is a twist arc (`nonempty_arc`); otherwise there may be none (`exists_empty`).
* A twist graphic can be a closed curve with a birth and a death (`exists_circle`), and it can touch
  a fold arc at a crossing point, on the side with more sheets (`exists_crossing`).
-/

namespace ComplementaryLemmas.TwistGraphicSanity

open Set GenericMap

/-- The twist arc of the disc goes down from the Morse point `(1/2, 1/2)`, on the side of its two
fold arcs. -/
theorem exists_twistGraphic_disc : ∃ Υ : TwistGraphic Cap.graphic,
    Υ.locus = {y | y 0 = 3 / 8 + y 1 / 4 ∧ y 1 ∈ Ico (0 : ℝ) (1 / 2)} :=
  ⟨TwistDisc.twistGraphic, TwistDisc.twistGraphic_locus⟩

/-- The special edge of the disc goes down from the Morse point. -/
theorem isSpecialStem_disc (p : Disc.diagram.graphic.morse) : IsSpecialStem Disc.diagram.chambering p
    {y | y 0 = 1 / 2 ∧ y 1 ∈ Icc (1 / 4 : ℝ) (1 / 2)} :=
  TwistDisc.isSpecialStem p

/-- Where there is a Morse point, there is a twist arc. -/
theorem nonempty_arc {X : Set (Fin 2 → ℝ)} {Ψ : Graphic2D X} (Υ : TwistGraphic Ψ)
    (h : Ψ.morse.Nonempty) : Nonempty Υ.Arc :=
  h.elim fun p hp => (Υ.existsUnique_morse p hp).exists.nonempty

/-- Where nothing else is drawn, the twist graphic can be empty. -/
theorem exists_empty : ∃ Υ : TwistGraphic SwapCharts.graphic, Υ.locus = ∅ :=
  ⟨NoTwist.emptyTwist rfl, NoTwist.emptyTwist_locus rfl⟩

/-- A closed twist curve with one birth and one death. -/
theorem exists_circle : ∃ Υ : TwistGraphic SwapCharts.graphic,
    (Υ.turn : Set (Fin 2 → ℝ)) = {![1 / 2, 1 / 4], ![1 / 2, 3 / 4]} ∧
    Υ.locus = {y | (y 0 - 1 / 2) ^ 2 + (y 1 - 1 / 2) ^ 2 = 1 / 16} := by
  refine ⟨TwistCrossing.closedCurve, ?_, TwistCrossing.closedCurve_locus⟩
  show ((Finset.univ.image TwistCrossing.pole : Finset (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) = _
  rw [Finset.coe_image, Finset.coe_univ, image_univ, Bool.range_eq]
  norm_num [TwistCrossing.pole, TwistCrossing.sgn]

/-- A twist graphic that touches the fold line `y₀ = 1/2` on its right, where it has more sheets. -/
theorem exists_crossing : ∃ Υ : TwistGraphic FoldLine.graphic, Υ.crossing = {![1 / 2, 1 / 2]} ∧
    Υ.locus = {y | y 0 = 1 / 2 + (y 1 - 1 / 2) ^ 2 ∧ y 1 ∈ Icc (0 : ℝ) 1} :=
  ⟨TwistCrossing.parabola, rfl, TwistCrossing.parabola_locus⟩

end ComplementaryLemmas.TwistGraphicSanity
