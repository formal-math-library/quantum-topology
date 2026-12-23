/-
Tests for link diagrams.
-/
import Canon.Diagram.LinkDiagram
import Canon.Diagram.Plane.Sanity
import Canon.Diagram.PlaneIsotopy.Sanity
import Canon.Lemmas.Diagram.ExistsDiagram
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Diagram.UnorientedMoveRelations

/-!
# Tests for `Diagram.LinkDiagram`

* The notion unfolded: two plane diagrams are the same link diagram exactly when they are plane
  isotopic, and every link diagram is the class of a plane diagram.
* Link diagrams and links: every link diagram is the class of the vertical projection of a link in
  `ℝ³`; every link in `ℝ³` has a link diagram; the plane diagrams of one class are diagrams of the
  same links up to the numbering of the components, for knots of the same knots.
* What a link diagram carries: the number of crossings and the writhe are functions of the link
  diagram, and only one function each; the pictures of the plane diagrams of one class are ambient
  isotopic subsets of the plane.
* The same link diagram: a plane diagram with shifted parameters, a translate, a renumbering; the
  round circle and an ellipse; the figure eight and its reverse.  Two different plane diagrams can
  be one link diagram.
* Different link diagrams: the figure eight and the round circle; the figure eight and its mirror
  image; the round circle run in its two directions; two concentric circles and two circles side
  by side; the trefoil, its mirror image, the round circle and the figure eight; the linked circles
  and the same circles with one of them reversed, which have the same number of crossings.
* Values: the round circle has no crossing and is a diagram of the unknot; the diagram of the
  left-handed trefoil has three crossings and writhe `-3`, its mirror image three crossings and
  writhe `3`; reversing one of two linked circles keeps the two crossings and turns the writhe `-2`
  into `2`.
* Without components there is exactly one link diagram, the empty one.
-/

namespace Diagram.LinkDiagram.Sanity

open Diagram.PlaneDiagram Diagram.PlaneDiagram.Sanity

open scoped Manifold ContDiff

variable {n : ℕ}

/-! ### The notion unfolded -/

/-- Two plane diagrams are the same link diagram exactly when they are plane isotopic. -/
theorem mk_eq_mk_iff (D D' : PlaneDiagram n) :
    LinkDiagram.mk D = LinkDiagram.mk D' ↔ D.PlaneIsotopic D' :=
  Quotient.eq

/-- Every link diagram is the class of a plane diagram. -/
theorem exists_mk_eq (d : LinkDiagram n) :
    ∃ D : PlaneDiagram n, LinkDiagram.mk D = d :=
  Quotient.exists_rep d

/-! ### Link diagrams and links -/

/-- Every link diagram is the class of the vertical projection of a link in `ℝ³`, with the higher
branch marked at each crossing. -/
theorem exists_isProjectionOf_mk_eq (d : LinkDiagram n) :
    ∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D : PlaneDiagram n), D.IsProjectionOf L ∧ LinkDiagram.mk D = d := by
  obtain ⟨D, rfl⟩ := Quotient.exists_rep d
  obtain ⟨L, hL⟩ := D.exists_isProjectionOf
  exact ⟨L, D, hL, rfl⟩

/-- Every link in `ℝ³` has a link diagram: the class of a plane diagram of the link. -/
theorem exists_mk_isDiagramOf
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ (d : LinkDiagram n) (D : PlaneDiagram n),
      LinkDiagram.mk D = d ∧ D.IsDiagramOf L := by
  obtain ⟨D, hD⟩ := L.exists_isDiagramOf
  exact ⟨_, D, rfl, hD⟩

/-- The plane diagrams of one class are diagrams of the same links, up to the numbering of the
components, which a link diagram does not keep. -/
theorem exists_isDiagramOf_reindex_of_mk_eq {D D' : PlaneDiagram n}
    (h : LinkDiagram.mk D = LinkDiagram.mk D')
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : D.IsDiagramOf L) : ∃ σ : Equiv.Perm (Fin n), D'.IsDiagramOf (L.reindex σ) :=
  exists_isDiagramOf_of_planeIsotopic (Quotient.exact h) hL

/-- The links of which the plane diagrams of one class are diagrams are equivalent. -/
theorem equivalent_of_mk_eq {D D' : PlaneDiagram n}
    (h : LinkDiagram.mk D = LinkDiagram.mk D')
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : D.IsDiagramOf L) (hL' : D'.IsDiagramOf L') : L.Equivalent L' :=
  equivalent_of_planeIsotopic (Quotient.exact h) hL hL'

/-- A link diagram with one component is a diagram of a knot or not: the plane diagrams of its
class are diagrams of the same knots. -/
theorem isDiagramOf_iff_of_mk_eq {D D' : PlaneDiagram 1}
    (h : LinkDiagram.mk D = LinkDiagram.mk D')
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    D.IsDiagramOf K ↔ D'.IsDiagramOf K :=
  isDiagramOf_iff_of_planeIsotopic (Quotient.exact h) K

/-! ### What a link diagram carries -/

/-- The number of crossings is a function of the link diagram, and there is only one such
function. -/
theorem existsUnique_crossingNumber :
    ∃! c : LinkDiagram n → ℕ, ∀ D : PlaneDiagram n,
      c (LinkDiagram.mk D) = D.crossingNumber := by
  refine ⟨Quotient.lift (s := isotopySetoid n) PlaneDiagram.crossingNumber
    fun D D' h => (crossingNumber_eq_of_planeIsotopic h).symm, fun D => rfl, fun c hc => ?_⟩
  funext d
  obtain ⟨D, rfl⟩ := Quotient.exists_rep d
  exact hc D

/-- The writhe is a function of the link diagram, and there is only one such function. -/
theorem existsUnique_writhe :
    ∃! w : LinkDiagram n → ℤ, ∀ D : PlaneDiagram n,
      w (LinkDiagram.mk D) = D.writhe := by
  refine ⟨Quotient.lift (s := isotopySetoid n) PlaneDiagram.writhe
    fun D D' h => (writhe_eq_of_planeIsotopic h).symm, fun D => rfl, fun w hw => ?_⟩
  funext d
  obtain ⟨D, rfl⟩ := Quotient.exists_rep d
  exact hw D

/-- The pictures of the plane diagrams of one class are ambient isotopic subsets of the plane. -/
theorem ambientIsotopic_range_of_mk_eq {D D' : PlaneDiagram n}
    (h : LinkDiagram.mk D = LinkDiagram.mk D') :
    Knot.AmbientIsotopic (Set.range fun x : Fin n × ℝ => D x.1 x.2)
      (Set.range fun x : Fin n × ℝ => D' x.1 x.2) :=
  ambientIsotopic_range_of_planeIsotopic (Quotient.exact h)

/-! ### The same link diagram -/

/-- Shifting the parameters of the curves does not change the link diagram. -/
theorem mk_shift (D : PlaneDiagram n) (c : Fin n → ℝ) :
    LinkDiagram.mk (D.shift c) = LinkDiagram.mk D :=
  Quotient.sound (planeIsotopic_symm (planeIsotopic_shift D c))

/-- Numbering the curves in another order does not change the link diagram. -/
theorem mk_reindex (D : PlaneDiagram n) (σ : Equiv.Perm (Fin n)) :
    LinkDiagram.mk (D.reindex σ) = LinkDiagram.mk D :=
  Quotient.sound (planeIsotopic_symm (planeIsotopic_self_reindex D σ))

/-- A plane diagram and its translate by a vector of the plane are the same link diagram. -/
theorem mk_eq_mk_of_translate {D D' : PlaneDiagram n} (v : EuclideanSpace ℝ (Fin 2))
    (h : ∀ i t, D' i t = D i t + v) (ho : ∀ i t, D'.IsOver i t ↔ D.IsOver i t) :
    LinkDiagram.mk D = LinkDiagram.mk D' :=
  Quotient.sound (planeIsotopic_of_translate v h ho)

/-- The round circle and an ellipse, two of whose points are further apart than any two points of
the circle, are the same link diagram: the isotopy need not be a rigid motion. -/
theorem exists_mk_roundPlane_eq_mk_ellipse :
    ∃ D' : PlaneDiagram 1, (∀ i t, D' i t = !₂[Real.cos t + Real.sin t, Real.sin t]) ∧
      LinkDiagram.mk Example.roundPlane = LinkDiagram.mk D' ∧
      2 < dist (D' 0 (Real.pi / 2)) (D' 0 (-(Real.pi / 2))) ∧
      ∀ s t, dist (Example.roundPlane 0 s) (Example.roundPlane 0 t) ≤ 2 := by
  obtain ⟨D', h1, h2, h3, h4⟩ := exists_planeIsotopic_roundPlane_ellipse
  exact ⟨D', h1, Quotient.sound h2, h3, h4⟩

/-- The figure eight and the figure eight run backwards are the same link diagram. -/
theorem mk_kinkPlane_reverse :
    LinkDiagram.mk Example.kinkPlane.reverse = LinkDiagram.mk Example.kinkPlane :=
  Quotient.sound (planeIsotopic_symm planeIsotopic_kinkPlane_reverse)

/-- Two different plane diagrams can be one link diagram: the linked circles numbered in their
two orders. -/
theorem exists_ne_and_mk_eq_mk :
    ∃ D D' : PlaneDiagram 2, D ≠ D' ∧
      LinkDiagram.mk D = LinkDiagram.mk D' :=
  ⟨hopfNeg.reindex (Equiv.swap 0 1), hopfNeg, reindex_swap_hopfNeg.2.1,
    Quotient.sound (planeIsotopic_symm (planeIsotopic_self_reindex hopfNeg (Equiv.swap 0 1)))⟩

/-- Two concentric circles numbered from the inside and from the outside are the same link
diagram. -/
theorem mk_nestedPlane_reindex_swap :
    LinkDiagram.mk (Example.nestedPlane.reindex (Equiv.swap 0 1)) =
      LinkDiagram.mk Example.nestedPlane :=
  Quotient.sound (planeIsotopic_symm nestedPlane_not_numberedIsotopic_and_planeIsotopic.2)

/-! ### Different link diagrams -/

/-- The figure eight and the round circle are different link diagrams. -/
theorem mk_kinkPlane_ne_mk_roundPlane :
    LinkDiagram.mk Example.kinkPlane ≠ LinkDiagram.mk Example.roundPlane := fun h =>
  not_planeIsotopic_kinkPlane_roundPlane (Quotient.exact h)

/-- The figure eight and its mirror image, in which the other branch passes over, are different
link diagrams: the marked branches are part of a link diagram. -/
theorem mk_kinkPlane_ne_mk_mirror :
    LinkDiagram.mk Example.kinkPlane ≠ LinkDiagram.mk Example.kinkPlane.mirror := fun h =>
  not_planeIsotopic_kinkPlane_mirror (Quotient.exact h)

/-- A plane diagram with nonzero writhe and its mirror image are different link diagrams. -/
theorem mk_ne_mk_mirror_of_writhe_ne_zero (D : PlaneDiagram n) (hD : D.writhe ≠ 0) :
    LinkDiagram.mk D ≠ LinkDiagram.mk D.mirror :=
  fun h => not_planeIsotopic_mirror_of_writhe_ne_zero D hD (Quotient.exact h)

/-- The round circle run counterclockwise and the round circle run clockwise are different link
diagrams: the directions of the curves are part of a link diagram. -/
theorem mk_roundPlane_ne_mk_reverse :
    LinkDiagram.mk Example.roundPlane ≠ LinkDiagram.mk Example.roundPlane.reverse := fun h =>
  roundPlane_not_planeIsotopic_and_unorientedPlaneIsotopic.1 (Quotient.exact h)

/-- Two concentric circles and two circles side by side are different link diagrams, although
both have two components and no crossing: the isotopies are those of the plane. -/
theorem mk_nestedPlane_ne_mk_splitCircles :
    LinkDiagram.mk Example.nestedPlane ≠ LinkDiagram.mk (PlaneExample.splitCircles 2) := fun h =>
  not_planeIsotopic_nestedPlane_splitCircles (Quotient.exact h)

/-- The plane diagram of the trefoil, with its three crossings and writhe `-3`, is a link diagram
different from its mirror image, from the round circle and from the figure eight. -/
theorem mk_trefoilPlane_ne :
    LinkDiagram.mk Example.trefoilPlane ≠ LinkDiagram.mk Example.trefoilPlane.mirror ∧
      LinkDiagram.mk Example.trefoilPlane ≠ LinkDiagram.mk Example.roundPlane ∧
      LinkDiagram.mk Example.trefoilPlane ≠ LinkDiagram.mk Example.kinkPlane := by
  refine ⟨mk_ne_mk_mirror_of_writhe_ne_zero _ (by rw [writhe_trefoilPlane.1]; norm_num),
    fun h => ?_, fun h => ?_⟩
  · have h1 := crossingNumber_eq_of_planeIsotopic (Quotient.exact h)
    rw [Example.trefoilPlane_crossingNumber, PlaneDiagram.crossingNumber,
      Example.roundPlane_crossings,
      Set.ncard_empty] at h1
    exact absurd h1 (by decide)
  · have h1 := crossingNumber_eq_of_planeIsotopic (Quotient.exact h)
    rw [Example.trefoilPlane_crossingNumber, Example.kinkPlane_crossingNumber] at h1
    exact absurd h1 (by decide)

/-- Reversing one of the two linked circles gives another link diagram with the same number of
crossings: its writhe is `2` instead of `-2`. -/
theorem mk_reorient_hopfNeg_ne :
    LinkDiagram.mk (hopfNeg.reorient ![false, true]) ≠ LinkDiagram.mk hopfNeg ∧
      (hopfNeg.reorient ![false, true]).crossingNumber = hopfNeg.crossingNumber := by
  refine ⟨fun h => ?_, crossingNumber_reorient _ _⟩
  have h1 := writhe_eq_of_planeIsotopic (Quotient.exact h)
  rw [writhe_hopfNeg, writhe_reorient_hopfNeg_cases.1] at h1
  exact absurd h1 (by decide)

/-! ### Values -/

/-- The number of crossings of a link diagram: that of the plane diagrams of its class. -/
noncomputable def crossingNumber (d : LinkDiagram n) : ℕ :=
  Quotient.lift (s := isotopySetoid n) PlaneDiagram.crossingNumber
    (fun _ _ h => (crossingNumber_eq_of_planeIsotopic h).symm) d

/-- The writhe of a link diagram: that of the plane diagrams of its class. -/
noncomputable def writhe (d : LinkDiagram n) : ℤ :=
  Quotient.lift (s := isotopySetoid n) PlaneDiagram.writhe
    (fun _ _ h => (writhe_eq_of_planeIsotopic h).symm) d

/-- The round circle is a link diagram with one component and without crossings, and a diagram of
the unknot. -/
theorem crossingNumber_mk_roundPlane :
    crossingNumber (LinkDiagram.mk Example.roundPlane) = 0 ∧
      writhe (LinkDiagram.mk Example.roundPlane) = 0 ∧
      Example.roundPlane.IsDiagramOf Knot.unknot := by
  refine ⟨?_, ?_, Example.roundPlane_isProjectionOf_unknot.isDiagramOf⟩
  · show Example.roundPlane.crossingNumber = 0
    rw [PlaneDiagram.crossingNumber, Example.roundPlane_crossings, Set.ncard_empty]
  · show Example.roundPlane.writhe = 0
    rw [PlaneDiagram.writhe, Example.roundPlane_crossings, finsum_mem_empty]

/-- The plane diagram of the left-handed trefoil is a link diagram with three crossings and writhe
`-3`: all its crossings are negative.  Its mirror image has three crossings and writhe `3`: all
its crossings are positive. -/
theorem crossingNumber_writhe_mk_trefoilPlane :
    Example.trefoilPlane.IsDiagramOf Knot.leftTrefoil ∧
      crossingNumber (LinkDiagram.mk Example.trefoilPlane) = 3 ∧
      writhe (LinkDiagram.mk Example.trefoilPlane) = -3 ∧
      crossingNumber (LinkDiagram.mk Example.trefoilPlane.mirror) = 3 ∧
      writhe (LinkDiagram.mk Example.trefoilPlane.mirror) = 3 :=
  ⟨Example.trefoilPlane_isProjectionOf.isDiagramOf, Example.trefoilPlane_crossingNumber,
    writhe_trefoilPlane.1,
    (crossingNumber_mirror Example.trefoilPlane).trans Example.trefoilPlane_crossingNumber,
    writhe_trefoilPlane.2⟩

/-- Reversing some of the curves does not change the number of crossings of the link diagram, and
without directions the diagram is the same. -/
theorem crossingNumber_mk_reorient (D : PlaneDiagram n) (ε : Fin n → Bool) :
    crossingNumber (LinkDiagram.mk (D.reorient ε)) = crossingNumber (LinkDiagram.mk D) ∧
      D.UnorientedPlaneIsotopic (D.reorient ε) :=
  ⟨crossingNumber_reorient D ε, unorientedPlaneIsotopic_reorient D ε⟩

/-- Reversing the curve of a link diagram with one component does not change its writhe. -/
theorem writhe_mk_reorient_of_knot (D : PlaneDiagram 1) (ε : Fin 1 → Bool) :
    writhe (LinkDiagram.mk (D.reorient ε)) = writhe (LinkDiagram.mk D) :=
  writhe_reorient_of_knot D ε

/-- Reversing one of the two linked circles keeps the two crossings and turns the writhe `-2`
into `2`: both crossings change their sign. -/
theorem crossingNumber_writhe_mk_reorient_hopfNeg :
    crossingNumber (LinkDiagram.mk hopfNeg) = 2 ∧ writhe (LinkDiagram.mk hopfNeg) = -2 ∧
      crossingNumber (LinkDiagram.mk (hopfNeg.reorient ![false, true])) = 2 ∧
      writhe (LinkDiagram.mk (hopfNeg.reorient ![false, true])) = 2 :=
  ⟨crossingNumber_hopfNeg, writhe_hopfNeg,
    (crossingNumber_reorient hopfNeg _).trans crossingNumber_hopfNeg,
    writhe_reorient_hopfNeg_cases.1⟩

/-! ### No components -/

/-- Without components there is exactly one link diagram, the empty one. -/
theorem nonempty_zero_and_eq :
    Nonempty (LinkDiagram 0) ∧ ∀ d d' : LinkDiagram 0, d = d' := by
  refine ⟨⟨LinkDiagram.mk (PlaneExample.splitCircles 0)⟩, fun d d' => ?_⟩
  obtain ⟨D, rfl⟩ := Quotient.exists_rep d
  obtain ⟨D', rfl⟩ := Quotient.exists_rep d'
  exact Quotient.sound (planeIsotopic_of_isEmpty D D')

end Diagram.LinkDiagram.Sanity
