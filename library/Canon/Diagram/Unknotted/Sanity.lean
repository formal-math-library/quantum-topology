/-
Tests for unknotted link diagrams.
-/
import Canon.Diagram.Unknotted
import Canon.Diagram.FoxColouring.Sanity
import Canon.Diagram.Presents.Sanity
import Canon.Diagram.ReidemeisterEquivalence.Sanity
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.PolygonExamples
import Canon.Lemmas.Diagram.PolygonFamilies
import Canon.Lemmas.Diagram.PolygonRelabel
import Canon.Lemmas.Diagram.PolygonSmooth
import Canon.Lemmas.Diagram.PolygonStrands
import Canon.Lemmas.Diagram.UnknottedColouring

/-!
# Tests for `Diagram.PD.IsUnknotted`

* An unknotted diagram is the diagram of a polygonal knot: a link with one polygon.  It has one
  component, and every relabelling of it is unknotted.
* A diagram without crossings is unknotted exactly when it is a single loop.  So the round circle
  is unknotted, while the empty diagram and the diagrams of the unlinks with two or more
  components are not.
* All knots with a trivial diagram are ambient isotopic, so the knot with the trivial diagram in
  the definition may be chosen at will; it may also be replaced by the round circle, the unit
  circle of the horizontal plane.
* The two diagrams of the unknot with one crossing are unknotted.
* A diagram is unknotted exactly when its mirror image is.
* The standard diagram of the Hopf link is not unknotted.
* On an unknotted diagram every Fox colouring modulo an odd number is constant.  So the standard
  diagrams of the two trefoils and of the figure-eight knot, which are diagrams of knots, are not
  unknotted; no polygonal knot with one of these diagrams is ambient isotopic to the round
  circle, whichever knot is chosen.
* For a diagram without crossings, and for a diagram with a Fox colouring modulo an odd number
  with two colours, the knot with the given diagram in the definition may be chosen at will.
* An unknotted diagram is a diagram of a smooth knot, in the sense of the plane diagrams of
  smooth links: the corners of a polygonal knot can be rounded.
* An unknotted diagram with at most two crossings is a diagram of the standard smooth unknot, and
  a finite sequence of Reidemeister moves converts it to the trivial knot diagram.
* Reidemeister's criterion holds for the diagrams with at most one crossing and for the diagrams
  with a Fox colouring modulo an odd number with two colours: they are unknotted exactly when a
  finite sequence of Reidemeister moves converts them to the trivial knot diagram.
-/

namespace Diagram.Unknotted

open Diagram PolygonWitness PolygonExamples

open scoped Manifold

/-- An unknotted diagram is the diagram of a polygonal knot: of a link made of a single closed
polygon.  The link with the trivial diagram is connected, and an ambient isotopy keeps it so. -/
theorem exists_knot_of_isUnknotted {D : PD} (h : D.IsUnknotted) :
    ∃ (m : Fin 1 → ℕ) (v : (j : Fin 1) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)),
      D.IsDiagramOfPolygons v := by
  obtain ⟨k, m, v, k', m', v', D', h, h0, h1, h', hiso⟩ := h
  obtain rfl : k = 1 := h.eq_one_of_ambientIsotopic h' h0 h1 hiso
  exact ⟨m, v, h⟩

/-- An unknotted diagram is a knot diagram: it has one component. -/
theorem numComponents_eq_one_of_isUnknotted {D : PD} (h : D.IsUnknotted) :
    D.numComponentsB = 1 := by
  obtain ⟨m, v, hv⟩ := exists_knot_of_isUnknotted h
  exact hv.numComponents_eq

/-- Whether a diagram is unknotted does not depend on the labelling of its crossings and of the
darts at each crossing. -/
theorem isUnknotted_iff_of_iso {D D' : PD} (h : D.Iso D') : D.IsUnknotted ↔ D'.IsUnknotted := by
  constructor
  · rintro ⟨k, m, v, k₀, m₀, v₀, D₀, hv, h0, h1, h₀, hiso⟩
    exact ⟨k, m, v, k₀, m₀, v₀, D₀, hv.of_iso h, h0, h1, h₀, hiso⟩
  · rintro ⟨k, m, v, k₀, m₀, v₀, D₀, hv, h0, h1, h₀, hiso⟩
    exact ⟨k, m, v, k₀, m₀, v₀, D₀, hv.of_iso h.symm, h0, h1, h₀, hiso⟩

/-- A diagram without crossings is unknotted exactly when it is a single loop.  A flat triangle
has the diagram with one loop; with another number of loops, every link with the diagram has
another number of polygons. -/
theorem isUnknotted_iff_loops_eq_one {D : PD} (h0 : D.numCrossings = 0) :
    D.IsUnknotted ↔ D.loops = 1 := by
  constructor
  · intro h
    obtain ⟨m, v, hv⟩ := exists_knot_of_isUnknotted h
    exact hv.loops_eq h0
  · intro h1
    exact ⟨1, fun _ => 2, fun _ => triangle, 1, fun _ => 2, fun _ => triangle, D,
      isDiagramOfPolygons_triangle h0 h1, h0, h1, isDiagramOfPolygons_triangle h0 h1,
      Knot.AmbientIsotopic.refl _⟩

/-- The knot with a trivial diagram in the definition may be chosen at will: a diagram is
unknotted exactly when some polygonal link with this diagram is ambient isotopic to every
polygonal knot with a trivial diagram.  All such knots are ambient isotopic to each other. -/
theorem isUnknotted_iff_forall_trivial {D : PD} :
    D.IsUnknotted ↔ ∃ (k : ℕ) (m : Fin k → ℕ)
      (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)),
      D.IsDiagramOfPolygons v ∧ ∀ (k' : ℕ) (m' : Fin k' → ℕ)
        (v' : (j : Fin k') → Fin (m' j + 1) → EuclideanSpace ℝ (Fin 3)) (D' : PD),
        D'.numCrossings = 0 → D'.loops = 1 → D'.IsDiagramOfPolygons v' →
          Knot.AmbientIsotopic (polygonCarrier v) (polygonCarrier v') := by
  constructor
  · rintro ⟨k, m, v, k₀, m₀, v₀, D₀, h, h0, h1, h₀, hiso⟩
    exact ⟨k, m, v, h, fun k' m' v' D' h0' h1' h' =>
      hiso.trans (h₀.ambientIsotopic_of_trivial h0 h1 h' h0' h1')⟩
  · rintro ⟨k, m, v, h, hall⟩
    have ht : Example.unknot.IsDiagramOfPolygons (m := fun _ : Fin 1 => 2) fun _ => triangle :=
      isDiagramOfPolygons_triangle rfl rfl
    exact ⟨k, m, v, 1, fun _ => 2, fun _ => triangle, Example.unknot, h, rfl, rfl, ht,
      hall 1 (fun _ => 2) (fun _ => triangle) Example.unknot rfl rfl ht⟩

/-- A diagram is unknotted exactly when some polygonal link with this diagram is ambient isotopic
to the round circle: the unit circle of the horizontal plane of height `0`. -/
theorem isUnknotted_iff_ambientIsotopic_circle {D : PD} :
    D.IsUnknotted ↔ ∃ (k : ℕ) (m : Fin k → ℕ)
      (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)),
      D.IsDiagramOfPolygons v ∧ Knot.AmbientIsotopic (polygonCarrier v)
        {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0} := by
  have ht : Example.unknot.IsDiagramOfPolygons (m := fun _ : Fin 1 => 2) fun _ => triangle :=
    isDiagramOfPolygons_triangle rfl rfl
  constructor
  · rintro ⟨k, m, v, k₀, m₀, v₀, D₀, h, h0, h1, h₀, hiso⟩
    exact ⟨k, m, v, h, hiso.trans (h₀.ambientIsotopic_circle_of_trivial h0 h1)⟩
  · rintro ⟨k, m, v, h, hiso⟩
    exact ⟨k, m, v, 1, fun _ => 2, fun _ => triangle, Example.unknot, h, rfl, rfl, ht,
      hiso.trans (ht.ambientIsotopic_circle_of_trivial rfl rfl).symm⟩

/-- The mirror image of an unknotted diagram is unknotted: reflect both knots and the ambient
isotopy in the horizontal plane. -/
theorem isUnknotted_mirror {D : PD} (h : D.IsUnknotted) : D.mirror.IsUnknotted := by
  obtain ⟨k, m, v, k', m', v', D', h, h0, h1, h', hiso⟩ := h
  refine ⟨k, m, fun j i => Knot.mirrorMap (v j i), k', m', fun j i => Knot.mirrorMap (v' j i),
    D'.mirror, h.mirror, h0, h1, h'.mirror, ?_⟩
  have e := polygonCarrier_map Knot.mirrorMap.toLinearEquiv.toLinearMap.toAffineMap v
  have e' := polygonCarrier_map Knot.mirrorMap.toLinearEquiv.toLinearMap.toAffineMap v'
  have key := hiso.image Knot.mirrorMap.toHomeomorph
  exact e ▸ e' ▸ key

/-- A diagram is unknotted exactly when its mirror image is. -/
theorem isUnknotted_mirror_iff {D : PD} : D.mirror.IsUnknotted ↔ D.IsUnknotted :=
  ⟨fun h => D.mirror_mirror ▸ isUnknotted_mirror h, isUnknotted_mirror⟩

/-- Example: the round circle, the trivial knot diagram, is unknotted. -/
theorem isUnknotted_unknot : Example.unknot.IsUnknotted :=
  (isUnknotted_iff_loops_eq_one rfl).2 rfl

/-- Example: the diagram of the unknot with one negative crossing is unknotted.  It is the
diagram of a twisted quadrilateral, and a quarter turn of space about the first coordinate axis
moves this quadrilateral to one whose shadow has no crossing. -/
theorem isUnknotted_kinkNeg : Example.kinkNeg.IsUnknotted :=
  ⟨1, fun _ => 3, single skewQuad, 1, fun _ => 3, fun _ => turnedQuad, Example.unknot,
    skewQuad_isDiagramOfPolygons, rfl, rfl, isDiagramOfPolygons_turnedQuad rfl rfl,
    ambientIsotopic_skewQuad_turnedQuad⟩

/-- Example: the diagram of the unknot with one positive crossing, the mirror image of the
previous one, is unknotted. -/
theorem isUnknotted_kink : Example.kink.IsUnknotted := by
  have h : Example.kinkNeg.mirror = Example.kink := by
    unfold Example.kinkNeg Example.kink PD.mirror
    congr 1
    funext d
    simp [PD.overOfOdd]
  exact h ▸ isUnknotted_mirror isUnknotted_kinkNeg

/-- Non-example: the empty diagram is not unknotted. -/
theorem not_isUnknotted_empty : ¬ Example.empty.IsUnknotted := fun h =>
  absurd ((isUnknotted_iff_loops_eq_one rfl).1 h) (by decide)

/-- Non-example: the diagram of two disjoint round circles is not unknotted. -/
theorem not_isUnknotted_unlink_two : ¬ (Example.unlink 2).IsUnknotted := fun h =>
  absurd ((isUnknotted_iff_loops_eq_one rfl).1 h) (by decide)

/-- Non-example: the standard diagram of the Hopf link is not unknotted.  Every link with this
diagram has two polygons, because the arcs leaving the first crossing along one strand both end
on the same strand of the second crossing. -/
theorem not_isUnknotted_hopf : ¬ Example.hopf.IsUnknotted := fun h => by
  obtain ⟨m, v, hv⟩ := exists_knot_of_isUnknotted h
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have h2 : 2 ≤ 1 := hv.two_le_of_edge (c := (0 : Fin 2)) (c' := (1 : Fin 2)) (i := 3) hne rfl rfl
  omega

/-- On an unknotted diagram every Fox colouring modulo an odd number is constant: a colouring
with two colours gives the complement of every knot with this diagram a fundamental group that
is not commutative, unlike that of the complement of the round circle. -/
theorem foxColouring_dart_eq_of_isUnknotted {D : PD} {N : ℕ} (hN : Odd N) (h : D.IsUnknotted)
    (c : D.FoxColouring N) (d d' : D.Dart) : c.dart d = c.dart d' := by
  by_contra hne
  exact PD.not_isUnknotted_of_foxColouring hN c ⟨d, d', hne⟩ h

/-- The knot with the given diagram in the definition may be chosen at will, for a diagram without
crossings and for a diagram with a Fox colouring modulo an odd number with two colours: such a
diagram is unknotted exactly when it is the diagram of a polygonal link and every polygonal link
with this diagram is ambient isotopic to the round circle. -/
theorem isUnknotted_iff_forall_knot {D : PD}
    (hD : D.numCrossings = 0 ∨
      ∃ N : ℕ, Odd N ∧ ∃ c : D.FoxColouring N, ∃ d d', c.dart d ≠ c.dart d') :
    D.IsUnknotted ↔
      (∃ (k : ℕ) (m : Fin k → ℕ) (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)),
        D.IsDiagramOfPolygons v) ∧
      ∀ (k : ℕ) (m : Fin k → ℕ) (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)),
        D.IsDiagramOfPolygons v → Knot.AmbientIsotopic (polygonCarrier v)
          {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0} := by
  constructor
  · intro h
    refine ⟨?_, fun k m v hv => ?_⟩
    · obtain ⟨m, v, hv⟩ := exists_knot_of_isUnknotted h
      exact ⟨1, m, v, hv⟩
    · rcases hD with h0 | ⟨N, hN, c, hc⟩
      · exact hv.ambientIsotopic_circle_of_trivial h0 ((isUnknotted_iff_loops_eq_one h0).1 h)
      · exact absurd h (PD.not_isUnknotted_of_foxColouring hN c hc)
  · rintro ⟨⟨k, m, v, hv⟩, hall⟩
    exact isUnknotted_iff_ambientIsotopic_circle.2 ⟨k, m, v, hv, hall k m v hv⟩

/-- Non-example: the standard diagram of the left-handed trefoil, a knot diagram, is not
unknotted: it has a Fox 3-colouring with three colours. -/
theorem not_isUnknotted_trefoilLeft : ¬ Example.trefoilLeft.IsUnknotted :=
  PD.not_isUnknotted_of_foxColouring (N := 3) (by decide)
    (PD.FoxColouring.trefoilLeftColouring 0 1 (by decide))
    ⟨((0 : Fin 3), 0), ((0 : Fin 3), 1), by decide⟩

/-- Non-example: the standard diagram of the right-handed trefoil is not unknotted. -/
theorem not_isUnknotted_trefoilRight : ¬ Example.trefoilRight.IsUnknotted :=
  PD.not_isUnknotted_of_foxColouring (N := 3) (by decide)
    (PD.FoxColouring.trefoilRightColouring 0 1 (by decide))
    ⟨((0 : Fin 3), 0), ((0 : Fin 3), 1), by decide⟩

/-- Non-example: the standard diagram of the figure-eight knot is not unknotted: it has a Fox
colouring modulo `5` with more than one colour. -/
theorem not_isUnknotted_figureEight : ¬ Example.figureEight.IsUnknotted :=
  PD.not_isUnknotted_of_foxColouring (N := 5) (by decide)
    (PD.FoxColouring.figureEightColouring 0 1 (by decide))
    ⟨((0 : Fin 4), 1), ((1 : Fin 4), 1), by decide⟩

/-- For the diagram of the left-handed trefoil the choice of the knot in the definition does not
matter: no polygonal link with this diagram is ambient isotopic to the round circle. -/
theorem not_ambientIsotopic_unknot_of_trefoilLeft {k : ℕ} {m : Fin k → ℕ}
    {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
    (h : Example.trefoilLeft.IsDiagramOfPolygons v) :
    ¬ Knot.AmbientIsotopic (polygonCarrier v)
      {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0} := fun hiso =>
  not_isUnknotted_trefoilLeft (isUnknotted_iff_ambientIsotopic_circle.2 ⟨k, m, v, h, hiso⟩)

/-- Example: the hexagon with the diagram of the left-handed trefoil is a knotted polygon: no
ambient isotopy moves it onto the round circle. -/
theorem not_ambientIsotopic_trefoilHexagon_unknot :
    ¬ Knot.AmbientIsotopic (polygonCarrier (single trefoilHexagon))
      {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0} :=
  not_ambientIsotopic_unknot_of_trefoilLeft trefoilHexagon_isDiagramOfPolygons

/-- An unknotted diagram is, suitably directed, a diagram of a smooth knot, in the sense of the
plane diagrams of smooth links: of a knot that rounds the corners of a polygonal knot with the
diagram. -/
theorem exists_isDiagramOf_of_isUnknotted {D : PD} (h : D.IsUnknotted) :
    ∃ (o : D.Orientation)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      D.IsDiagramOf o L := by
  obtain ⟨m, v, hv⟩ := exists_knot_of_isUnknotted h
  obtain ⟨o, L, ho, -⟩ := hv.exists_isDiagramOf_nearIso
  exact ⟨o, L, ho⟩

/-- One half of Reidemeister's criterion, for small diagrams: an unknotted diagram with at most
two crossings is, suitably directed, a diagram of the standard smooth unknot, the round circle,
and a finite sequence of relabellings and Reidemeister moves converts it to the trivial knot
diagram. -/
theorem reidemeisterEquivalent_unknot_of_isUnknotted {D : PD} (h : D.IsUnknotted)
    (h2 : D.numCrossings ≤ 2) :
    (∃ o : D.Orientation, D.IsDiagramOf o Knot.unknot) ∧
      D.ReidemeisterEquivalent Example.unknot := by
  obtain ⟨o, L, ho⟩ := exists_isDiagramOf_of_isUnknotted h
  have ho' : D.IsDiagramOf o Knot.unknot :=
    ho.of_isotopic (PD.PresentsSanity.isotopic_unknot_of_numCrossings_le_two D o L ho h2)
  exact ⟨⟨o, ho'⟩, ho'.reidemeisterEquivalent
    (PD.PresentsSanity.isDiagramOf_unknot (Example.unlinkOrientation 1 fun _ => true))⟩

/-- The arcs that join the darts `0`, `3` and the darts `1`, `2` of a single crossing can be drawn
in the plane: they close the crossing to a curl. -/
instance isPlanarPairing_turned :
    Fact (IsPlanarPairing fun d : Fin 1 × ZMod 4 => (d.1, 3 - d.2)) :=
  ⟨by decide⟩

set_option maxRecDepth 100000 in
/-- A diagram with one crossing and one component is a relabelling of one of the two diagrams of
the unknot with one crossing: of the three ways to join the four darts of the crossing by two
arcs, two can be drawn in the plane, and each of them gives a curl. -/
theorem iso_kink_or_kinkNeg {D : PD} (h1 : D.numCrossings = 1) (hc : D.numComponentsB = 1) :
    D.Iso Example.kink ∨ D.Iso Example.kinkNeg := by
  obtain @⟨n, edge, ee, en, isOver, ir, loops, hp⟩ := D
  dsimp only at h1
  subst h1
  have hedge : ∀ f : Fin 1 × ZMod 4 → Fin 1 × ZMod 4, (∀ d, f (f d) = d) → (∀ d, f d ≠ d) →
      f = Example.kinkEdge ∨ f = (fun d => (d.1, 3 - d.2)) ∨ f = fun d => (d.1, d.2 + 2) := by
    decide
  have hover : ∀ g : Fin 1 × ZMod 4 → Bool, (∀ c i, g (c, i + 1) = !g (c, i)) →
      g = PD.overOfOdd (fun _ => true) ∨ g = PD.overOfOdd (fun _ => false) := by
    decide
  -- the number of components and the relabelling, for each of the three ways
  have hkink : ∀ (b : Bool) (ee : ∀ d, Example.kinkEdge (Example.kinkEdge d) = d)
      (en : ∀ d, Example.kinkEdge d ≠ d)
      (ir : ∀ c i, PD.overOfOdd (fun _ : Fin 1 => b) (c, i + 1) =
        !PD.overOfOdd (fun _ : Fin 1 => b) (c, i)),
      PD.numComponentsB ⟨1, Example.kinkEdge, ee, en, PD.overOfOdd (fun _ => b), ir, 0⟩ = 1 ∧
        (PD.Iso ⟨1, Example.kinkEdge, ee, en, PD.overOfOdd (fun _ => b), ir, 0⟩ Example.kink ∨
          PD.Iso ⟨1, Example.kinkEdge, ee, en, PD.overOfOdd (fun _ => b), ir, 0⟩
            Example.kinkNeg) := by
    decide
  have hturned : ∀ (b : Bool)
      (ee : ∀ d : Fin 1 × ZMod 4, ((d.1, 3 - d.2).1, 3 - (d.1, 3 - d.2).2) = d)
      (en : ∀ d : Fin 1 × ZMod 4, (d.1, 3 - d.2) ≠ d)
      (ir : ∀ c i, PD.overOfOdd (fun _ : Fin 1 => b) (c, i + 1) =
        !PD.overOfOdd (fun _ : Fin 1 => b) (c, i)),
      PD.numComponentsB ⟨1, fun d => (d.1, 3 - d.2), ee, en, PD.overOfOdd (fun _ => b), ir, 0⟩ = 1 ∧
        (PD.Iso ⟨1, fun d => (d.1, 3 - d.2), ee, en, PD.overOfOdd (fun _ => b), ir, 0⟩
            Example.kink ∨
          PD.Iso ⟨1, fun d => (d.1, 3 - d.2), ee, en, PD.overOfOdd (fun _ => b), ir, 0⟩
            Example.kinkNeg) := by
    decide
  have hcrossed : ¬ IsPlanarPairing fun d : Fin 1 × ZMod 4 => (d.1, d.2 + 2) := by decide
  rcases hedge edge ee en with rfl | rfl | rfl <;> rcases hover isOver ir with rfl | rfl
  · obtain ⟨h2, h3⟩ := hkink true ee en ir
    have hc' : PD.numComponentsB
        ⟨1, Example.kinkEdge, ee, en, PD.overOfOdd (fun _ => true), ir, 0⟩ + loops = 1 := hc
    obtain rfl : loops = 0 := by omega
    exact h3
  · obtain ⟨h2, h3⟩ := hkink false ee en ir
    have hc' : PD.numComponentsB
        ⟨1, Example.kinkEdge, ee, en, PD.overOfOdd (fun _ => false), ir, 0⟩ + loops = 1 := hc
    obtain rfl : loops = 0 := by omega
    exact h3
  · obtain ⟨h2, h3⟩ := hturned true ee en ir
    have hc' : PD.numComponentsB
        ⟨1, fun d => (d.1, 3 - d.2), ee, en, PD.overOfOdd (fun _ => true), ir, 0⟩ + loops = 1 := hc
    obtain rfl : loops = 0 := by omega
    exact h3
  · obtain ⟨h2, h3⟩ := hturned false ee en ir
    have hc' : PD.numComponentsB
        ⟨1, fun d => (d.1, 3 - d.2), ee, en, PD.overOfOdd (fun _ => false), ir, 0⟩ + loops = 1 := hc
    obtain rfl : loops = 0 := by omega
    exact h3
  · exact absurd hp.out hcrossed
  · exact absurd hp.out hcrossed

/-- **Reidemeister's criterion**, on the diagrams that the tests above decide.  A diagram with at
most one crossing, or with a Fox colouring modulo an odd number with two colours, is unknotted
exactly when a finite sequence of relabellings and Reidemeister moves converts it to the trivial
knot diagram.  Without crossings, both say that the diagram is a single loop; with one crossing,
both say that the diagram is one of the two diagrams of the unknot with one crossing, up to a
relabelling; with such a colouring, neither holds, as the moves keep the number of Fox colourings
and the trivial knot diagram has only the constant ones. -/
theorem isUnknotted_iff_reidemeisterEquivalent_unknot {D : PD}
    (hD : D.numCrossings ≤ 1 ∨
      ∃ N : ℕ, Odd N ∧ ∃ c : D.FoxColouring N, ∃ d d', c.dart d ≠ c.dart d') :
    D.IsUnknotted ↔ D.ReidemeisterEquivalent Example.unknot := by
  rcases hD with hle | ⟨N, hN, c, d, d', hne⟩
  · refine ⟨fun h => (reidemeisterEquivalent_unknot_of_isUnknotted h (by omega)).2, fun h => ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle with h0 | h1
    · have h2 := h.numFoxColourings_eq 2
      rw [PD.numFoxColourings_of_numCrossings_eq_zero D h0, PD.numFoxColourings_unknot] at h2
      exact (isUnknotted_iff_loops_eq_one h0).2
        (Nat.pow_right_injective (le_refl 2) (h2.trans (pow_one 2).symm))
    · have hc : D.numComponentsB = 1 :=
        (PD.ReidemeisterEquivalence.numComponents_eq_of_reidemeisterEquivalent h).trans
          (by decide)
      rcases iso_kink_or_kinkNeg h1 hc with hiso | hiso
      · exact (isUnknotted_iff_of_iso hiso).2 isUnknotted_kink
      · exact (isUnknotted_iff_of_iso hiso).2 isUnknotted_kinkNeg
  · have hN0 : NeZero N := ⟨fun h => by
      subst h
      exact absurd hN (by decide)⟩
    refine iff_of_false (PD.not_isUnknotted_of_foxColouring hN c ⟨d, d', hne⟩) fun h => ?_
    have hfin := PD.FoxColouring.finite D N
    have hcard := h.numFoxColourings_eq N
    rw [PD.numFoxColourings_unknot] at hcard
    -- the constant colourings and the given one
    have hinj : Function.Injective
        (fun o : Option (ZMod N) => o.elim c (PD.FoxColouring.const D)) := by
      rintro (_ | a) (_ | b) hab
      · rfl
      · exact absurd ((congrArg (fun c : D.FoxColouring N => c.dart d) hab).trans
          (congrArg (fun c : D.FoxColouring N => c.dart d') hab).symm) hne
      · exact absurd ((congrArg (fun c : D.FoxColouring N => c.dart d) hab).symm.trans
          (congrArg (fun c : D.FoxColouring N => c.dart d') hab)) hne
      · exact congrArg some (congrArg (fun c : D.FoxColouring N => c.dart d) hab)
    have hle := Nat.card_le_card_of_injective _ hinj
    rw [Finite.card_option, Nat.card_zmod] at hle
    unfold PD.numFoxColourings at hcard
    omega

end Diagram.Unknotted
