/-
Tests for the vertical projection of a link and for diagrams of links.
-/
import Canon.Diagram.Projection
import Canon.Knot.Standard
import Canon.Lemmas.Diagram.ExistsDiagram
import Canon.Lemmas.Diagram.HopfProjection
import Canon.Lemmas.Diagram.MoveLink
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneCircles
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.PlaneIsotopyLink
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Diagram.PlaneProjectionEq
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Diagram.PlaneUnique
import Canon.Lemmas.Knot.AffineFamily
import Canon.Lemmas.Knot.CircleDiagram
import Canon.Lemmas.Knot.KinkKnot
import Canon.Lemmas.Knot.LinkingIntegral
import Canon.Lemmas.Knot.PushoffLinkingNumber
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.SplitExamples
import Canon.Lemmas.Knot.TrefoilKnotted

/-!
# Tests for `Diagram.PlaneDiagram.IsProjectionOf` and `Diagram.PlaneDiagram.IsDiagramOf`

The vertical projection.

* Values: `(x, y, z)` goes to `(x, y)`.

Projections of links.

* Examples: the figure eight with the branch through the parameter `0` above is the projection of
  the kinked unknots `t ↦ (sin t, sin t * cos t, cos t + c)`, at every height `c`; the round circle
  is the projection of the unknot; two stacked circles are the projection of a link with two
  components; two round circles that meet at two points are the projection of the flattened Hopf
  link; every link in general position has a projection.
* Non-examples: the figure eight with the other branch above is not the projection of the kinked
  unknot; the round circle is not the projection of the kinked unknot, nor the figure eight that of
  the unknot.
* Properties: a link has at most one projection; every diagram is a projection, and the link over
  it is unique up to isotopy; at a crossing the two points of the link have different heights, the
  higher one on the overcrossing; the crossings are the points over which the link passes twice;
  reflecting the link in a horizontal plane switches all crossings; relabelling and reversing
  components of the link does the same to the projection.

Diagrams of links.

* Examples: the round circle and the figure eight are diagrams of the unknot; a projection of a
  link is a diagram of it; every link has a diagram and every diagram is a diagram of a link; the
  curve with three crossings under the left trefoil is a diagram of exactly the knots isotopic to
  the left trefoil, and its mirror image is a diagram of the right trefoil; a projection of the
  flattened Hopf link is a diagram of the Hopf link.
* Non-examples: neither the round circle nor the figure eight is a diagram of the left trefoil;
  two disjoint circles are not a diagram of the Hopf link, a diagram of the Hopf link with one
  component reversed is not a diagram of the Hopf link, and neither is the mirror image of a
  projection of the flattened Hopf link; a diagram of the Hopf link with a distant circle, with the
  distant circle given the number of one of the linked ones, is not a diagram of that link; the
  figure eight is a diagram of the unknot without being its projection; the trefoil diagram and its
  mirror image are not diagrams of the unknot.
* Properties: the links with a given diagram form exactly one isotopy class; changes of parameter
  that keep the directions of the circles do not matter; isotopies of the
  plane and Reidemeister moves keep the link of a diagram; mirror images, relabelling and
  reversal; any direction of space may be taken as the vertical one: the picture of a link seen
  along the direction `(sin φ sin ψ, sin φ cos ψ, cos φ)` is a diagram of the link.
* The other form: knot diagrams given as maps of the unit circle into the plane, `KnotDiagram`, are
  the plane diagrams with one component, and they are diagrams of the same knots.

The sign convention.

* Values: the sign of a crossing of a projection is the sign of the basis formed by the horizontal
  parts of the velocity of the upper branch and of the velocity of the lower branch, in this
  order; the crossing under the kinked unknot is positive, with the heights and the velocities
  written out; all crossings under the left trefoil are negative; the round circle and the figure
  eight, two diagrams of the unknot, have the writhes `0` and `1`.
-/

namespace Diagram

namespace PlaneDiagram

open scoped Manifold ContDiff

variable {n : ℕ}

/-! ### The vertical projection -/

/-- The vertical projection forgets the third coordinate. -/
theorem vertProj_mk : ∀ x y z : ℝ,
    vertProj (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) = !₂[x, y] := by
  intro x y z
  ext k
  fin_cases k <;> simp [vertProj]

/-- Two points of space have the same vertical projection exactly if their first two coordinates
agree. -/
theorem vertProj_eq_iff (p q : EuclideanSpace ℝ (Fin 3)) :
    vertProj p = vertProj q ↔ p 0 = q 0 ∧ p 1 = q 1 := by
  constructor
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp only [vertProj_apply_zero, vertProj_apply_one] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    ext k
    fin_cases k
    · simpa [vertProj] using h0
    · simpa [vertProj] using h1

/-! ### Projections: examples -/

/-- The figure eight, with the branch through the parameter `0` above, is the vertical projection
of the kinked unknot at any height `c`: over the crossing the point of parameter `0` is the higher
one, whatever the heights are compared with the other coordinates. -/
theorem kinkPlane_isProjectionOf_kinkKnot :
    ∀ c : ℝ, Example.kinkPlane.IsProjectionOf (Knot.kinkKnot c) := by
  intro c
  refine ⟨fun i t => ?_, fun i j s t h hne => ?_⟩
  · ext k
    fin_cases k
    · simp [vertProj, Example.kinkPlane_apply, kinkCurve, Knot.kinkKnot_apply, Knot.kinkKnotCurve]
    · simp [vertProj, Example.kinkPlane_apply, kinkCurve, Knot.kinkKnot_apply, Knot.kinkKnotCurve]
  · rw [Example.kinkPlane_isOver_iff, Knot.kinkKnot_apply_two, Knot.kinkKnot_apply_two]
    obtain ⟨-, -, hc, hor⟩ := kinkCurve_double_point h
      fun hk => hne ⟨Subsingleton.elim i j, hk⟩
    rcases hor with h1 | h1
    · rw [h1] at hc ⊢
      constructor
      · intro _
        linarith
      · intro _
        rfl
    · rw [h1] at hc ⊢
      constructor
      · intro h2
        norm_num at h2
      · intro h2
        linarith

/-- The round circle is the vertical projection of the unknot. -/
theorem roundPlane_isProjectionOf_unknot : Example.roundPlane.IsProjectionOf Knot.unknot := by
  refine ⟨fun i t => ?_, fun i j s t h hne => ?_⟩
  · ext k
    fin_cases k
    · show Real.cos t = vertProj (Knot.unknotCurve t) 0
      simp [vertProj, Knot.unknotCurve]
    · show Real.sin t = vertProj (Knot.unknotCurve t) 1
      simp [vertProj, Knot.unknotCurve]
  · exact absurd ⟨Subsingleton.elim i j, roundCurve_injective h⟩ hne

/-- Two circles, one above the other and meeting in two points of the plane, as the projection of
a link with two components. -/
theorem stackedCircles_isProjectionOf_stackedLink :
    PlaneExample.stackedCircles.IsProjectionOf PlaneExample.stackedLink :=
  PlaneExample.stackedCircles_isProjectionOf

/-- Every link in general position with respect to the vertical direction is projected onto a
diagram: if the horizontal part of its velocity vanishes nowhere, the projections of two branches
through one point of the plane are transversal, and no three points of the link lie on one
vertical line. -/
theorem exists_isProjectionOf_of_regular
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (himm : ∀ i t, vertProj (deriv (L i) t) ≠ 0)
    (htrans : ∀ i j s t, vertProj (L i s) = vertProj (L j t) → ¬ SameParam i j s t →
      LinearIndependent ℝ ![vertProj (deriv (L i) s), vertProj (deriv (L j) t)])
    (htriple : ∀ i j k s t u, vertProj (L i s) = vertProj (L j t) →
      vertProj (L j t) = vertProj (L k u) →
      SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u) :
    ∃ D : PlaneDiagram n, D.IsProjectionOf L :=
  ⟨ofLink L himm htrans htriple, isProjectionOf_ofLink L himm htrans htriple⟩

/-! ### Projections: non-examples -/

/-- The figure eight with the other branch above is not the projection of the kinked unknot: the
choice of the overcrossing matters. -/
theorem not_mirror_kinkPlane_isProjectionOf_kinkKnot :
    ¬ Example.kinkPlane.mirror.IsProjectionOf (Knot.kinkKnot 0) := by
  intro h
  have hmirror : Example.kinkPlane.mirror 0 0 = Example.kinkPlane.mirror 0 Real.pi :=
    Example.kinkPlane_zero_eq_pi 0 0
  have h1 := (h.2 0 0 0 Real.pi hmirror (Example.not_sameParam_zero_pi 0 0)).2 (by
    rw [Knot.kinkKnot_apply_two, Knot.kinkKnot_apply_two, Real.cos_zero, Real.cos_pi]
    norm_num)
  exact h1.2 (Example.kinkPlane_isOver_zero 0)

/-- The round circle is not the projection of the kinked unknot: the curves matter. -/
theorem not_roundPlane_isProjectionOf_kinkKnot :
    ¬ Example.roundPlane.IsProjectionOf (Knot.kinkKnot 0) := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) (h.1 0 0)
  simp only [vertProj_apply_zero, Knot.kinkKnot_apply_zero, Example.roundPlane_apply,
    roundCurve_apply_zero, Real.cos_zero, Real.sin_zero] at h0
  exact one_ne_zero h0

/-- The figure eight is not the projection of the unknot. -/
theorem not_kinkPlane_isProjectionOf_unknot : ¬ Example.kinkPlane.IsProjectionOf Knot.unknot := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) (h.1 0 0)
  have h1 : Knot.unknot 0 0 0 = Real.cos 0 := rfl
  simp only [vertProj_apply_zero, h1, Example.kinkPlane_apply, kinkCurve_apply_zero,
    Real.cos_zero, Real.sin_zero] at h0
  exact zero_ne_one h0

/-! ### Projections: properties -/

/-- A link has at most one vertical projection. -/
theorem isProjectionOf_unique {D D' : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) (h' : D'.IsProjectionOf L) : D = D' :=
  h.diagram_eq h'

/-- Every plane diagram is the vertical projection of a link. -/
theorem isProjectionOf_exists (D : PlaneDiagram n) :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      D.IsProjectionOf L :=
  D.exists_isProjectionOf

/-- Two links with the same vertical projection are isotopic. -/
theorem isProjectionOf_isotopic {D : PlaneDiagram n}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) (h' : D.IsProjectionOf L') : L.IsotopicB L' :=
  h.isotopic h'

/-- At a crossing of the projection the two points of the link have different heights, and the
overcrossing is the branch of the higher one. -/
theorem isProjectionOf_heights {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) {i j : Fin n} {s t : ℝ} (hD : D i s = D j t)
    (hne : ¬ SameParam i j s t) :
    (D.IsOver i s ∧ L j t 2 < L i s 2) ∨ (¬ D.IsOver i s ∧ L i s 2 < L j t 2) :=
  h.height_lt_or hD hne

/-- Any smooth periodic height functions on the circles of a diagram that are larger on the
overcrossing at every crossing are the heights of a link over the diagram. -/
theorem isProjectionOf_of_height (D : PlaneDiagram n) (h : Fin n → ℝ → ℝ)
    (h1 : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (h i)) (h2 : ∀ i, Function.Periodic (h i) (2 * Real.pi))
    (h3 : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t → (D.IsOver i s ↔ h j t < h i s)) :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      D.IsProjectionOf L ∧ ∀ i t, L i t 2 = h i t :=
  D.exists_isProjectionOf_of_height h h1 h2 h3

/-- The crossings of the projection of a link are the points of the plane over which the link
passes twice. -/
theorem isProjectionOf_crossings {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ D.crossings ↔
      ∃ i j s t, vertProj (L i s) = p ∧ vertProj (L j t) = p ∧ ¬ SameParam i j s t :=
  h.mem_crossings_iff

/-- The projection of the mirror image of a link in a horizontal plane is the mirror image of the
projection: the same curves with all crossings switched. -/
theorem isProjectionOf_mirror {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) : D.mirror.IsProjectionOf L.mirror :=
  h.mirror

/-- Relabelling the components of a link relabels the components of its projection. -/
theorem isProjectionOf_reindex {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) (σ : Equiv.Perm (Fin n)) :
    (D.reindex σ).IsProjectionOf (L.reindex σ) :=
  h.reindex σ

/-- Reversing some components of a link reverses the same components of its projection. -/
theorem isProjectionOf_reorient {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) (ε : Fin n → Bool) :
    (D.reorient ε).IsProjectionOf (L.reorient ε) :=
  h.reorient ε

/-! ### Diagrams of links: examples -/

/-- The projection of a link is a diagram of it. -/
theorem isDiagramOf_of_isProjectionOf {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) : D.IsDiagramOf L :=
  h.isDiagramOf

/-- The round circle is a diagram of the unknot. -/
theorem roundPlane_isDiagramOf_unknot : Example.roundPlane.IsDiagramOf Knot.unknot :=
  roundPlane_isProjectionOf_unknot.isDiagramOf

/-- The figure eight is a diagram of the unknot, although it is not its projection: the kinked
unknot over it is isotopic to the unknot. -/
theorem kinkPlane_isDiagramOf_unknot : Example.kinkPlane.IsDiagramOf Knot.unknot :=
  ⟨Knot.kinkKnot 0, (Knot.kinkKnot_isotopic_unknot 0).symm, kinkPlane_isProjectionOf_kinkKnot 0⟩

/-- The figure eight with the other branch above is a diagram of the unknot as well. -/
theorem mirror_kinkPlane_isDiagramOf_unknot : Example.kinkPlane.mirror.IsDiagramOf Knot.unknot := by
  have h := kinkPlane_isDiagramOf_unknot.mirror
  have hu : Knot.unknot.mirror = Knot.unknot := by
    ext i t k
    have hap : Knot.unknot.mirror i t = !₂[Knot.unknot i t 0, Knot.unknot i t 1,
      -Knot.unknot i t 2] := rfl
    have h2 : Knot.unknot i t 2 = 0 := rfl
    rw [hap, h2, neg_zero]
    fin_cases k <;> rfl
  rwa [hu] at h

/-- Every link in `ℝ³` has a plane diagram. -/
theorem link_exists_isDiagramOf
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ D : PlaneDiagram n, D.IsDiagramOf L :=
  L.exists_isDiagramOf

/-- Every plane diagram is a diagram of a link. -/
theorem isDiagramOf_exists (D : PlaneDiagram n) :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      D.IsDiagramOf L :=
  D.exists_isDiagramOf

/-! ### Diagrams of links: properties -/

/-- Two links with a common diagram are isotopic. -/
theorem isDiagramOf_isotopic {D : PlaneDiagram n}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsDiagramOf L) (h' : D.IsDiagramOf L') : L.IsotopicB L' :=
  h.isotopic h'

/-- Isotopic links have the same diagrams. -/
theorem isDiagramOf_congr {D : PlaneDiagram n}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : L.IsotopicB L') : D.IsDiagramOf L ↔ D.IsDiagramOf L' :=
  ⟨fun h => h.of_isotopic hL, fun h => h.of_isotopic hL.symm⟩

/-- The links with the diagram `D` are exactly the links isotopic to a given link that projects
onto `D`: one isotopy class. -/
theorem isDiagramOf_iff_isotopic {D : PlaneDiagram n}
    {L₀ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h₀ : D.IsProjectionOf L₀) : D.IsDiagramOf L ↔ L.IsotopicB L₀ :=
  h₀.isDiagramOf_iff_isotopic

/-- The parametrization of a link does not matter beyond the directions of its components: a link
and the same link with its circles reparametrized by orientation-preserving diffeomorphisms have
the same diagrams. -/
theorem isDiagramOf_reparam {D : PlaneDiagram n}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (φ : Fin n → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi)
    (h : ∀ i t, L' i t = L i (φ i t)) : D.IsDiagramOf L ↔ D.IsDiagramOf L' :=
  isDiagramOf_congr (Knot.Link.isotopic_of_reparam φ hφ hpos hper h)

/-- A knot has the round circle as a diagram exactly if it is trivial. -/
theorem roundPlane_isDiagramOf_iff
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    Example.roundPlane.IsDiagramOf K ↔ K.IsotopicB Knot.unknot :=
  roundPlane_isProjectionOf_unknot.isDiagramOf_iff_isotopic

/-- An isotopy of the plane carries a diagram of a link to a diagram of the same link, with the
components numbered as the isotopy carries them: for a suitable permutation `σ`, the links with
the diagram `D` are the links whose relabelling by `σ` has the diagram `D'`. -/
theorem isDiagramOf_planeIsotopic {D D' : PlaneDiagram n} (h : D.PlaneIsotopic D') :
    ∃ σ : Equiv.Perm (Fin n),
      ∀ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        D.IsDiagramOf L ↔ D'.IsDiagramOf (L.reindex σ) :=
  h.exists_isDiagramOf_iff

/-- An isotopy of the plane carries a diagram of a knot to a diagram of the same knot. -/
theorem isDiagramOf_planeIsotopic_of_knot {D D' : PlaneDiagram 1} (h : D.PlaneIsotopic D')
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : D.IsDiagramOf K) : D'.IsDiagramOf K :=
  h.isDiagramOf hK

/-- A Reidemeister move carries a diagram of a link to a diagram of the same link. -/
theorem isDiagramOf_reidemeisterMove {D D' : PlaneDiagram n} (h : D.IsReidemeisterMove D')
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    D.IsDiagramOf L ↔ D'.IsDiagramOf L :=
  h.isDiagramOf_iff L

/-- The mirror image of a diagram is a diagram of the mirror image of the link. -/
theorem isDiagramOf_mirror {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsDiagramOf L) : D.mirror.IsDiagramOf L.mirror :=
  h.mirror

/-- A diagram with relabelled components is a diagram of the link with relabelled components. -/
theorem isDiagramOf_reindex {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsDiagramOf L) (σ : Equiv.Perm (Fin n)) : (D.reindex σ).IsDiagramOf (L.reindex σ) :=
  h.reindex σ

/-- A diagram with some components reversed is a diagram of the link with the same components
reversed. -/
theorem isDiagramOf_reorient {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsDiagramOf L) (ε : Fin n → Bool) : (D.reorient ε).IsDiagramOf (L.reorient ε) :=
  h.reorient ε

/-- Any direction of space may be taken as the vertical one.  Let `L'` be the link `L` turned by
the angle `ψ` about the third coordinate axis and then by the angle `φ` about the first one, so
that the height of a point of `L'` is the scalar product of the point of `L` with the unit vector
`(sin φ sin ψ, sin φ cos ψ, cos φ)`, a vector with arbitrary spherical coordinates.  The projection
of `L'`, the picture of `L` with this vector as the vertical direction, is a diagram of `L`. -/
theorem isDiagramOf_of_isProjectionOf_rotation {D : PlaneDiagram n}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} (φ ψ : ℝ)
    (h : ∀ i t, L' i t =
      !₂[L i t 0 * Real.cos ψ - L i t 1 * Real.sin ψ,
        (L i t 0 * Real.sin ψ + L i t 1 * Real.cos ψ) * Real.cos φ - L i t 2 * Real.sin φ,
        (L i t 0 * Real.sin ψ + L i t 1 * Real.cos ψ) * Real.sin φ + L i t 2 * Real.cos φ])
    (hD : D.IsProjectionOf L') : D.IsDiagramOf L := by
  have hinj : Function.Injective (InnerProductGeometry.planeRotation
      (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.single 1 (1 : ℝ)) ψ) :=
    (InnerProductGeometry.planeRotationEquiv _ _ (by simp) (by simp)
      (by simp [EuclideanSpace.inner_single_left]) ψ).injective
  have h1 : L.IsotopicB (L.mapAffine _ hinj 0) :=
    Knot.Link.isotopic_of_rotation_third_axis_add ψ 0 fun i t => by
      rw [Knot.Link.mapAffine_apply, Knot.planeRotation_single_zero_one]
  refine ⟨L', h1.trans (Knot.Link.isotopic_of_rotation_first_axis_add φ 0 fun i t => ?_), hD⟩
  rw [h, Knot.Link.mapAffine_apply, Knot.planeRotation_single_zero_one]
  simp

/-- The other form.  A `KnotDiagram` is a map of the unit circle into `ℝ × ℝ` with a set of points
of the circle that pass over.  Read along `t ↦ exp (i t)` it is a plane diagram with one component;
every plane diagram with one component comes from exactly one of them, and the two are diagrams of
the same knots. -/
theorem toPlane_bijective_and_isDiagramOf_iff :
    Function.Bijective KnotDiagram.toPlane ∧ ∀ (D : KnotDiagram)
      (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      D.toPlane.IsDiagramOf K ↔ D.IsDiagramOf K.knotType := by
  have hD : ∀ D : KnotDiagram, KnotDiagram.ofPlane D.toPlane = D := by
    rintro ⟨f, _, _, _, _, o, _, _⟩
    simp only [KnotDiagram.ofPlane, KnotDiagram.mk.injEq]
    refine ⟨funext fun z => ?_, Set.ext fun z => ?_⟩
    · rw [KnotDiagram.toPlane_apply, ContinuousLinearEquiv.symm_apply_apply, Circle.exp_arg]
    · show Circle.exp (Complex.arg z) ∈ o ↔ z ∈ o
      rw [Circle.exp_arg]
  refine ⟨⟨fun D D' h => by rw [← hD D, h, hD], fun P => ⟨_, KnotDiagram.toPlane_ofPlane P⟩⟩,
    fun D K => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [← K.toParametrizedKnot_toLink] at h
    exact hD D ▸ KnotDiagram.isDiagramOf_ofPlane h
  · exact K.toParametrizedKnot_toLink ▸ KnotDiagram.IsDiagramOf.toPlane h

/-! ### Diagrams of links: non-examples -/

/-- The round circle is not a diagram of the left trefoil. -/
theorem not_roundPlane_isDiagramOf_leftTrefoil :
    ¬ Example.roundPlane.IsDiagramOf Knot.leftTrefoil := fun h =>
  Knot.not_isotopic_leftTrefoil_unknot (h.isotopic roundPlane_isDiagramOf_unknot)

/-- The figure eight is not a diagram of the left trefoil. -/
theorem not_kinkPlane_isDiagramOf_leftTrefoil :
    ¬ Example.kinkPlane.IsDiagramOf Knot.leftTrefoil := fun h =>
  Knot.not_isotopic_leftTrefoil_unknot (h.isotopic kinkPlane_isDiagramOf_unknot)

/-- Two disjoint circles are not a diagram of the Hopf link. -/
theorem not_splitCircles_isDiagramOf_hopfLink :
    ¬ (PlaneExample.splitCircles 2).IsDiagramOf Knot.hopfLink := fun h =>
  Knot.not_isotopic_hopfLink_unlink
    (h.isotopic (PlaneExample.splitCircles_isDiagramOf_unlink 2))

/-- For links with more than one component the directions of the components matter: a diagram of
the Hopf link (there are such diagrams, by `link_exists_isDiagramOf`) with its first component
reversed is not a diagram of the Hopf link.  It is a diagram of the Hopf link with its first
component reversed (`isDiagramOf_reorient`), whose Gauss linking integral is the opposite one. -/
theorem not_reorient_isDiagramOf_hopfLink {D : PlaneDiagram 2} (h : D.IsDiagramOf Knot.hopfLink) :
    ¬ (D.reorient ![true, false]).IsDiagramOf Knot.hopfLink := fun h' => by
  have h1 := ((h.reorient ![true, false]).isotopic h').linkingIntegral_eq (i := 0) (j := 1)
    (by decide)
  rw [Knot.Link.linkingIntegral_reorient_of_ne _ (by decide)] at h1
  have h2 := Knot.linkingIntegral_hopfLink_neg (i := 0) (j := 1) (by decide)
  linarith

/-- The numbers of the components matter: the link made of the Hopf link and a distant circle has
linked components `0`, `1` and unlinked components `0`, `2`, so a diagram of it with the numbers
`1` and `2` exchanged is not a diagram of it. -/
theorem not_reindex_isDiagramOf_hopfWithCircle {D : PlaneDiagram 3}
    (h : D.IsDiagramOf Knot.hopfWithCircle) :
    ¬ (D.reindex (Equiv.swap 1 2)).IsDiagramOf Knot.hopfWithCircle := fun h' => by
  have h1 := ((h.reindex (Equiv.swap 1 2)).isotopic h').linkingIntegral_eq (i := 0) (j := 1)
    (by decide)
  rw [Knot.Link.linkingIntegral_reindex, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] at h1
  have h02 : Knot.linkingIntegral (Knot.hopfWithCircle 0) (Knot.hopfWithCircle 2) = 0 :=
    Knot.linkingIntegral_eq_zero_of_flat (fun _ => rfl) (fun _ => rfl)
  have h01 : Knot.linkingIntegral (Knot.hopfWithCircle 0) (Knot.hopfWithCircle 1) =
      Knot.linkingIntegral (Knot.hopfLink 0) (Knot.hopfLink 1) := by
    rw [← Knot.hopfWithCircle_sublink]
    rfl
  have h3 := Knot.linkingIntegral_hopfLink_neg (i := 0) (j := 1) (by decide)
  rw [h02, h01] at h1
  linarith

/-! ### Diagrams of links: the Hopf link -/

/-- The flattened Hopf link consists of a circle in the horizontal plane and of a curve that
passes through its centre: the components are `s ↦ (3/2 - cos s - sin s, 3/2 + cos s - sin s, 0)`
and `t ↦ (5/2 - cos t - sin t, 5/2 + cos t - sin t, cos t)`.  It has a projection: two round
circles of radius `√2` that meet at two points, the second circle being the upper one at one of
them and the lower one at the other. -/
theorem exists_isProjectionOf_hopfFlat :
    (∀ s : ℝ, Grid.Diagram.hopfFlat 0 s =
      !₂[3 / 2 - Real.cos s - Real.sin s, 3 / 2 + Real.cos s - Real.sin s, 0]) ∧
    (∀ t : ℝ, Grid.Diagram.hopfFlat 1 t =
      !₂[5 / 2 - Real.cos t - Real.sin t, 5 / 2 + Real.cos t - Real.sin t, Real.cos t]) ∧
    ∃ D : PlaneDiagram 2, D.IsProjectionOf Grid.Diagram.hopfFlat :=
  ⟨Grid.Diagram.hopfFlat_zero, Grid.Diagram.hopfFlat_one, hopfFlatPlane,
    hopfFlatPlane_isProjectionOf⟩

/-- A projection of the flattened Hopf link (there is one, `exists_isProjectionOf_hopfFlat`) is a
diagram of the standard Hopf link, to which the flattened one is isotopic.  Its mirror image is
not: it is a diagram of the mirror image of the Hopf link, whose Gauss linking integral is the
opposite one. -/
theorem isDiagramOf_hopfLink_of_isProjectionOf_hopfFlat {D : PlaneDiagram 2}
    (h : D.IsProjectionOf Grid.Diagram.hopfFlat) :
    D.IsDiagramOf Knot.hopfLink ∧ ¬ D.mirror.IsDiagramOf Knot.hopfLink := by
  have hD : D.IsDiagramOf Knot.hopfLink := ⟨_, Grid.Diagram.isotopic_hopfLink_hopfFlat, h⟩
  refine ⟨hD, fun h' => ?_⟩
  have h1 := (hD.mirror.isotopic h').linkingIntegral_eq (i := 0) (j := 1) (by decide)
  rw [Knot.Link.linkingIntegral_mirror] at h1
  have h2 := Knot.linkingIntegral_hopfLink_neg (i := 0) (j := 1) (by decide)
  linarith

/-! ### Diagrams of links: the trefoil -/

/-- The plane curve with three crossings that lies under the left trefoil, with the higher branch
of the trefoil chosen at each crossing, is the projection of the left trefoil. -/
theorem trefoilPlane_isProjectionOf_leftTrefoil :
    Example.trefoilPlane.IsProjectionOf Knot.leftTrefoil :=
  Example.trefoilPlane_isProjectionOf

/-- The knots of which the trefoil diagram is a diagram are exactly the knots isotopic to the left
trefoil. -/
theorem trefoilPlane_isDiagramOf_iff
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    Example.trefoilPlane.IsDiagramOf K ↔ K.IsotopicB Knot.leftTrefoil :=
  isDiagramOf_iff_isotopic trefoilPlane_isProjectionOf_leftTrefoil

/-- The trefoil diagram is not a diagram of the unknot. -/
theorem not_trefoilPlane_isDiagramOf_unknot :
    ¬ Example.trefoilPlane.IsDiagramOf Knot.unknot := fun h =>
  Knot.not_isotopic_leftTrefoil_unknot
    ((isDiagramOf_of_isProjectionOf trefoilPlane_isProjectionOf_leftTrefoil).isotopic h)

/-- The mirror image of the trefoil diagram, with all crossings switched, is a diagram of the
right trefoil, and it is not a diagram of the unknot. -/
theorem mirror_trefoilPlane_isDiagramOf_rightTrefoil :
    Example.trefoilPlane.mirror.IsDiagramOf Knot.rightTrefoil ∧
      ¬ Example.trefoilPlane.mirror.IsDiagramOf Knot.unknot := by
  have h : Example.trefoilPlane.mirror.IsDiagramOf Knot.rightTrefoil :=
    isDiagramOf_of_isProjectionOf (isProjectionOf_mirror trefoilPlane_isProjectionOf_leftTrefoil)
  exact ⟨h, fun h' => Knot.not_isotopic_rightTrefoil_unknot (h.isotopic h')⟩

/-! ### The sign convention -/

/-- The sign of a crossing of the projection is read off from the link seen from above: where the
point of parameter `s` of the component `i` lies over the point of parameter `t` of the component
`j`, the local writhe is `1` if the horizontal parts of the two velocities, that of the upper
branch first, form a positive basis of the plane, and `-1` otherwise. -/
theorem isProjectionOf_localWrithe {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) {i j : Fin n} {s t : ℝ}
    (hst : vertProj (L i s) = vertProj (L j t)) (hlt : L j t 2 < L i s 2) :
    D.localWrithe (vertProj (L i s)) =
      if 0 < planeDet (vertProj (deriv (L i) s)) (vertProj (deriv (L j) t)) then 1 else -1 := by
  have hD : D i s = D j t := by rw [h.1, h.1, hst]
  have hne : ¬ SameParam i j s t := by
    intro hp
    rw [link_apply_eq_of_sameParam L hp] at hlt
    exact lt_irrefl _ hlt
  have ho : D.IsOver i s := (h.2 i j s t hD hne).2 hlt
  have hd : ∀ k τ, deriv (D k) τ = vertProj (deriv (L k) τ) := by
    intro k τ
    have hk : D k = fun x => vertProj (L k x) := funext fun x => h.1 k x
    rw [hk]
    exact deriv_vertProj_comp ((L.contDiff k).differentiable (by simp) τ)
  rw [← h.1 i s, D.localWrithe_of_over hD hne ho, hd, hd]

/-- The convention on the kinked unknot `t ↦ (sin t, sin t * cos t, cos t + c)`.  It passes over the
origin twice: at the parameter `0`, at the height `1 + c` with the velocity `(1, 1, 0)`, and at
the parameter `π`, at the height `-1 + c` with the velocity `(-1, 1, 0)`.  The upper velocity
followed by the lower one is a positive basis of the plane, so the crossing of the projection is
positive and the writhe of the projection is `1`. -/
theorem isProjectionOf_kinkKnot_writhe (c : ℝ) {D : PlaneDiagram 1}
    (h : D.IsProjectionOf (Knot.kinkKnot c)) :
    Knot.kinkKnot c 0 0 = !₂[0, 0, 1 + c] ∧ Knot.kinkKnot c 0 Real.pi = !₂[0, 0, -1 + c] ∧
      deriv (Knot.kinkKnot c 0) 0 = !₂[1, 1, 0] ∧
      deriv (Knot.kinkKnot c 0) Real.pi = !₂[-1, 1, 0] ∧
      D.localWrithe 0 = 1 ∧ D.writhe = 1 := by
  have h0 : Knot.kinkKnot c 0 0 = !₂[0, 0, 1 + c] := by
    rw [Knot.kinkKnot_apply, Knot.kinkKnotCurve]
    simp
  have hπ : Knot.kinkKnot c 0 Real.pi = !₂[0, 0, -1 + c] := by
    rw [Knot.kinkKnot_apply, Knot.kinkKnotCurve]
    simp
  have hd0 : deriv (Knot.kinkKnot c 0) 0 = !₂[1, 1, 0] := by
    show deriv (Knot.kinkKnotCurve c) 0 = _
    rw [(Knot.hasDerivAt_kinkKnotCurve c 0).deriv]
    simp
  have hdπ : deriv (Knot.kinkKnot c 0) Real.pi = !₂[-1, 1, 0] := by
    show deriv (Knot.kinkKnotCurve c) Real.pi = _
    rw [(Knot.hasDerivAt_kinkKnotCurve c Real.pi).deriv]
    simp
  have hv0 : vertProj (Knot.kinkKnot c 0 0) = 0 := by
    rw [h0, vertProj_mk]
    ext k
    fin_cases k <;> simp
  have hvπ : vertProj (Knot.kinkKnot c 0 Real.pi) = 0 := by
    rw [hπ, vertProj_mk]
    ext k
    fin_cases k <;> simp
  have hw := isProjectionOf_localWrithe h (i := 0) (j := 0) (s := 0) (t := Real.pi)
    (by rw [hv0, hvπ]) (by rw [h0, hπ]; simp)
  rw [hv0, hd0, hdπ, vertProj_mk, vertProj_mk] at hw
  have hdet : planeDet (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) !₂[-1, 1] = 2 := by
    simp [planeDet]
    norm_num
  rw [hdet, if_pos (by norm_num)] at hw
  refine ⟨h0, hπ, hd0, hdπ, hw, ?_⟩
  rw [h.diagram_eq (kinkPlane_isProjectionOf_kinkKnot c)]
  exact Example.kinkPlane_writhe

/-- The convention on the left trefoil: every crossing of its projection is negative.  The
crossings lie under the points of the parameters `π / 6 + m * (π / 3)`, the trefoil passing above
at the even `m` and below at the odd `m`. -/
theorem isProjectionOf_leftTrefoil_localWrithe {D : PlaneDiagram 1}
    (h : D.IsProjectionOf Knot.leftTrefoil) (m : ℕ) :
    D.localWrithe (vertProj (Knot.leftTrefoil 0 (Real.pi / 6 + m * (Real.pi / 3)))) = -1 := by
  rw [h.diagram_eq trefoilPlane_isProjectionOf_leftTrefoil,
    ← trefoilPlane_isProjectionOf_leftTrefoil.1 0]
  have key : ∀ a b : ℕ, Even b → ((a : ℤ) - b = 3 ∨ (a : ℤ) - b = -3) →
      Example.trefoilPlane.localWrithe (Example.trefoilPlane 0 (Example.trefoilParam b)) = -1 := by
    intro a b hb hab
    obtain ⟨heq, hne⟩ := Example.trefoilPlane_trefoilParam_eq 0 0 hab
    have ho : Example.trefoilPlane.IsOver 0 (Example.trefoilParam b) :=
      (Example.trefoilPlane_isOver_iff 0 _).2 (Example.z_trefoilParam_of_even hb)
    rw [Example.trefoilPlane.localWrithe_of_over heq.symm (fun h' => hne h'.symm) ho,
      planeDet_swap, Example.planeDet_deriv_trefoilPlane 0 0 hb hab, if_neg (by norm_num)]
  show Example.trefoilPlane.localWrithe (Example.trefoilPlane 0 (Example.trefoilParam m)) = -1
  rcases Nat.even_or_odd m with hm | hm
  · exact key (m + 3) m hm (Or.inl (by push_cast; ring))
  · have hab : (m : ℤ) - (m + 3 : ℕ) = 3 ∨ (m : ℤ) - (m + 3 : ℕ) = -3 :=
      Or.inr (by push_cast; ring)
    rw [(Example.trefoilPlane_trefoilParam_eq 0 0 hab).1]
    exact key m (m + 3) (by
      obtain ⟨k, rfl⟩ := hm
      exact ⟨k + 2, by ring⟩) hab

/-- Diagrams of one knot can have different writhes: the round circle and the figure eight are
both diagrams of the unknot, the first with the writhe `0` and the second with the writhe `1`. -/
theorem isDiagramOf_unknot_writhe :
    Example.roundPlane.IsDiagramOf Knot.unknot ∧ Example.roundPlane.writhe = 0 ∧
      Example.kinkPlane.IsDiagramOf Knot.unknot ∧ Example.kinkPlane.writhe = 1 := by
  refine ⟨roundPlane_isDiagramOf_unknot, ?_, kinkPlane_isDiagramOf_unknot,
    Example.kinkPlane_writhe⟩
  rw [PlaneDiagram.writhe, Example.roundPlane_crossings]
  simp

end PlaneDiagram

end Diagram
