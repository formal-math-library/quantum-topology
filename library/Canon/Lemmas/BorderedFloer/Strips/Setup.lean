/-
The shared setting for the degenerations of strips to east infinity.
-/
import Canon.FloerAnalysis.DiskRegularity
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.Lemmas.BorderedFloer.EmbeddedCurve
import Canon.Lemmas.FloerAnalysis.IND.Field

/-!
# The setting for degenerations of strips

Three bookkeeping notions shared by the analysis of the curves of a bordered diagram.  A limit of
embedded curves may have double points, so curves with finitely many of them are allowed; a curve
is followed through its tautological map to the symmetric product, which sends a point of the
strip to the tuple of the surface values over it and in which convergence is uniform convergence;
and the topological part of the index is read off the zeros of an angular field, which near the
puncture turns about it, leaving the two ends of each arc to one side of it, and is transverse to
all curves of the diagram.

## Main definitions

* `BorderedFloer.Strips.IsCurveData`: the data of a curve that may have any double points.
* `BorderedFloer.Strips.IsSimpleCurve`: curves that need not be embedded or immersed.
* `BorderedFloer.Strips.IsTautological`: the map of a curve to the symmetric product.
* `BorderedFloer.Strips.graph`: the subset of the surface times the strip of such a map.
* `BorderedFloer.Strips.endSign`, `BorderedFloer.Strips.IsEndProfile`: the sides at the ends.
* `BorderedFloer.Strips.IsAngularField`: the fields that measure the index.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

variable (H) in
/-- The data of a curve as `AnalyticBorderedDiagram.IsEmbeddedCurve`, but with neither embeddedness
nor immersion asked for. -/
structure IsCurveData (J : H.StructureFamily) (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (Pm Pp E : Set X) (u : X → H.Surface)
    (v : X → ℂ) : Prop where
  /-- The source with its punctures filled in is a compact Riemann surface with boundary. -/
  source : CompactSpace X ∧ BorderedRiemannSurface X
  /-- Finitely many punctures of three kinds, on the boundary. -/
  punctures : (Pm ∪ Pp ∪ E).Finite ∧ Pm ∪ Pp ∪ E ⊆ (𝓡∂ 2).boundary X ∧
    Disjoint Pm Pp ∧ Disjoint (Pm ∪ Pp) E
  /-- The projections are continuous. -/
  continuous : Continuous u ∧ ContinuousOn v (Pm ∪ Pp)ᶜ
  /-- Inside, the curve is holomorphic. -/
  holomorphic : ∀ e ∈ atlas (EuclideanHalfSpace 2) X,
    let s := {z : ℂ | 0 < z.im ∧ EuclideanHalfSpace.ofComplex z ∈ e.target}
    let U := u ∘ e.symm ∘ EuclideanHalfSpace.ofComplex
    let W := v ∘ e.symm ∘ EuclideanHalfSpace.ofComplex
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ U s ∧ DifferentiableOn ℂ W s ∧ ∀ z ∈ s,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z Complex.I =
          J (W z).re (U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z (1 : ℂ))
  /-- The curve lies over the strip. -/
  strip : ∀ q ∉ Pm ∪ Pp, (v q).re ∈ Icc (0 : ℝ) 1
  /-- The boundary goes to `α × {1} × ℝ` and `β × {0} × ℝ`. -/
  boundary : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet)
  /-- Exactly the punctures at east infinity go to the puncture. -/
  eq_puncture_iff : ∀ q, u q = H.puncture ↔ q ∈ E
  /-- Properness at the punctures at `∓∞`. -/
  tendsto : (∀ q ∈ Pm, Tendsto (fun r => (v r).im) (𝓝[≠] q) atBot) ∧
    ∀ q ∈ Pp, Tendsto (fun r => (v r).im) (𝓝[≠] q) atTop
  /-- The asymptotic generators. -/
  asymptotic : (InjOn u Pm ∧ u '' Pm = x.1) ∧ InjOn u Pp ∧ u '' Pp = y.1
  /-- The projection to the strip is a `g`-fold branched cover, constant on no component. -/
  branchedCover : (∀ q, (connectedComponent q ∩ Pm).Nonempty) ∧
    ∃ B : Set ℂ, B.Finite ∧ ∀ w, w.re ∈ Ioo (0 : ℝ) 1 → w ∉ B →
      {q | q ∉ Pm ∪ Pp ∧ v q = w}.ncard = H.genus
  /-- Strong boundary monotonicity. -/
  monotone : ∀ t : ℝ,
    (∀ j, ∃! q, q ∉ Pm ∪ Pp ∧ v q = t * Complex.I ∧ u q ∈ range (H.beta j)) ∧
    (∀ i, ∃! q, q ∉ Pm ∪ Pp ∧ v q = 1 + t * Complex.I ∧ u q ∈ range (H.alpha i)) ∧
    ∀ i, {q | q ∉ Pm ∪ Pp ∪ E ∧ v q = 1 + t * Complex.I ∧
      u q ∈ range (H.arc i)}.Subsingleton
  /-- The region of the basepoint is not covered. -/
  avoids : ∀ q, u q ∉ H.baseRegion
  /-- The chords at east infinity, set by set at increasing heights. -/
  chords : ∃ (t : Fin ρs.length → ℝ) (lab : E → Fin ρs.length × (Fin (4 * k) × Fin (4 * k))),
    StrictMono t ∧ BijOn lab univ {l | l.2 ∈ ρs[(l.1 : ℕ)]} ∧
      ∀ q : E, v q = 1 + t (lab q).1 * Complex.I ∧ H.HasChord u q (lab q).2

variable (H) in
/-- A curve as `AnalyticBorderedDiagram.IsEmbeddedCurve`, except that inside it may fail to be
immersed and that it may have finitely many double points. -/
structure IsSimpleCurve (J : H.StructureFamily) (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (Pm Pp E : Set X) (u : X → H.Surface)
    (v : X → ℂ) : Prop extends IsCurveData H J x y ρs Pm Pp E u v where
  /-- There are finitely many double points. -/
  simple : {q : X × X | q.1 ≠ q.2 ∧ q.1 ∉ Pm ∪ Pp ∪ E ∧ q.2 ∉ Pm ∪ Pp ∪ E ∧
    u q.1 = u q.2 ∧ v q.1 = v q.2}.Finite

variable {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

/-- An embedded curve is a simple curve without double points. -/
theorem isSimpleCurve_of_isCurve (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) :
    IsSimpleCurve H J x y ρs Pm Pp E u v where
  source := h.source
  punctures := h.punctures
  continuous := h.continuous
  holomorphic e he :=
    ⟨(h.holomorphic e he).1, (h.holomorphic e he).2.1,
      fun z hz => ((h.holomorphic e he).2.2 z hz).1⟩
  strip := h.strip
  boundary := h.boundary
  eq_puncture_iff := h.eq_puncture_iff
  tendsto := h.tendsto
  asymptotic := h.asymptotic
  branchedCover := h.branchedCover
  monotone := h.monotone
  avoids := h.avoids
  simple := by
    refine finite_empty.subset ?_
    rintro q ⟨hne, h1, h2, hu, hv⟩
    exact hne (h.embedded h1 h2 (Prod.ext hu hv))
  chords := h.chords

variable (H) in
/-- The map `w` of the disc to the symmetric product is the tautological map of the pair `(u, v)`:
off finitely many points of the open strip its points are the values of `u` over the point. -/
def IsTautological (Pm Pp : Set X) (u : X → H.Surface) (v : X → ℂ)
    (w : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) : Prop :=
  ∃ B : Set (ℝ × ℝ), B.Finite ∧ ∀ p ∉ B, p.1 ∈ Ioo (0 : ℝ) 1 →
    ∃ s : Finset X, (∀ q, q ∈ s ↔ q ∉ Pm ∪ Pp ∧ v q = p.1 + p.2 * Complex.I) ∧
      SymmetricProductSpace.points (FloerAnalysis.stripForm w p) = s.val.map u

variable (H) in
/-- The subset of the surface times the strip of a map to the symmetric product: over every point
of the closed strip the points of its tuple, the puncture left out. -/
def graph (w : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) :
    Set (H.Surface × ℂ) :=
  {a | a.2.re ∈ Icc (0 : ℝ) 1 ∧ a.1 ≠ H.puncture ∧
    a.1 ∈ SymmetricProductSpace.points (FloerAnalysis.stripForm w (a.2.re, a.2.im))}

variable (Z) in
/-- The side of the end of an arc: the first of the two ends of each arc has side one and the
second side minus one. -/
def endSign (q : Fin (4 * k)) : ℤ :=
  if q < Z.partner q then 1 else -1

variable (H) in
/-- A continuous function on the punctured plane with values in `[-1, 1]` that has on every ray of
an end of an arc the side of the end. -/
structure IsEndProfile (f : ℂ → ℝ) : Prop where
  /-- It is continuous off the origin. -/
  continuousOn : ContinuousOn f {0}ᶜ
  /-- It is at most one in absolute value. -/
  abs_le : ∀ z, |f z| ≤ 1
  /-- On the rays of the ends it is the side. -/
  ray : ∀ q, ∀ r : ℝ, 0 < r →
    f ((r : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I)) = endSign Z q

/-- The unit vector at the right angle times `f z`. -/
def spin (f : ℂ → ℝ) (z : ℂ) : ℂ :=
  Complex.exp (((Real.pi / 2 * f z : ℝ) : ℂ) * Complex.I)

variable (H) in
/-- A continuous field on the surface with finitely many zeros that is nowhere tangent to the
circles and to the arcs off the puncture, and that near the puncture is `z` turned by a right
angle times an end profile in the chart there.  So it turns once about the puncture, and leaves
the rays of the two ends of every arc in opposite senses, that is, to one side of the arc. -/
structure IsAngularField (V : H.Surface → ℂ) : Prop where
  /-- The field is continuous. -/
  continuous : FloerAnalysis.TransverseField.IsContinuousField V
  /-- It has finitely many zeros. -/
  finite_zeros : {a | V a = 0}.Finite
  /-- It crosses the β-circles. -/
  cross_beta : ∀ j s, (conj (velocity (H.beta j) s) * V (H.beta j s)).im ≠ 0
  /-- It crosses the α-circles. -/
  cross_alpha : ∀ i s, (conj (velocity (H.alpha i) s) * V (H.alpha i s)).im ≠ 0
  /-- It crosses the arcs off the puncture. -/
  cross_arc : ∀ i s, s ≠ 1 → (conj (velocity (H.arc i) s) * V (H.arc i s)).im ≠ 0
  /-- Near the puncture it is given by a profile. -/
  near_puncture : ∃ r > (0 : ℝ), ∃ f, IsEndProfile H f ∧
    ∀ a ∈ H.endChart.source, ‖H.endChart a‖ < r →
      FloerAnalysis.TransverseField.component V H.endChart a =
        spin f (H.endChart a) * H.endChart a

end BorderedFloer.Strips
