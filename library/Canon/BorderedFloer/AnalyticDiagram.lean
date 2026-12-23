/-
Bordered Heegaard diagrams with a complex structure, the manifolds they represent, admissibility.
-/
import Canon.BorderedFloer.BorderedManifold
import Canon.Geometry.Manifold.RiemannSurface
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Manifold3.Handlebody
import Canon.Manifold3.PointedHeegaardDiagram
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Bordered Heegaard diagrams

A bordered Heegaard diagram with a complex structure is drawn on the closed Riemann surface
`Σ̄_e` got by filling in the puncture `p` of `Σ`.  A holomorphic chart at `p` has the α-arcs as
rays; as the boundary of `Σ̄` runs clockwise around `p`, so do the numbers of the points of the
pointed matched circle, starting after the direction of the basepoint, the positive real axis.

## Main definitions

* `BorderedFloer.AnalyticBorderedDiagram Z`: bordered diagrams with boundary `Z`.
* `BorderedFloer.AnalyticBorderedDiagram.Represents`: the bordered manifold of a diagram.
* `BorderedFloer.AnalyticBorderedDiagram.Generator`: the generators.
* `BorderedFloer.AnalyticBorderedDiagram.IsAdmissible`,
  `BorderedFloer.AnalyticBorderedDiagram.IsProvinciallyAdmissible`: the two admissibilities.
-/

open scoped Manifold ContDiff Real
open Set HeegaardFloer

namespace BorderedFloer

/-- A *bordered Heegaard diagram* with boundary the pointed matched circle `Z`, with a complex
structure: a closed Riemann surface of genus `g ≥ k` with a point `p`, the puncture; a chart at
`p` in which the `4k` ends of the `2k` arcs are rays, numbered clockwise after the positive real
axis, where the basepoint is; `g` circles `β`, `g - k` circles `α` and the arcs, loops at `p`
otherwise disjoint; `β` crosses the `α`-curves transversely; the complement of the `α`-curves
and that of the `β`-circles are connected. Up to diffeomorphism, the bordered diagrams on compact
surfaces with one boundary circle are the complements of the round discs about the punctures of
these: `BorderedFloer.CompactBorderedDiagram.exists_isComplementOfDisc`,
`BorderedFloer.AnalyticBorderedDiagram.exists_isComplementOfDisc`.

See more: lot-bordered-heegaard-floer p.37 ; lot-bordered-heegaard-floer p.49
Convention: the surface with a cylindrical end is the complement of the point `p` in the filled surface; the arcs are closed up through `p`; the basepoint is the direction of the positive real axis of the chart. -/
structure AnalyticBorderedDiagram {k : ℕ} (Z : PointedMatchedCircle k) : Type 1 where
  /-- The surface with the puncture filled in. -/
  Surface : Type
  [topology : TopologicalSpace Surface]
  [chartedSpace : ChartedSpace ℂ Surface]
  [riemannSurface : RiemannSurface Surface]
  [compactSpace : CompactSpace Surface]
  [connectedSpace : ConnectedSpace Surface]
  /-- The number `g - k` of α-circles. -/
  alphaCount : ℕ
  /-- The surface has genus `g`. -/
  genus_spec : Nonempty (Surface ≃ₜ frontier (Manifold3.handlebody (k + alphaCount)))
  /-- The puncture. -/
  puncture : Surface
  /-- The chart at the puncture. -/
  endChart : OpenPartialHomeomorph Surface ℂ
  /-- The chart is holomorphic in both directions, centred at the puncture, with image a disc. -/
  endChart_spec : puncture ∈ endChart.source ∧ endChart puncture = 0 ∧
    endChart.target = Metric.ball 0 1 ∧
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) endChart endChart.source ∧
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) endChart.symm endChart.target
  /-- The directions of the ends of the arcs. -/
  angle : Fin (4 * k) → ℝ
  /-- The ends follow one another clockwise after the basepoint. -/
  angle_spec : StrictAnti angle ∧ ∀ q, angle q ∈ Ioo (-(2 * π)) 0
  /-- The β-circles. -/
  beta : Fin (k + alphaCount) → Circle → Surface
  /-- The α-circles. -/
  alpha : Fin alphaCount → Circle → Surface
  /-- The α-arcs, closed up at the parameter one by the puncture. -/
  arc : Fin (2 * k) → Circle → Surface
  /-- The circles are smooth, miss the chart at the puncture and are pairwise disjoint in each
  family. -/
  circle_spec : (∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (beta j) ∧
      Disjoint (range (beta j)) endChart.source) ∧
    (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (alpha i) ∧
      Disjoint (range (alpha i)) endChart.source) ∧
    (Pairwise fun j j' => Disjoint (range (beta j)) (range (beta j'))) ∧
    Pairwise fun i i' => Disjoint (range (alpha i)) (range (alpha i'))
  /-- The arcs are simple, smooth away from the puncture, meet only there and miss the
  α-circles. -/
  arc_spec : (∀ i, Topology.IsEmbedding (arc i) ∧ arc i 1 = puncture ∧
      (∀ s, s ≠ 1 → ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (arc i) s ∧ velocity (arc i) s ≠ 0) ∧
      ∀ i', Disjoint (range (arc i)) (range (alpha i'))) ∧
    ∀ i i', i ≠ i' → range (arc i) ∩ range (arc i') = {puncture}
  /-- In the chart each arc is the two rays at the points of its pair. -/
  arc_rays : ∀ i, ∀ z ∈ Metric.ball (0 : ℂ) 1, endChart.symm z ∈ range (arc i) ↔
    z = 0 ∨ ∃ q, Z.matching q = i ∧ z = (‖z‖ : ℂ) * Complex.exp ((angle q : ℂ) * Complex.I)
  /-- β-circles cross α-circles and arcs transversely. -/
  transverse : (∀ i j s t, alpha i s = beta j t →
      ((starRingEnd ℂ) (velocity (alpha i) s) * velocity (beta j) t).im ≠ 0) ∧
    ∀ i j s t, arc i s = beta j t →
      ((starRingEnd ℂ) (velocity (arc i) s) * velocity (beta j) t).im ≠ 0
  /-- The complements of the two families in the punctured surface are connected. -/
  connected : IsConnected ({puncture} ∪ (⋃ i, range (alpha i)) ∪ ⋃ i, range (arc i))ᶜ ∧
    IsConnected ({puncture} ∪ ⋃ j, range (beta j))ᶜ

namespace AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

instance : TopologicalSpace H.Surface := H.topology

instance : ChartedSpace ℂ H.Surface := H.chartedSpace

instance : RiemannSurface H.Surface := H.riemannSurface

instance : CompactSpace H.Surface := H.compactSpace

instance : ConnectedSpace H.Surface := H.connectedSpace

/-- The genus `g` of the surface, the number of β-circles. -/
abbrev genus : ℕ :=
  k + H.alphaCount

/-- The points of the α-curves, with the puncture. -/
def alphaSet : Set H.Surface :=
  {H.puncture} ∪ (⋃ i, range (H.alpha i)) ∪ ⋃ i, range (H.arc i)

/-- The points of the β-circles. -/
def betaSet : Set H.Surface :=
  ⋃ j, range (H.beta j)

/-- The points in the direction of the basepoint. -/
def baseRay : Set H.Surface :=
  (fun r : ℝ => H.endChart.symm (r : ℂ)) '' Ioo (0 : ℝ) 1

/-- A generator: a set of `g` crossings with exactly one point on each β-circle and α-circle and
at most one on each arc. These are the sets of `g` points on the α-curves with exactly one on each
circle and at most one on each arc (`BorderedFloer.AnalyticBorderedDiagram.isGenerator_iff`).

See more: lot-bordered-heegaard-floer p.42 -/
def IsGenerator (x : Set H.Surface) : Prop :=
  x ⊆ (H.alphaSet \ {H.puncture}) ∩ H.betaSet ∧ (∀ j, ∃! a, a ∈ x ∧ a ∈ range (H.beta j)) ∧
    (∀ i, ∃! a, a ∈ x ∧ a ∈ range (H.alpha i)) ∧
    ∀ i, (x ∩ range (H.arc i)).Subsingleton

/-- The generators of the diagram. -/
def Generator : Type :=
  {x : Set H.Surface // H.IsGenerator x}

open Classical in
/-- The set `o(x)` of the arcs occupied by a generator. There are `k` of them
(`BorderedFloer.CurveArcs.card_occupied`).

See more: lot-bordered-heegaard-floer p.42 -/
noncomputable def occupied (x : H.Generator) : Finset (Fin (2 * k)) :=
  Finset.univ.filter fun i => (x.1 ∩ range (H.arc i)).Nonempty

/-- A reparametrisation of the boundary circle: the turn decreases from `0` to `-2π` and takes
the middle of the `q`th of `n` equal parts to the angle `a q`. -/
def IsTurn {n : ℕ} (a : Fin n → ℝ) (turn : ℝ → ℝ) : Prop :=
  ContinuousOn turn (Icc 0 1) ∧ StrictAntiOn turn (Icc 0 1) ∧ turn 0 = 0 ∧
    turn 1 = -(2 * π) ∧ ∀ q : Fin n, turn (((q : ℝ) + 1 / 2) / n) = a q

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y]

/-- The inclusion `e` of the punctured surface carries its orientation, followed by a vector
pointing into the piece `Hβ`, to the orientation `o`. -/
def IsCooriented (o : Manifold.Orientation (𝓡∂ 3) Y) (e : H.Surface → Y) (Hβ : Set Y) : Prop :=
  ∀ x, x ≠ H.puncture →
    ∃ (γ : ℝ → Y) (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
        (TangentSpace (𝓡∂ 3) (e x))),
      let c := fun i : Fin 3 => b (i.cast finrank_euclideanSpace_fin.symm)
      γ 0 = e x ∧ (∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), γ t ∈ Hβ) ∧
        MDifferentiableAt 𝓘(ℝ) (𝓡∂ 3) γ 0 ∧
        (c 2 : EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ) (𝓡∂ 3) γ 0 (1 : ℝ) ∧
        (c 0 : EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e x (1 : ℂ) ∧
        (c 1 : EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e x Complex.I ∧
        b.orientation = o.toFun (e x)

/-- The diagram *represents* the bordered manifold `(Y, o, φ)`; equivalently, `Y` is a fundamental
domain of the involution of the closed manifold of the doubled diagram, its boundary identified with
`F(Z)` by the marked disc and the handles
(`BorderedFloer.AnalyticBorderedDiagram.represents_iff_exists_doubledDiagram`).  Every diagram
represents a manifold (`BorderedFloer.AnalyticBorderedDiagram.exists_borderedManifold_represents`),
and any two are diffeomorphic (`FloerTheory.BorderedSides.exists_diffeomorph_of_represents`).

The punctured surface is smoothly embedded in `Y` with boundary the circle of the marked disc, the
ends of the arcs going to its points and the basepoint to the basepoint; it splits `Y` into a
handlebody `Hβ` of genus `g` through the marked disc, in which the β-circles bound discs, and a
handlebody `Hα` of genus `g + k` through the rest of the boundary, in which the α-circles and the
arcs completed by the cores of the handles of `F(Z)` bound discs; the orientation of the surface
followed by a vector into `Hβ` is that of `Y`.

See more: lot-bordered-heegaard-floer p.38
Convention: the manifold of a diagram is described by the splitting that the source's Morse function gives, `Hα` being the side of index at most one and `Hβ` that of index at least two, with the surface oriented as the boundary of `Hα`. -/
def Represents (o : Manifold.Orientation (𝓡∂ 3) Y) (φ : Z.Surface → Y) : Prop :=
  IsBorderedManifold Z o φ ∧
  ∃ (e : H.Surface → Y) (Hα Hβ : Set Y) (turn : ℝ → ℝ),
    let S := e '' {H.puncture}ᶜ ∪ range fun t => φ (PointedMatchedCircle.Surface.markedCircle Z t)
    let disc := φ '' PointedMatchedCircle.Surface.markedDisc Z
    let outside := φ '' PointedMatchedCircle.Surface.markedComplement Z
    (∀ x, x ≠ H.puncture → (𝓡∂ 3).IsInteriorPoint (e x) ∧
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ e x ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e x)) ∧
    Topology.IsEmbedding (({H.puncture}ᶜ : Set H.Surface).domRestrict e) ∧
    IsTurn H.angle turn ∧
    ContinuousOn (fun v : ℝ × ℝ => if v.2 = 0 then
        φ (PointedMatchedCircle.Surface.markedCircle Z v.1)
      else e (H.endChart.symm ((v.2 : ℂ) * Complex.exp ((turn v.1 : ℂ) * Complex.I))))
      (Icc 0 1 ×ˢ Ico 0 1) ∧
    Hα ∪ Hβ = univ ∧ Hα ∩ Hβ = S ∧
    (Hα ∩ range φ = outside ∧ Hβ ∩ range φ = disc) ∧
    (∃ f : Hβ ≃ₜ Manifold3.handlebody H.genus, ∀ y : Hβ,
      (y : Y) ∈ S ∪ disc ↔ (f y : ℂ × ℝ) ∈ frontier (Manifold3.handlebody H.genus)) ∧
    (∃ f : Hα ≃ₜ Manifold3.handlebody (H.genus + k), ∀ y : Hα,
      (y : Y) ∈ S ∪ outside ↔ (f y : ℂ × ℝ) ∈ frontier (Manifold3.handlebody (H.genus + k))) ∧
    (∀ j, ∃ F : Metric.closedBall (0 : ℂ) 1 → Y, Topology.IsEmbedding F ∧ range F ⊆ Hβ ∧
      (∀ z, F z ∈ S ∪ disc ↔ ‖(z : ℂ)‖ = 1) ∧
      F '' {z | ‖(z : ℂ)‖ = 1} = e '' range (H.beta j)) ∧
    (∀ i, ∃ F : Metric.closedBall (0 : ℂ) 1 → Y, Topology.IsEmbedding F ∧ range F ⊆ Hα ∧
      (∀ z, F z ∈ S ∪ outside ↔ ‖(z : ℂ)‖ = 1) ∧
      F '' {z | ‖(z : ℂ)‖ = 1} = e '' range (H.alpha i)) ∧
    (∀ i, ∃ F : Metric.closedBall (0 : ℂ) 1 → Y, Topology.IsEmbedding F ∧ range F ⊆ Hα ∧
      (∀ z, F z ∈ S ∪ outside ↔ ‖(z : ℂ)‖ = 1) ∧
      F '' {z | ‖(z : ℂ)‖ = 1} = e '' (range (H.arc i) \ {H.puncture}) ∪
        φ '' PointedMatchedCircle.Surface.handleCore Z i) ∧
    H.IsCooriented o e Hβ

/-- A periodic domain: multiplicities on the regions, zero at the basepoint, whose boundary along
the α-curves has no end points at the crossings with β.  For every generator `x` these are the
multiplicities of the classes of `π₂(x, x)`:
`BorderedFloer.AnalyticBorderedDiagram.isPeriodicDomain_iff_exists_periodicClass`.

See more: lot-bordered-heegaard-floer p.43
Convention: multiplicities are read off the curves; values on the curves are ignored. -/
def IsPeriodicDomain (n : H.Surface → ℤ) : Prop :=
  Manifold3.IsPeriodicDomain univ H.alphaSet H.betaSet H.baseRay n

/-- The diagram is admissible: every periodic domain without a negative multiplicity vanishes.
Equivalently, every periodic domain other than zero has a positive and a negative multiplicity:
`BorderedFloer.AnalyticBorderedDiagram.isAdmissible_iff_exists_pos_and_neg`. It is also equivalent
that the regions have positive areas for which every periodic domain has the total area zero
(`BorderedFloer.AnalyticBorderedDiagram.isAdmissible_iff_exists_area`).

See more: lot-bordered-heegaard-floer p.45
Convention: both signs in every non-zero periodic domain, said for a domain and its negative at once. -/
def IsAdmissible : Prop :=
  ∀ n, H.IsPeriodicDomain n → (∀ y ∉ H.alphaSet ∪ H.betaSet, 0 ≤ n y) →
    ∀ y ∉ H.alphaSet ∪ H.betaSet, n y = 0

/-- The diagram is provincially admissible: every periodic domain without a negative
multiplicity that vanishes on the regions adjacent to the puncture vanishes.  Equivalently, every
such domain other than zero has a positive and a negative multiplicity:
`BorderedFloer.AnalyticBorderedDiagram.isProvinciallyAdmissible_iff_exists_pos_and_neg`.  It is also
equivalent that the regions have positive areas for which every such domain has the total area zero
(`BorderedFloer.AnalyticBorderedDiagram.isProvinciallyAdmissible_iff_exists_area`).

See more: lot-bordered-heegaard-floer p.45 -/
def IsProvinciallyAdmissible : Prop :=
  ∀ n, H.IsPeriodicDomain n → (∀ y ∈ H.endChart.source \ H.alphaSet, n y = 0) →
    (∀ y ∉ H.alphaSet ∪ H.betaSet, 0 ≤ n y) → ∀ y ∉ H.alphaSet ∪ H.betaSet, n y = 0

end AnalyticBorderedDiagram

end BorderedFloer
