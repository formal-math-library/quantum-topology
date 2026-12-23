/-
Marked diagrams of links on a surface.
-/
import Canon.Diagram.Plane
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Marked diagrams on a surface

A marked diagram on a surface `F` is a family of closed curves on `F` in general position (the
curves are immersed and meet themselves and each other only in transversal double points, the
vertices of the diagram) together with the choice of one of the four corners at every vertex.
Such a diagram stands for a framed link in a thickening of `F`: the marked corner says which
branch passes over, and no orientation of `F` is needed to say so.

As for plane diagrams, the `i`-th circle is the real line modulo `2π`, so a component is a smooth
`2π`-periodic curve `ℝ → F`.  The parametrisation numbers the components and gives each of them a
direction.  A corner at a vertex is bounded by one half-branch of each of the two branches through
the vertex, so a corner is chosen by saying, for each of the two branches, whether the half-branch
ahead of the vertex or the half-branch behind it is taken.

## Main definitions

* `Diagram.MarkedDiagram J F n`: marked diagrams with `n ≥ 0` components on `F`.
* `Diagram.MarkedDiagram.tait`: the Tait number of a component.
-/

open scoped Manifold ContDiff

namespace Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- A marked diagram with `n` components on the surface `F`: `n` closed curves on `F` whose only
singularities are transversal double points, the vertices, with one of the four corners marked at
each vertex.

The surface is part of the notion: `F` is a smooth manifold modelled on `J` and a Hausdorff space
(the fields `isManifold` and `t2Space`), and the model vector space has dimension two; a space
which is not such a surface carries no marked diagram, not even the empty one.  So smoothness and
transversality of the curves do not depend on the charts.  The surface need be neither orientable
nor compact, may have a boundary, and is not asked to be second countable.  The
`i`-th component is a smooth `2π`-periodic curve `toFun i : ℝ → F` which avoids the boundary of
`F` and whose velocity vanishes nowhere.  Two distinct points of the circles with the same image
have linearly independent velocities there, and no three distinct points of the circles have the
same image.  The predicate `IsAhead i s` says that the marked corner at the vertex passed at the
parameter `s` of the `i`-th circle is bounded by the half-branch that the curve runs through just
after `s`; when it fails at a parameter of a vertex, the marked corner is bounded by the
half-branch run through just before `s`.  The two values at the two parameter points of a vertex
single out one of its four corners; the predicate holds only at parameters of vertices.  The
number `n` may be zero.

See more: przytycki-fundamentals-kbsm p.9
See more: przytycki-skein-modules-handbook p.27
Convention: the graph is given by smooth curves over the circles `ℝ / 2π` which avoid the boundary of `F`, so the components are numbered and directed; the marked corner is recorded by saying for each of its two branches whether the half-branch ahead of the vertex bounds it. -/
structure MarkedDiagram (J : ModelWithCorners ℝ E H) (F : Type*) [TopologicalSpace F]
    [ChartedSpace H F] (n : ℕ) where
  /-- The surface is a smooth manifold: its charts are smoothly compatible. -/
  [isManifold : IsManifold J ∞ F]
  /-- The surface is a Hausdorff space. -/
  [t2Space : T2Space F]
  /-- The `i`-th component, as a periodic curve on the surface. -/
  toFun : Fin n → ℝ → F
  /-- The model vector space of `F` has dimension two: `F` is a surface. -/
  finrank_eq_two' : Module.finrank ℝ E = 2
  /-- Each component is a smooth curve. -/
  contMDiff' : ∀ i, ContMDiff 𝓘(ℝ, ℝ) J ∞ (toFun i)
  /-- Each component has period `2π`. -/
  periodic' : ∀ i, Function.Periodic (toFun i) (2 * Real.pi)
  /-- The components avoid the boundary of the surface. -/
  interior' : ∀ i t, J.IsInteriorPoint (toFun i t)
  /-- The velocity of each component vanishes nowhere. -/
  mfderiv_ne_zero' : ∀ i t, mfderiv 𝓘(ℝ, ℝ) J (toFun i) t ≠ 0
  /-- Double points are transversal. -/
  transversal' : ∀ i j s t, toFun i s = toFun j t → ¬ SameParam i j s t →
    LinearIndependent ℝ
      (![mfderiv 𝓘(ℝ, ℝ) J (toFun i) s (1 : ℝ), mfderiv 𝓘(ℝ, ℝ) J (toFun j) t (1 : ℝ)] : Fin 2 → E)
  /-- There are no triple points. -/
  no_triple' : ∀ i j k s t u, toFun i s = toFun j t → toFun j t = toFun k u →
    SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u
  /-- The marked corner at the vertex passed at the parameter `s` of the `i`-th circle is bounded
  by the half-branch ahead of the vertex. -/
  IsAhead : Fin n → ℝ → Prop
  /-- The marking is a choice at points of the circles. -/
  isAhead_periodic' : ∀ i t, IsAhead i (t + 2 * Real.pi) ↔ IsAhead i t
  /-- Only parameters of vertices carry a mark. -/
  isAhead_crossing' : ∀ i s, IsAhead i s → ∃ j t, toFun i s = toFun j t ∧ ¬ SameParam i j s t

namespace MarkedDiagram

variable {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {n : ℕ}

instance : CoeFun (MarkedDiagram J F n) (fun _ => Fin n → ℝ → F) := ⟨toFun⟩

/-- Two marked diagrams with the same curves and the same marks are equal. -/
theorem ext {D D' : MarkedDiagram J F n} (h : ∀ i t, D i t = D' i t)
    (ha : ∀ i t, D.IsAhead i t ↔ D'.IsAhead i t) : D = D' := by
  cases D; cases D'
  have h1 : ∀ {f g : Fin n → ℝ → F}, (∀ i t, f i t = g i t) → f = g :=
    fun h => funext fun i => funext fun t => h i t
  have h2 : ∀ {f g : Fin n → ℝ → Prop}, (∀ i t, f i t ↔ g i t) → f = g :=
    fun h => funext fun i => funext fun t => propext (h i t)
  cases h1 h
  cases h2 ha
  rfl

/-- Each component of a marked diagram is a smooth curve. -/
theorem contMDiff (D : MarkedDiagram J F n) (i : Fin n) : ContMDiff 𝓘(ℝ, ℝ) J ∞ (D i) :=
  D.contMDiff' i

/-- Each component of a marked diagram has period `2π`. -/
theorem periodic (D : MarkedDiagram J F n) (i : Fin n) : Function.Periodic (D i) (2 * Real.pi) :=
  D.periodic' i

/-- The two branches through a vertex of a marked diagram are transversal. -/
theorem transversal (D : MarkedDiagram J F n) {i j : Fin n} {s t : ℝ} (h : D i s = D j t)
    (hne : ¬ SameParam i j s t) :
    LinearIndependent ℝ
      (![mfderiv 𝓘(ℝ, ℝ) J (D i) s (1 : ℝ), mfderiv 𝓘(ℝ, ℝ) J (D j) t (1 : ℝ)] : Fin 2 → E) :=
  D.transversal' i j s t h hne

/-- Of three points of the circles with the same image, two coincide. -/
theorem no_triple (D : MarkedDiagram J F n) {i j k : Fin n} {s t u : ℝ} (h : D i s = D j t)
    (h' : D j t = D k u) : SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u :=
  D.no_triple' i j k s t u h h'

/-- The marking has period `2π`. -/
theorem isAhead_periodic (D : MarkedDiagram J F n) (i : Fin n) (t : ℝ) :
    D.IsAhead i (t + 2 * Real.pi) ↔ D.IsAhead i t := D.isAhead_periodic' i t

/-- A mark sits at a parameter of a vertex. -/
theorem isAhead_crossing (D : MarkedDiagram J F n) {i : Fin n} {s : ℝ} (h : D.IsAhead i s) :
    ∃ j t, D i s = D j t ∧ ¬ SameParam i j s t := D.isAhead_crossing' i s h

/-- The sign recording the mark at the parameter `s` of the `i`-th circle: `1` if the half-branch
ahead bounds the marked corner and `-1` otherwise.  For small `τ > 0` the point at the parameter
`s + D.aheadSign i s * τ` lies on the half-branch which bounds the marked corner. -/
noncomputable def aheadSign (D : MarkedDiagram J F n) (i : Fin n) (s : ℝ) : ℝ :=
  open Classical in
  if D.IsAhead i s then 1 else -1

/-- The sign of the point `x` of the surface as a vertex of the `i`-th component alone: `1` if
the `i`-th curve passes twice through `x` and the marked corner there is bounded by two
half-branches ahead or by two half-branches behind; `-1` if it passes twice through `x` and the
marked corner is bounded by one half-branch ahead and one behind; `0` if it does not pass twice
through `x`. -/
noncomputable def selfSign (D : MarkedDiagram J F n) (i : Fin n) (x : F) : ℤ :=
  open Classical in
  if ∃ s t, D i s = x ∧ D i t = x ∧ ¬ SameParam i i s t ∧ (D.IsAhead i s ↔ D.IsAhead i t) then 1
  else if ∃ s t, D i s = x ∧ D i t = x ∧ ¬ SameParam i i s t then -1
  else 0

/-- The Tait number of the `i`-th component of a marked diagram: the sum of the signs of the
vertices at which the `i`-th curve meets itself; the vertices where it meets other components
do not count.  The sign of a vertex is `1` if the smoothing which joins the marked corner with
the opposite corner is compatible with a direction of the curve, that is if the marked corner is
bounded by two half-branches leaving the vertex or by two half-branches arriving at it, and `-1`
otherwise.  For a knot diagram (`n = 1`) this is the Tait number of the diagram.  The sum runs
over all points of the surface, only self-crossings contributing; there are finitely many of
them, as the surface of a marked diagram is Hausdorff.

See more: przytycki-fundamentals-kbsm p.12
See more: przytycki-skein-modules-handbook p.30
Convention: taken component by component, over the self-crossings of the component only; a vertex counts `+1` exactly when the smoothing joining its marked corner to the opposite corner respects a direction of the curve; the sum is the finite one over the self-crossings. -/
noncomputable def tait (D : MarkedDiagram J F n) (i : Fin n) : ℤ := ∑ᶠ x : F, D.selfSign i x

end MarkedDiagram

end Diagram
