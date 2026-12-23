/-
Seifert surfaces of knots and the genus of a knot.
-/
import Canon.Knot.Basic
import Canon.Surface.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Seifert surfaces and the genus of a knot

A Seifert surface of a knot `K` in a 3-manifold `M` is a compact, connected, orientable surface
in `M` whose boundary is `K`.  Here the surface is a subset `F` of `M`.  That `F` is a smooth
surface with boundary `K` is said with the charts of `M`: near each of its points off `K` some
chart of `M` flattens `F` onto a coordinate plane, and near each point of `K` some chart flattens
`F` onto a closed half-plane whose edge is `K`.  That `F` is compact, connected and orientable, of
genus `g`, is the topological statement `Surface.IsOfType ↥F g 1 0`.

## Main definitions

* `Knot.IsSeifertSurface K F`: the set `F` is a Seifert surface of the knot `K`.
* `Knot.genus K`: the genus of the knot `K`, the least genus of its Seifert surfaces.

The ambient manifold `M` is any manifold modelled on `ℝ³`; the 3-sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1` and `EuclideanSpace ℝ (Fin 3)` are instances.
-/

open scoped Manifold ContDiff

namespace Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- Near the point `p` the set `F` is a smooth surface in `M` without boundary: some chart `φ` of
the smooth structure of `M`, defined at `p`, carries the part of `F` in its domain onto the part
of the coordinate plane `y₀ = 0` in its range. -/
def IsSurfaceAt (F : Set M) (p : M) : Prop :=
  ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, p ∈ φ.source ∧
    φ '' (φ.source ∩ F) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0}

/-- Near the point `p` the set `F` is a smooth surface in `M` with boundary curve `C`: some chart
`φ` of the smooth structure of `M`, defined at `p`, carries the part of `F` in its domain onto
the part of the closed half-plane `y₀ = 0`, `y₁ ≥ 0` in its range, and the part of `C` in its
domain onto the part of the edge `y₀ = y₁ = 0` of that half-plane. -/
def IsSurfaceWithEdgeAt (F C : Set M) (p : M) : Prop :=
  ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, p ∈ φ.source ∧
    φ '' (φ.source ∩ F) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} ∧
    φ '' (φ.source ∩ C) = φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ y 1 = 0}

/-- The subset `F` of the 3-manifold `M` is a **Seifert surface** of the knot `K`: a compact,
connected, orientable surface, smoothly embedded in `M`, whose boundary is the image of `K`.  In
detail: with the subspace topology `F` is a connected orientable surface of some genus with one
boundary circle and no puncture (`Surface.IsOfType`, which makes it compact); near every point
of `F` off the knot, `F` is a smooth surface without boundary (`IsSurfaceAt`); and near every
point of the knot, `F` is a smooth surface whose boundary curve is the knot
(`IsSurfaceWithEdgeAt`).  The last condition puts the knot inside `F`.

See more: clay-rolfsen-ordered-groups p.42
Convention: the surface carries no orientation: it is connected and orientable, so exactly one of its two orientations induces the given direction on its boundary curve, the knot; the ambient space is any manifold modelled on `ℝ³`, the source's case being the 3-sphere. -/
def IsSeifertSurface (K : Link (𝓡 3) M 1) (F : Set M) : Prop :=
  (∃ g : ℕ, Surface.IsOfType F g 1 0) ∧
    (∀ p ∈ F \ K.carrier, IsSurfaceAt F p) ∧
      ∀ p ∈ K.carrier, IsSurfaceWithEdgeAt F K.carrier p

/-- The **genus** of the knot `K` (its Seifert genus): the least genus of a Seifert surface of
`K`, that is, the least `g` such that some Seifert surface of `K` is a surface of genus `g`.

See more: clay-rolfsen-ordered-groups p.42
Convention: the genus is `0` for a knot without any Seifert surface; every knot in the 3-sphere has one. -/
noncomputable def genus (K : Link (𝓡 3) M 1) : ℕ :=
  sInf {g | ∃ F : Set M, IsSeifertSurface K F ∧ Surface.IsOfType F g 1 0}

end Knot
