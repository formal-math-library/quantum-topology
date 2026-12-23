/-
The volume of a hyperbolic structure with prescribed holonomies of the meridians of a link.
-/
import Canon.Hyperbolic.ConeVolume
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# The volume of a deformed hyperbolic structure on a link complement

Let every component of a link `L` in `N` have a real parameter `a`.  `(N \ L)_a` is `N \ L` with a
hyperbolic structure, in general not complete, in which a meridian of a component has a holonomy
conjugate to an upper triangular matrix with the eigenvalues `exp (± π i a)`.

## Main definitions

* `Hyperbolic.IsDeformedLinkStructure L a m`: the metric `m` on `N \ L` gives `(N \ L)_a`.
* `Hyperbolic.deformedLinkVolume L a`: the volume of `(N \ L)_a`.
-/

open Real
open scoped ENNReal Topology

noncomputable section

namespace Hyperbolic

variable {N : Type*} [TopologicalSpace N]

/-- The union of the components of `L` with parameter `0`: the cusps. -/
def deformedLinkVolume.cusps (L : Set N) (a : ConnectedComponents L → ℝ) : Set N :=
  {x | ∃ h : x ∈ L, a (ConnectedComponents.mk ⟨x, h⟩) = 0}

/-- The metric of `Y` is that of a hyperbolic 3-manifold, complete or not: every point is the
centre of a ball isometric to a ball of hyperbolic 3-space, and the distance of two points is the
infimum of the lengths of the paths between them. -/
def IsDeformedLinkStructure.IsHyperbolicMetric (Y : Type*) [MetricSpace Y] : Prop :=
  IsConeManifold Y ∅ 0 ∧
    ∀ x y : Y, edist x y = ⨅ γ : Path x y, eVariationOn γ Set.univ

/-- In the hyperbolic metric `m` on `N \ L` a meridian of `L` about the point `y` of `L` has a
holonomy conjugate to an upper triangular matrix with the eigenvalues `exp (± π i a)`.

About `y` there are coordinates in `ℂ × ℝ` in which `L` is the axis `0 × ℝ`.  Off the axis they are
`(exp w, s)`, and the meridian takes `w` to `w + 2πi`.  In the coordinates `(w, s)` there is a
developing map `dev`, a local isometry to hyperbolic space, and the holonomy `g` of the meridian is
triangular with these eigenvalues.  They fix `a` only up to an even number.  So, for `a ≠ 0`, the
developed meridian has to turn through the angle `2πa` about the vertical axis: the complex
coordinate of `dev` has a continuous logarithm that grows by `2πia`. -/
def IsDeformedLinkStructure.HasMeridianHolonomy (L : Set N) (m : MetricSpace ↥Lᶜ) (y : N)
    (a : ℝ) : Prop :=
  ∃ (φ : OpenPartialHomeomorph N (ℂ × ℝ)) (dev : ℂ × ℝ → UpperHalfSpace)
    (g : Matrix.SpecialLinearGroup (Fin 2) ℂ),
    y ∈ φ.source ∧ φ.target = Set.univ ∧ (∀ x ∈ φ.source, x ∈ L ↔ (φ x).1 = 0) ∧
    (∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U, ∀ x x' : ↥Lᶜ,
      φ.symm (Complex.exp q.1, q.2) = x → φ.symm (Complex.exp q'.1, q'.2) = x' →
        dist (dev q) (dev q') = m.dist x x') ∧
    g 1 0 = 0 ∧ g 0 0 = Complex.exp (π * a * Complex.I) ∧
    (∀ w s, dev (w + 2 * π * Complex.I, s) = moebius g (dev (w, s))) ∧
    (a ≠ 0 → ∃ ζ : ℂ × ℝ → ℂ, Continuous ζ ∧ (∀ p, (dev p).z = Complex.exp (ζ p)) ∧
      ∀ w s, ζ (w + 2 * π * Complex.I, s) = ζ (w, s) + 2 * π * a * Complex.I)

/-- The metric `m` on `N \ L` gives `(N \ L)_a`: it makes `N \ L` a hyperbolic 3-manifold of finite
volume, complete or not, in which a meridian of each component of `L` has a holonomy conjugate to an
upper triangular matrix with the eigenvalues `exp (± π i a)`, where `a` is the parameter of that
component.

The holonomy does not say where the manifold ends, because `N \ L` also lies in itself as a proper
part.  So the ends are those of the source: with the components of parameter `a ≠ 0` the manifold is
complete, that is, some complete metric on `N` without the other components, the cusps, extends `m`.

See more: costantino-6j-hyperbolic-volume p.6
See more: costantino-6j-hyperbolic-volume p.15
Convention: besides the holonomies, asked are the ends (`a ≠ 0`: the component completes the metric; `a = 0`: a cusp, complete, of finite volume) and that a meridian turns through `2πa` (eigenvalues fix `a` mod `2`). Any `L ⊆ N`, any `a` (source: a hyperbolic link in `#ₖ S²×S¹`, `a` near `0`). -/
def IsDeformedLinkStructure (L : Set N) (a : ConnectedComponents L → ℝ) (m : MetricSpace ↥Lᶜ) :
    Prop :=
  m.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype ∧
    @IsDeformedLinkStructure.IsHyperbolicMetric _ m ∧
    (∃ m' : MetricSpace ↥(deformedLinkVolume.cusps L a)ᶜ,
      m'.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype ∧
      @CompleteSpace _ m'.toUniformSpace ∧
      ∀ (x x' : ↥(deformedLinkVolume.cusps L a)ᶜ) (h : (x : N) ∈ Lᶜ) (h' : (x' : N) ∈ Lᶜ),
        m'.dist x x' = m.dist ⟨x, h⟩ ⟨x', h'⟩) ∧
    @deformedVolume.metricVolume _ m < ⊤ ∧
    ∀ y : L, IsDeformedLinkStructure.HasMeridianHolonomy L m y (a (ConnectedComponents.mk y))

/-- The volume of `(N \ L)_a`, the hyperbolic structure on the complement of the link `L` in which
a meridian of each component has a holonomy conjugate to an upper triangular matrix with the
eigenvalues `exp (± π i a)` for the parameter `a` of that component.

See more: costantino-6j-hyperbolic-volume p.6
See more: costantino-6j-hyperbolic-volume p.15
See more: costantino-6j-hyperbolic-volume p.16
Convention: the infimum over the metrics that give `(N \ L)_a`, for every `a` and any `L ⊆ N` (the source: a fundamental shadow link or other hyperbolic link, `a` near `0`, where all of them have the same volume); no choice of one; `⊤` if none. -/
def deformedLinkVolume (L : Set N) (a : ConnectedComponents L → ℝ) : ℝ≥0∞ :=
  ⨅ m : {m : MetricSpace ↥Lᶜ // IsDeformedLinkStructure L a m}, @deformedVolume.metricVolume _ m.1

end Hyperbolic
