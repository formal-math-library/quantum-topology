/-
Bifolds that come from a smooth pair by normal coordinates along its singular set.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Canon.InstantonFloer.Webs.Bifold

/-!
# Bifolds in normal coordinates

A smooth manifold with a web or a foam in it becomes a bifold by means of normal coordinates along
the singular set: over an edge or a facet the chart is `(s, w) ↦ (s, w²)` in smooth coordinates of
the pair, and at a vertex, a seam or a tetrahedral point it carries rays across the singular
stratum to rays.  A bifold atlas of the pair need not be of this kind, as it keeps the smooth
structure of the manifold off the singular set only.

## Main definitions

* `InstantonWeb.IsSquareAcross`: maps that are squares across some of the axes.
* `InstantonWeb.BifoldAtlas.IsConicalAt`: a bifold in normal coordinates at a singular point.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set

noncomputable section

namespace InstantonWeb

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

/-- The vector `v` with its coordinates on the axes in `J` multiplied by `r`. -/
def stretch (J : Finset (Fin n)) (r : ℝ) (v : Coord n) : Coord n :=
  WithLp.toLp 2 fun k => if k ∈ J then r * v k else v k

/-- The map `q` is a square across the axes in `J`: it keeps the other coordinates and carries rays
across them to rays, at the square of the distance.  Across two axes it is smooth, such as `w ↦ w²`,
and across three axes it stretches the tangent vectors of a sphere at a point equally. -/
def IsSquareAcross (J : Finset (Fin n)) (q : Coord n → Coord n) : Prop :=
  (∀ v, stretch J 0 (q v) = stretch J 0 v) ∧
    (∀ r, 0 ≤ r → ∀ v, q (stretch J r v) = stretch J (r ^ 2) (q v)) ∧
    (∀ v, ‖q v - stretch J 0 v‖ = ‖v - stretch J 0 v‖ ^ 2) ∧
    (J.card = 2 → ContDiff ℝ ∞ q) ∧
    (J.card = 3 → ∀ v, stretch J 0 v ≠ v → DifferentiableAt ℝ q v ∧
      ∃ c : ℝ, ∀ w, stretch J 0 w = 0 → ⟪v, w⟫ = 0 → ‖fderiv ℝ q v w‖ = c * ‖w‖)

/-- At the singular point `p` the bifold is in normal coordinates of the smooth pair: in smooth
coordinates `φ` of some chart and `ψ` of `M` the chart is a square across the axes that the local
group of the point changes. -/
def BifoldAtlas.IsConicalAt {S : Set M} (A : BifoldAtlas n I M S) (p : M) : Prop :=
  ∃ (i : A.Index) (φ : Coord n → Coord n) (ψ : Coord n → M) (q : Coord n → Coord n),
    φ 0 ∈ A.domain i ∧ A.chart i (φ 0) = p ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ φ 0 ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) I ∞ ψ 0 ∧
      IsSquareAcross {k ∈ A.axes i | φ 0 k = 0} q ∧ ∀ᶠ v in 𝓝 0, A.chart i (φ v) = ψ (q v)

end InstantonWeb
