/-
Instanton knot homology.
-/
import Canon.InstantonFloer.Admissible.SuturedHomology
import Canon.Sutured.KnotClosure

/-!
# Instanton knot homology

`KHI(K)` is the sutured instanton homology of the exterior of `K` with two meridional sutures.
The choices that enter it are a closure, a curve that meets the surface of the closure in an odd
number of points, and data and orientations for the instanton homology; the homology and its
summands are those of the closure.

## Main definitions

* `InstantonFloer.Admissible.KnotData K oZ`: the instanton knot homology `KHI(K)` with the choices
  that form it.
* `InstantonFloer.Admissible.KnotData.khi D i`: the summand `KHI(K, i)`.
* `InstantonFloer.Admissible.OrientationData.euler d S`: the Euler characteristic of a part of the
  instanton homology, such as a summand.
-/

open scoped Manifold ContDiff

noncomputable section

namespace InstantonFloer.Admissible

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z]

/-- An instanton knot homology group `KHI(Z, K)` of the knot `K` in the closed oriented 3-manifold
`(Z, oZ)`, with the choices from which it is formed: a closure of the exterior, a closed curve that
meets the surface of the closure in an odd number of points and is dual to the bundle, and the
metric, the perturbation and the orientations that the instanton homology of this bundle needs.  For
a knot that bounds a surface the closure comes with a capped Seifert surface to grade the group.

See more: kronheimer-mrowka-knots-sutures-excision p.46 ; kronheimer-mrowka-knots-sutures-excision p.48
Convention: the group with its choices and, if there is one, a Seifert surface to grade it; the source's `Y₁` is a closure by an annulus with the circle `β`, here any closure of positive genus and odd curve off the exterior; that all give isomorphic groups is a theorem, not built in; without `oZ`, `Z` is `S³`. -/
structure KnotData (K : Knot.Link (𝓡 3) Z 1)
    (oZ : Manifold.Orientation (𝓡 3) Z := by exact Manifold.sphereOrientation 3) where
  /-- The closure and the capped Seifert surface. -/
  geometry : Sutured.KnotClosure K oZ
  /-- The curve dual to the bundle. -/
  curve : Set geometry.Y
  /-- It meets the surface of the closure an odd number of times. -/
  isOddCurve : IsOddCurve geometry.closure curve
  /-- It misses the exterior, so the bundle is trivial there. -/
  disjoint_inclM : Disjoint curve (Set.range geometry.closure.inclM)
  /-- The metric and the perturbation. -/
  floerData : FloerData geometry.orientation curve
  /-- The orientations of the generators. -/
  orientations : OrientationData floerData
  /-- The instanton knot homology, a subspace of the homology of the closed manifold. -/
  knotHomology : Submodule ℂ orientations.homology
  /-- It is the instanton homology of the closure for its surface. -/
  knotHomology_eq : knotHomology = orientations.suturedHomology geometry.closure.fibreSurface

namespace KnotData

variable {K : Knot.Link (𝓡 3) Z 1} {oZ : Manifold.Orientation (𝓡 3) Z} (D : KnotData K oZ)

/-- The curve meets the surface of the closure oddly. -/
theorem meetsOddly : MeetsOddly D.geometry.closure.fibreSurface D.curve :=
  D.isOddCurve.meetsOddly

/-- The Seifert surface capped off in the closure, with its dual map; it is empty if the knot bounds
no surface. -/
def cappedSurface : FibreSurface (𝓡 3) D.geometry.Y :=
  ⟨({y | D.geometry.cappedDual y = 1}, D.geometry.cappedDual), by
    by_cases hK : ∃ F, Knot.IsSeifertSurface K F
    · have : Fact (∃ F, Knot.IsSeifertSurface K F) := ⟨hK⟩
      obtain ⟨-, -, -, -, -, ⟨h, h', -, h''⟩, -⟩ := D.geometry.isSeifertCapping
      exact ⟨rfl, h, h', h''⟩
    · obtain ⟨-, h⟩ := D.geometry.eq_empty (not_exists.1 hK)
      exact ⟨rfl, funext h ▸ contMDiff_const, fun y => by simp [h], fun y hy => by
        norm_num [h] at hy⟩⟩

/-- The summand `KHI(K, i)`, computed with the data: the generalised eigenspace of `μ` of the capped
Seifert surface for the eigenvalue `2 i` in the sutured instanton homology of the closure.

See more: kronheimer-mrowka-knots-sutures-excision p.48
Convention: the summand `i` is that of the eigenvalue `2 i`, as the line bundle of the monopole summand `i` has degree `2 i` on the capped surface; this is the Seifert surface closed up by one strip, with no copies of the surface of the closure, which would shift it; with none, all has degree 0, a default. -/
abbrev khi (i : ℤ) : Submodule ℂ D.orientations.homology :=
  doubledEigenPart D.knotHomology (D.orientations.mu D.cappedSurface) i

end KnotData

/-- The Euler characteristic of the subspace `S` of the instanton homology for the canonical grading
modulo two: the dimension of its even part less that of its odd part.

See more: kronheimer-mrowka-instanton-floer-homology p.1 ; kronheimer-mrowka-instanton-floer-homology p.8
Convention: for every subspace of `I_*(Y)_w`; the source takes it for the summands of instanton knot homology on the preferred closure; an infinite dimension would count as 0. -/
abbrev OrientationData.euler {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace H Y] [IsManifold I ∞ Y] {oY : Manifold.Orientation I Y} {w : Set Y}
    {a : FloerData oY w} (d : OrientationData a) (S : Submodule ℂ d.homology) : ℤ :=
  gradedDifference S d.parityPart

end InstantonFloer.Admissible
