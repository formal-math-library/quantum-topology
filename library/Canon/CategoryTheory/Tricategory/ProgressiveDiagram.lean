import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.UnitInterval

/-!
# Progressive diagrams in the cube

A stratification of the cube `[0,1]ⁿ` cuts it into finitely many connected smooth submanifolds
(with corners on the boundary of the cube), the frontier of each being made of strata of lower
dimension. It is progressive when a stratum of dimension `j` reaches the boundary only through
the last `j` coordinates and projects regularly to them. The three-dimensional case is the
underlying picture of the diagrammatic calculus of Gray categories.

## Main definitions

* `CategoryTheory.CubeStratification n`: stratifications of `[0,1]ⁿ`.
* `CategoryTheory.Progressive3dDiagram`: progressive 3d diagrams.
-/

open scoped ContDiff

namespace CategoryTheory

/-- The map `g` defined on the open set `U ⊆ ℝⁿ` presents `s ⊆ [0,1]ⁿ` near `p` as a smooth
submanifold of dimension `j` transversal to the faces of the cube through `p`: it is smooth on
`U`, takes values in `ℝ^(n - j)`, at every point of `U` its differential restricted to the vectors
tangent to those faces is surjective, and the points of the cube in `U` that lie in `s` are exactly
those where `g` vanishes. -/
def IsSubmanifoldEquation {n : ℕ} (s : Set (Fin n → unitInterval)) (j : ℕ)
    (p : Fin n → unitInterval) (U : Set (Fin n → ℝ))
    (g : (Fin n → ℝ) → Fin (n - j) → ℝ) : Prop :=
  IsOpen U ∧ (fun k => (p k : ℝ)) ∈ U ∧ ContDiffOn ℝ ∞ g U ∧
    (∀ x ∈ U, ∀ w, ∃ v, fderiv ℝ g x v = w ∧ ∀ k, p k = 0 ∨ p k = 1 → v k = 0) ∧
    ∀ q : Fin n → unitInterval, (fun k => (q k : ℝ)) ∈ U → (q ∈ s ↔ g (fun k => (q k : ℝ)) = 0)

/-- A stratification of the cube `[0,1]ⁿ`: finitely many disjoint connected sets, the strata, that
cover the cube, each with a dimension `j ≤ n` and each near every one of its points, those on the
boundary of the cube included, the trace on the cube of a smooth `j`-dimensional submanifold of
`ℝⁿ` transversal to the faces through the point, so that it is a `j`-manifold with corners; the
closure of a stratum is made of that stratum and of strata of lower dimension.

See more: standard textbooks
Convention: strata are finitely many, connected, C^∞ with corners, transversal to the faces; a frontier has only strata of lower dimension; no orientations. -/
structure CubeStratification (n : ℕ) where
  /-- The index type of the strata. -/
  ι : Type
  [finite : Finite ι]
  /-- The strata. -/
  stratum : ι → Set (Fin n → unitInterval)
  /-- The dimension of each stratum. -/
  dim : ι → ℕ
  dim_le (i : ι) : dim i ≤ n
  isConnected (i : ι) : IsConnected (stratum i)
  pairwise_disjoint : Pairwise (Function.onFun Disjoint stratum)
  iUnion_eq : ⋃ i, stratum i = Set.univ
  closure_eq (i : ι) : ∃ J : Set ι, closure (stratum i) = ⋃ j ∈ J, stratum j ∧
    ∀ j ∈ J, j ≠ i → dim j < dim i
  exists_equation (i : ι) : ∀ p ∈ stratum i,
    ∃ U g, IsSubmanifoldEquation (stratum i) (dim i) p U g

namespace CubeStratification

variable {n : ℕ} (S : CubeStratification n)

/-- The union of the strata of dimension `j`. -/
def ofDim (j : ℕ) : Set (Fin n → unitInterval) :=
  ⋃ i, ⋃ _ : S.dim i = j, S.stratum i

/-- A point of a `j`-dimensional stratum `s` is on the boundary of the cube if and only if it is in
`(0,1)^(n - j) × ∂([0,1]^j)`. -/
def HasProgressiveBoundary : Prop :=
  ∀ i, ∀ p ∈ S.stratum i, (∃ k, p k = 0 ∨ p k = 1) ↔
    (∀ k : Fin n, (k : ℕ) < n - S.dim i → p k ≠ 0 ∧ p k ≠ 1) ∧
      ∃ k : Fin n, n - S.dim i ≤ (k : ℕ) ∧ (p k = 0 ∨ p k = 1)

/-- The projection of a `j`-dimensional stratum to its last `j` coordinates is regular: at each of
its points a vector tangent to the stratum whose last `j` coordinates vanish is zero. -/
def IsRegularAt (i : S.ι) : Prop :=
  ∀ p ∈ S.stratum i, ∃ U g, IsSubmanifoldEquation (S.stratum i) (S.dim i) p U g ∧
    ∀ v : Fin n → ℝ, fderiv ℝ g (fun k => (p k : ℝ)) v = 0 →
      (∀ k : Fin n, n - S.dim i ≤ (k : ℕ) → v k = 0) → v = 0

/-- A stratification of `[0,1]ⁿ` is progressive when its strata meet the boundary through their
last coordinates and project regularly to them; this says nothing for a stratum of dimension `0`
or `n`. For `n = 2` these are the progressive planar diagrams in a square. -/
def IsProgressive : Prop :=
  S.HasProgressiveBoundary ∧ ∀ i, S.IsRegularAt i

end CubeStratification

/-- A progressive 3d diagram: a stratification of the cube `[0,1]³`, with coordinates `(x, y, z)`
numbered `0, 1, 2`, such that

* a `j`-stratum `s` meets the boundary of the cube in `s ∩ ((0,1)^(3-j) × ∂([0,1]^j))`,
* the stratifications induced on the side faces `y = 0` and `y = 1` are progressive 2-dimensional
  diagrams in the coordinates `(x, z)`,
* the projection `(x, y, z) ↦ (y, z)` is regular on every surface,
* the projection `(x, y, z) ↦ z` is regular on every line.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.21
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.21
Convention: strata are finitely many, connected, C^∞ up to the boundary; regular: the projection has differential of maximal rank on tangent spaces; on a face, a j-stratum is a piece of a (j+1)-stratum. -/
structure Progressive3dDiagram extends CubeStratification 3 where
  boundary : toCubeStratification.HasProgressiveBoundary
  sideFace (y : unitInterval) : y = 0 ∨ y = 1 → ∃ T : CubeStratification 2, T.IsProgressive ∧
    ∀ j, T.ofDim j = {q | ![q 0, y, q 1] ∈ toCubeStratification.ofDim (j + 1)}
  regular₂ (i : ι) : dim i = 2 → toCubeStratification.IsRegularAt i
  regular₁ (i : ι) : dim i = 1 → toCubeStratification.IsRegularAt i

end CategoryTheory
