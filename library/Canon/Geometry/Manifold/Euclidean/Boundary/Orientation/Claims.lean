import Canon.Geometry.Manifold.Euclidean.Boundary

namespace Manifold.BoundaryStatement

open scoped Manifold ContDiff

open Manifold

variable {n : ℕ} [NeZero n]

/-- The map `ℝ^{n-1} → ℝ^n` that puts a zero in front: `(z₁, …, z_{n-1}) ↦ (0, z₁, …, z_{n-1})`.
Its image is the boundary hyperplane `{v₁ = 0}`. -/
noncomputable def insertZero (n : ℕ) (z : EuclideanSpace ℝ (Fin (n - 1))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n =>
    if h : (i : ℕ) = 0 then 0 else z ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩

/-- The map `ℝ^n → ℝ^{n-1}` that forgets the first coordinate. On `{v₁ = 0}` it undoes
`insertZero`. -/
noncomputable def dropZero (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n - 1)) :=
  WithLp.toLp 2 fun j : Fin (n - 1) => y ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩

/-- The map `ℝ^m → {v₁ = 0} ⊆ ℝ^{m+1}`, `z ↦ (0, z)`. It identifies the tangent space of the
boundary manifold with the hyperplane on which `FormOrientation.boundary` lives. -/
noncomputable def toHyperplane (m : ℕ) (z : EuclideanSpace ℝ (Fin m)) : boundaryHyperplane m :=
  ⟨WithLp.toLp 2 (Fin.cons 0 z), by simp [boundaryHyperplane]⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M]

variable (M) in
/-- In every chart of `M`, a point is on the boundary exactly when its image has first
coordinate `0`. This is what lets a chart of `M` restrict to a chart of `∂M`. -/
def BoundaryInChartStatement : Prop :=
  ∀ x y : M, y ∈ (chartAt (EuclideanHalfSpace n) x).source →
    (y ∈ (𝓡∂ n).boundary M ↔ (chartAt (EuclideanHalfSpace n) x y).1 0 = 0)

/-- The chart of `∂M` at `x` as a function: the chart of `M` at `x`, then forget the first
coordinate. -/
noncomputable def boundaryChartFun (x : M) (y : (𝓡∂ n).boundary M) :
    EuclideanSpace ℝ (Fin (n - 1)) :=
  dropZero n (chartAt (EuclideanHalfSpace n) x y.1).1

/-- A charted space structure on `∂M` over `ℝ^{n-1}` whose charts are those of `M`, restricted
to `∂M` with the first coordinate forgotten, and whose atlas holds only these charts. -/
def ChartsRestrict (cs : ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) ((𝓡∂ n).boundary M)) :
    Prop :=
  (∀ y : (𝓡∂ n).boundary M,
    (cs.chartAt y).source = {z | z.1 ∈ (chartAt (EuclideanHalfSpace n) y.1).source} ∧
    ∀ z ∈ (cs.chartAt y).source, cs.chartAt y z = boundaryChartFun y.1 z) ∧
  cs.atlas = Set.range cs.chartAt

variable (M) in
/-- `∂M` is a smooth `(n - 1)`-manifold: there are restricted charts on it, and their chart
changes are smooth. -/
def BoundaryManifoldStatement : Prop :=
  ∃ cs : ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) ((𝓡∂ n).boundary M),
    ChartsRestrict cs ∧ (letI := cs; IsManifold (𝓡 (n - 1)) ∞ ((𝓡∂ n).boundary M))

variable (M) in
/-- The chart changes of `M` are block triangular at boundary points: their derivative keeps the
hyperplane `{v₁ = 0}` and sends `e₁` to a vector with positive first coordinate, so it keeps
the inward side. -/
def ChartChangeStatement : Prop :=
  ∀ x x' y : M, y ∈ (chartAt (EuclideanHalfSpace n) x).source →
    y ∈ (chartAt (EuclideanHalfSpace n) x').source → y ∈ (𝓡∂ n).boundary M →
    (∀ v : EuclideanSpace ℝ (Fin n), v 0 = 0 → tangentCoordChange (𝓡∂ n) x x' y v 0 = 0) ∧
    0 < tangentCoordChange (𝓡∂ n) x x' y (EuclideanSpace.single 0 1) 0

variable (M) in
/-- For restricted charts on `∂M`, the inclusion `∂M → M` is a smooth embedding, and its
differential in the preferred charts is `z ↦ (0, z)`. -/
def InclusionStatement : Prop :=
  ∀ (cs : ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) ((𝓡∂ n).boundary M)), ChartsRestrict cs →
    letI := cs
    IsSmoothEmbedding (𝓡 (n - 1)) (𝓡∂ n) ∞ (Subtype.val : (𝓡∂ n).boundary M → M) ∧
      ∀ (y : (𝓡∂ n).boundary M) (v : EuclideanSpace ℝ (Fin (n - 1))),
        (mfderiv (𝓡 (n - 1)) (𝓡∂ n) (Subtype.val : (𝓡∂ n).boundary M → M) y v :
          EuclideanSpace ℝ (Fin n)) = insertZero n v

/-- The orientation `o'` of the manifold `∂M` is the one induced by `o`, outward normal first: at
each boundary point `y`, a frame `w` of `T_y∂M = ℝ^{n-1}` is positive for `o'` iff `(0, w)` is
positive for `FormOrientation.boundary o y`. -/
def InducedBy (cs : ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) ((𝓡∂ n).boundary M))
    (hM : letI := cs; IsManifold (𝓡 (n - 1)) ∞ ((𝓡∂ n).boundary M))
    (o : FormOrientation (𝓡∂ n) M n)
    (o' : letI := cs; haveI := hM; FormOrientation (𝓡 (n - 1)) ((𝓡∂ n).boundary M) (n - 1)) :
    Prop :=
  letI := cs
  haveI := hM
  ∀ (α' : VolumeForm (𝓡 (n - 1)) ((𝓡∂ n).boundary M) (n - 1)) (y : (𝓡∂ n).boundary M)
    (β : boundaryHyperplane (n - 1) [⋀^Fin (n - 1)]→ₗ[ℝ] ℝ) (hβ : β ≠ 0),
    Quotient.mk _ α' = o' → rayOfNeZero ℝ β hβ = o.boundary y →
    ∀ w : Fin (n - 1) → EuclideanSpace ℝ (Fin (n - 1)),
      (0 < α'.toFun y w ↔ 0 < β fun i => toHyperplane (n - 1) (w i))

variable (M) in
/-- Milnor–Stasheff's induced orientation of `τ^{n-1}(∂M)`: for restricted charts on `∂M`,
every orientation `o` of `M` induces an orientation of the manifold `∂M` that agrees at every
boundary point with `FormOrientation.boundary o`. -/
def BoundaryOrientationStatement : Prop :=
  ∀ (cs : ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) ((𝓡∂ n).boundary M))
    (hM : letI := cs; IsManifold (𝓡 (n - 1)) ∞ ((𝓡∂ n).boundary M)), ChartsRestrict cs →
    ∀ o : FormOrientation (𝓡∂ n) M n,
      ∃ o' : (letI := cs; haveI := hM; FormOrientation (𝓡 (n - 1)) ((𝓡∂ n).boundary M) (n - 1)),
        InducedBy cs hM o o'

variable (n M) in
/-- The whole build: the boundary charts, the chart-change fact, the inclusion, and the induced
orientation of `∂M`. -/
structure BuildStatement : Prop where
  boundaryInChart : BoundaryInChartStatement (n := n) M
  chartChange : ChartChangeStatement (n := n) M
  boundaryManifold : BoundaryManifoldStatement (n := n) M
  inclusion : InclusionStatement (n := n) M
  boundaryOrientation : BoundaryOrientationStatement (n := n) M

end Manifold.BoundaryStatement
