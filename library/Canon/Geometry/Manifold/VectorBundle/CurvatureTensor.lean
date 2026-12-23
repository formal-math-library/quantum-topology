/-
The curvature tensor of a connection on a smooth complex vector bundle.
-/
import Canon.Geometry.Manifold.VectorBundle.ComplexConnection
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Topology.Sets.Opens

/-!
# The curvature tensor of a connection

Let `ζ` be a smooth complex vector bundle over a smooth manifold `M` and `∇` a connection on `ζ`
(`ComplexVectorBundle.Connection`), a map from smooth sections of `ζ` to smooth one-forms with
values in `ζ`.  The connection extends to one-forms with values in `ζ` by
`∇(θ ⊗ s) = dθ ⊗ s - θ ∧ ∇s`, and the composite `∇ ∘ ∇` is linear over the functions.  The
curvature tensor of `∇` is the smooth two-form `K` with values in the endomorphisms of `ζ` such
that `K s = ∇(∇ s)` for every smooth section `s`.

## Main definitions

* `CovariantDerivative.extDerivOneForm cov θ X Y`: the extension of a connection to one-forms
  `θ` with values in the bundle, evaluated on two vector fields,
  `(∇θ)(X, Y) = ∇_X (θ Y) - ∇_Y (θ X) - θ [X, Y]`.
* `ComplexVectorBundle.Connection.IsCurvatureTensor cov K`: the two-form `K` with values in the
  complex endomorphisms of the bundle is the curvature tensor of the connection `cov`.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V]

/-- The extension of a covariant derivative `∇` to one-forms `θ` with values in the bundle,
evaluated on two vector fields `X`, `Y` at the point `x`:
`(∇θ)(X, Y) = ∇_X (θ Y) - ∇_Y (θ X) - θ [X, Y]`.  For `θ = α ⊗ s`, with `α` a one-form and `s` a
section, this is `dα (X, Y) s - (α X ∇_Y s - α Y ∇_X s)`, the value of `dα ⊗ s - α ∧ ∇s`, where
`dα (X, Y) = X (α Y) - Y (α X) - α [X, Y]` and `(α ∧ β)(X, Y) = α X β Y - α Y β X`.  Applied to
`θ = ∇s` it gives `∇_X ∇_Y s - ∇_Y ∇_X s - ∇_[X, Y] s`. -/
def CovariantDerivative.extDerivOneForm (cov : CovariantDerivative I F V)
    (θ : (x : M) → TangentSpace I x →L[ℝ] V x) (X Y : (x : M) → TangentSpace I x) (x : M) :
    V x :=
  cov (fun y => θ y (Y y)) x (X x) - cov (fun y => θ y (X y)) x (Y x)
    - θ x (VectorField.mlieBracket I X Y x)

variable [IsManifold I ∞ M] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [VectorBundle ℂ F V]

/-- The curvature tensor of a connection `∇` on a smooth complex vector bundle `ζ` over a smooth
manifold `M`.  Let `K` be a two-form on `M` with values in the endomorphisms of `ζ`: a family of
alternating real bilinear forms on the tangent spaces of `M` with values in the complex linear
endomorphisms of the fibres of `ζ`.  It is the curvature tensor of `∇` when it is a smooth section
and `K s = ∇(∇ s)` for the smooth sections `s` of `ζ`, both read on the open subsets of `M`: for
every open subset `U` of `M`, all vector fields `X`, `Y` and every section `s` of `ζ` which are
smooth on `U`,

* the section `K (X, Y) s` of `ζ` is smooth on `U`;
* `K (X, Y) s = (∇(∇ s))(X, Y) = ∇_X ∇_Y s - ∇_Y ∇_X s - ∇_[X, Y] s` at every point of `U`,
  where `∇` on the one-form `∇ s` is the standard extension
  (`CovariantDerivative.extDerivOneForm`).

Near every point there are smooth fields through any given vectors, so that these conditions fix
`K`, and `∇(∇ s)` at a point depends on `s` only through the value of `s` at that point.  On a
Hausdorff finite-dimensional manifold it is enough to take `U = M`.

See more: standard textbooks
Convention: `K x` is an alternating real bilinear form on `T_x M` with values in `Hom_ℂ(ζ_x, ζ_x)`, the same datum as an element of `Λ² τ_c^* ⊗ Hom(ζ, ζ)` at `x`; `K` is a smooth section when it carries the fields smooth on an open subset to sections smooth there; fields are given at all points of `M`, and only their values on the open subset matter; fibres of `ζ` may be Banach spaces. -/
def ComplexVectorBundle.Connection.IsCurvatureTensor
    (cov : ComplexVectorBundle.Connection I F V)
    (K : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (V x →L[ℂ] V x)) : Prop :=
  ∀ (U : TopologicalSpace.Opens M) (X Y : (x : M) → TangentSpace I x) (s : (x : M) → V x),
    CMDiff[(U : Set M)] ∞ (T% X) → CMDiff[(U : Set M)] ∞ (T% Y) →
      CMDiff[(U : Set M)] ∞ (T% s) →
        CMDiff[(U : Set M)] ∞ (T% (fun x => K x ![X x, Y x] (s x))) ∧
          ∀ x ∈ U, K x ![X x, Y x] (s x) =
            cov.toCovariantDerivative.extDerivOneForm (cov.toCovariantDerivative s) X Y x
