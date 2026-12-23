/-
Riemannian metrics with a cone angle `π` along a submanifold of codimension two, and the product
of such a manifold with the real line.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# The orbifold cylinder over a manifold with a cone metric

An orbifold metric of cone angle `π` along `K` is a Riemannian metric off `K` which, read through
the branched double cover `(u, w) ↦ φ (u, w²)` of a chart `φ` adapted to `K`, extends to a
Riemannian metric of the double cover.  These charts and the charts of the manifold off `K` form
the orbifold, so that the metric determines it.  For a 3-manifold and a link the parameter `u`
runs in `ℝ`; on the cylinder over it, where `K` becomes the surface `ℝ × K`, in `ℝ × ℝ`.

## Main definitions

* `InstantonFloer.IsOrbifoldMetric I F K g`: the metric `g` has cone angle `π` along `K`.
* `InstantonFloer.cylinderSurface K`: the subset `ℝ × K` of the cylinder.
* `InstantonFloer.cylinderMetric I g`: the metric `dt² + g` of the cylinder.
* `InstantonFloer.IsProductOrbifold I F K g gZ`: `gZ` is the product orbifold over `g`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace InstantonFloer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The branched double cover `(u, w) ↦ (u, w²)` of `F × ℂ`. -/
def squareSnd (q : F × ℂ) : F × ℂ :=
  (q.1, q.2 ^ 2)

/-- The pullback of a field `g` of bilinear forms on `X` by a map `ψ` from a normed space. -/
def pullbackForm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (ψ : V → X) (q : V) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  (show E →L[ℝ] E →L[ℝ] ℝ from g (ψ q)).bilinearComp
    (show V →L[ℝ] E from mfderiv 𝓘(ℝ, V) I ψ q) (show V →L[ℝ] E from mfderiv 𝓘(ℝ, V) I ψ q)

/-- The map `φ` is a diffeomorphism from an open set of the normed space `V` onto an open set of
`X`. -/
def IsSmoothChart {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (φ : OpenPartialHomeomorph V X) : Prop :=
  ContMDiffOn 𝓘(ℝ, V) I ∞ φ φ.source ∧ ContMDiffOn I 𝓘(ℝ, V) ∞ φ.symm φ.target

/-- The field `g` of bilinear forms is an orbifold metric with cone angle `π` along the subset
`K` of the manifold `X`, whose normal directions form a complex line and whose tangent
directions are modelled on `F`:

* `K` is closed and off `K` the forms are symmetric, positive definite and smooth;
* around each point of `K` a chart `φ` from an open set of `F × ℂ` carries exactly the points
  with `w = 0` to `K`, and the pullback of `g` by `(u, w) ↦ φ (u, w²)` extends across `w = 0` to
  a smooth field of positive definite forms.

A neighbourhood of `w = 0` in the double cover, with the involution `w ↦ -w`, is then an
orbifold chart, and `g` is the metric that it carries.

See more: kronheimer-mrowka-unknot-detector p.20
Convention: the source's case is a closed manifold and a closed submanifold of codimension two (a surface in a 4-manifold, a link in a 3-manifold); any manifold without boundary, closed subset and `F` are allowed, so that the cylinder is covered too (no metric qualifies if there are boundary points); the values of `g` on `K` play no role. -/
def IsOrbifoldMetric (K : Set X)
    (g : ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) : Prop :=
  IsClosed K ∧
    (∀ x ∉ K, (∀ v w, g x v w = g x w v) ∧ ∀ v, v ≠ 0 → 0 < g x v v) ∧
    (∀ x ∉ K, ∃ φ : OpenPartialHomeomorph E X, IsSmoothChart I φ ∧ x ∈ φ.target ∧
      φ.target ⊆ Kᶜ ∧ ContDiffOn ℝ ∞ (pullbackForm I g φ) φ.source) ∧
    ∀ x ∈ K, ∃ φ : OpenPartialHomeomorph (F × ℂ) X, IsSmoothChart I φ ∧ x ∈ φ.target ∧
      (∀ p ∈ φ.source, φ p ∈ K ↔ p.2 = 0) ∧
      ∃ Q : F × ℂ → (F × ℂ) →L[ℝ] (F × ℂ) →L[ℝ] ℝ,
        ContDiffOn ℝ ∞ Q (squareSnd F ⁻¹' φ.source) ∧
        ∀ q ∈ squareSnd F ⁻¹' φ.source, (∀ v, v ≠ 0 → 0 < Q q v v) ∧
          (q.2 ≠ 0 → Q q = pullbackForm I g (φ ∘ squareSnd F) q)

/-- The surface `S = ℝ × K` in the cylinder `Z = ℝ × X`, when `K` is a link in a 3-manifold `X`.

See more: kronheimer-mrowka-unknot-detector p.31
See more: kronheimer-mrowka-unknot-detector p.32; kronheimer-mrowka-unknot-detector p.32 -/
def cylinderSurface {Y : Type*} (K : Set Y) : Set (ℝ × Y) :=
  Set.univ ×ˢ K

/-- The metric `dt² + g` on the cylinder `ℝ × X`: the square of the time component plus `g` of
the component along `X`. -/
def cylinderMetric (g : ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (p : ℝ × X) :
    TangentSpace (𝓘(ℝ, ℝ).prod I) p →L[ℝ] TangentSpace (𝓘(ℝ, ℝ).prod I) p →L[ℝ] ℝ :=
  show ℝ × E →L[ℝ] ℝ × E →L[ℝ] ℝ from
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.fst ℝ ℝ E)
        (ContinuousLinearMap.fst ℝ ℝ E) +
      (show E →L[ℝ] E →L[ℝ] ℝ from g p.2).bilinearComp (ContinuousLinearMap.snd ℝ ℝ E)
        (ContinuousLinearMap.snd ℝ ℝ E)

/-- The field `gZ` of forms on the cylinder `Z = ℝ × X` is that of the product orbifold `Ž` over
the orbifold `X̌` of the metric `g` with cone angle `π` along `K`: off the surface
`S = ℝ × K` it is `dt² + g`.  Its orbifold charts along `S` are the products of those of `g`
with the line.

See more: kronheimer-mrowka-unknot-detector p.31
See more: kronheimer-mrowka-unknot-detector p.32; kronheimer-mrowka-unknot-detector p.31
Convention: as for `InstantonFloer.IsOrbifoldMetric`, any manifold is allowed in place of a closed oriented connected 3-manifold, and the values on `S` play no role. -/
def IsProductOrbifold (K : Set X)
    (g : ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (gZ : ∀ p : ℝ × X,
      TangentSpace (𝓘(ℝ, ℝ).prod I) p →L[ℝ] TangentSpace (𝓘(ℝ, ℝ).prod I) p →L[ℝ] ℝ) :
    Prop :=
  IsOrbifoldMetric I F K g ∧ ∀ p ∉ cylinderSurface K, gZ p = cylinderMetric I g p

end InstantonFloer

end
