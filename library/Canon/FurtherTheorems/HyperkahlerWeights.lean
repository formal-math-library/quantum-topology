import Canon.Geometry.Manifold.AlmostComplex
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Riemannian.Pinched
import Canon.RozanskyWitten.WeightSystem

/-!
# Hyper-Kähler metrics and the weights of their curvature

A hyper-Kähler metric on a complex manifold has, besides multiplication by `i`, a second parallel
complex structure `J` that anticommutes with it. The fundamental forms of `J` and `K = i J` make
up a holomorphic symplectic form. Rozansky and Witten attach to a closed trivalent diagram the
curvature of the metric at every vertex, contracted along the edges with the inverse of this form.

## Main definitions

* `FurtherTheorems.HyperkahlerWeights.IsHyperkahler g J σ`: the metric `g` is hyper-Kähler with second
  complex structure `J` and holomorphic symplectic form `σ`.
* `FurtherTheorems.HyperkahlerWeights.IsCurvatureForm g σ R`: `R` is the part of type `(1, 1)` of the
  curvature of `g`, with its vector index lowered by `σ`.
* `FurtherTheorems.HyperkahlerWeights.IsDiagramForm g σ D η`: `η` is made of the curvature of `g` at
  the vertices of the diagram `D`.
* `FurtherTheorems.HyperkahlerWeights.IsCurvatureWeightSystem g σ W`: the linear map `W` takes every
  diagram to the class of this form.
-/

open Bundle Manifold Riemannian RozanskyWitten
open Complex (I)
open scoped Manifold ContDiff DirectSum

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.HyperkahlerWeights

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

/-- The metric `g` in the coordinates of the holomorphic chart at `x`. -/
def metricInChart (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : X => TangentSpace 𝓘(ℝ, E) x)
    (x : X) : E → E →L[ℝ] E →L[ℝ] ℝ :=
  AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner (chartAt E x)

/-- A field `A` of real endomorphisms of the tangent spaces in the coordinates of the chart at
`x`. -/
def endomorphismInChart (A : X → E →L[ℝ] E) (x : X) : E → E →L[ℝ] E := fun z =>
  let y := (chartAt E x).symm z
  (tangentCoordChange 𝓘(ℝ, E) y x y).comp ((A y).comp (tangentCoordChange 𝓘(ℝ, E) x y y))

/-- The smooth field `A` of endomorphisms is parallel for the Levi-Civita connection of `g`:
`(∇_u A) v = D_u A (v) + Γ (u, A v) - A Γ (u, v)` is zero, read at every point `x` in the chart at
`x`, with `Γ` the Christoffel symbols of `g`. -/
def IsParallel (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : X => TangentSpace 𝓘(ℝ, E) x)
    (A : X → E →L[ℝ] E) : Prop :=
  ∀ (x : X) (u v : E),
    let Γ : E → E → E := christoffel (metricInChart g x) (chartAt E x x)
    fderiv ℝ (endomorphismInChart A x) (chartAt E x x) u v + Γ u (A x v) - A x (Γ u v) = 0

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℂ (Fin m)) Y]
  [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) ω Y]

/-- The Riemannian metric `g` on the complex manifold `Y` is **hyper-Kähler**, with `J` as a second
complex structure and `σ` as its holomorphic symplectic form: multiplication by `i` and `J` are
anticommuting isometries of square `-1` of the tangent spaces, both parallel for the Levi-Civita
connection of `g`, and `σ (u, v) = g (J u, v) + i g (K u, v)` for the third complex structure
`K = i J`.

See more: rozansky-witten-hyper-kahler-geometry p.9
Convention: the holonomy in `Sp (n)` is said by the parallel complex structures `i`, `J` and `K = i J`, which make the real dimension `2 m` a multiple of `4`; the fundamental form of a complex structure `A` is `g (A u, v)`. -/
structure IsHyperkahler
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) ∞ (EuclideanSpace ℂ (Fin m))
      fun y : Y => TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) y)
    (J : Y → EuclideanSpace ℂ (Fin m) →L[ℝ] EuclideanSpace ℂ (Fin m))
    (σ : (y : Y) → TangentSpace 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) y [⋀^Fin 2]→L[ℂ] ℂ) : Prop where
  /-- `J` is a smooth field of endomorphisms of square `-1` -/
  isAlmostComplexStructure : IsAlmostComplexStructure (M := Y) J
  /-- `J` anticommutes with `i` -/
  map_I_smul : ∀ (y : Y) (v : EuclideanSpace ℂ (Fin m)), J y (I • v) = -(I • J y v)
  /-- multiplication by `i` is an isometry -/
  inner_I_smul : ∀ (y : Y) (u v : EuclideanSpace ℂ (Fin m)),
    g.inner y (I • u : EuclideanSpace ℂ (Fin m)) (I • v : EuclideanSpace ℂ (Fin m)) = g.inner y u v
  /-- `J` is an isometry -/
  inner_map : ∀ (y : Y) (u v : EuclideanSpace ℂ (Fin m)),
    g.inner y (J y u) (J y v) = g.inner y u v
  /-- multiplication by `i` is parallel -/
  isParallel_I : IsParallel g fun _ =>
    (I • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m))).restrictScalars ℝ
  /-- `J` is parallel -/
  isParallel : IsParallel g J
  /-- the holomorphic symplectic form -/
  form_apply : ∀ (y : Y) (u v : EuclideanSpace ℂ (Fin m)),
    σ y ![u, v] = g.inner y (J y u) v + I * g.inner y (I • J y u : EuclideanSpace ℂ (Fin m)) v

/-- The form `R` of type `(0, 1)` with values in `(T*)^{⊗3}` is the curvature of the hyper-Kähler
metric `g` with holomorphic symplectic form `σ`: the part of type `(1, 1)` of the Riemannian
curvature `F`, with its vector index lowered by `σ`. It is `R_u (a, b, c) = σ (a, F (u'', b') c)`,
with the part `u'' = (u + i I u) / 2` of type `(0, 1)` of `u` and the part `b' = (b - i I b) / 2` of
type `(1, 0)` of `b`, for `I` the complex structure and `F` extended to complex combinations of
directions. It is symmetric in `a`, `b` and `c`.

See more: kapranov-rozansky-witten-invariants p.31
See more: kapranov-rozansky-witten-invariants p.8
See more: kapranov-rozansky-witten-invariants p.28
Convention: `F (u, b) c = ∇_u ∇_b c - ∇_b ∇_u c - ∇_[u, b] c`; the antiholomorphic direction comes first; `σ` identifies `T` with `T*`. -/
structure IsCurvatureForm
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) ∞ (EuclideanSpace ℂ (Fin m))
      fun y : Y => TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) y)
    (σ : (y : Y) → TangentSpace 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) y [⋀^Fin 2]→L[ℂ] ℂ)
    (R : (y : Y) → TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) y [⋀^Fin 1]→L[ℝ]
      CovariantTensor (EuclideanSpace ℂ (Fin m)) 3) : Prop where
  /-- the metric is hyper-Kähler with holomorphic symplectic form `σ` -/
  exists_isHyperkahler : ∃ J, IsHyperkahler g J σ
  /-- the part of type `(1, 1)` of the curvature, lowered by `σ` -/
  apply_eq : ∀ (y : Y) (u : EuclideanSpace ℂ (Fin m)) (a : Fin 3 → EuclideanSpace ℂ (Fin m)),
    let F : EuclideanSpace ℂ (Fin m) → EuclideanSpace ℂ (Fin m) → EuclideanSpace ℂ (Fin m) :=
      fun v w => curvature (metricInChart g y) (chartAt (EuclideanSpace ℂ (Fin m)) y y) v w (a 2)
    R y (fun _ => u) a = σ y ![a 0, (4⁻¹ : ℂ) •
      (F u (a 1) + F (I • u) (I • a 1) + I • (F (I • u) (a 1) - F u (I • a 1)))]

/-- The form `η` of type `(0, 2k)` is the form of the closed trivalent diagram `D` with `2 k`
vertices for the hyper-Kähler metric `g` with holomorphic symplectic form `σ`: the lowered curvature
of `g` at every vertex, contracted along the edges with `σ⁻¹` and made alternating.

See more: rozansky-witten-hyper-kahler-geometry p.45
See more: kapranov-rozansky-witten-invariants p.28
Convention: the form does not depend on the orderings `c`, as the lowered curvature is symmetric. -/
def IsDiagramForm
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) ∞ (EuclideanSpace ℂ (Fin m))
      fun y : Y => TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) y)
    (σ : (y : Y) → TangentSpace 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) y [⋀^Fin 2]→L[ℂ] ℂ)
    {k : ℕ} (D : Jacobi.Diagram (Fin (2 * k)) Empty)
    (η : (y : Y) → TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) y [⋀^Fin (2 * k)]→L[ℝ] ℂ) : Prop :=
  ∃ R, IsCurvatureForm g σ R ∧ ∃ c : Choices D, η = weightForm σ R D c

/-- The linear map `W` from closed trivalent diagrams modulo AS and IHX to `⊕_k H^{0,2k}(Y)` is
the weight system that Rozansky and Witten attach to the hyper-Kähler metric `g` with holomorphic
symplectic form `σ`: its value on every diagram is the class of the form of the diagram.

See more: rozansky-witten-hyper-kahler-geometry p.45
See more: kapranov-rozansky-witten-invariants p.28
Convention: coefficients complex; degree `k` means `2 k` vertices, with value in `H^{0,2k}`. -/
def IsCurvatureWeightSystem
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) ∞ (EuclideanSpace ℂ (Fin m))
      fun y : Y => TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) y)
    (σ : (y : Y) → TangentSpace 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) y [⋀^Fin 2]→L[ℂ] ℂ)
    (W : Jacobi.Space ℂ Empty →ₗ[ℂ]
      ⨁ k : ℕ, DolbeaultCohomology (EuclideanSpace ℂ (Fin m)) Y (2 * k)) : Prop :=
  ∀ (k : ℕ) (D : Jacobi.Diagram (Fin (2 * k)) Empty), ∃ η a, IsDiagramForm g σ D η ∧
    DolbeaultCohomology.IsClassOf η a ∧ W (Jacobi.Space.of ℂ (2 * k) D) = DirectSum.lof ℂ ℕ _ k a

end FurtherTheorems.HyperkahlerWeights
