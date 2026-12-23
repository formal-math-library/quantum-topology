/-
Chern-Weil representatives of the classes μ(surface) and μ(point) on the irreducible connections.
-/
import Canon.InstantonFloer.Admissible.FibreSurface
import Canon.InstantonFloer.Admissible.Orientation
import Canon.Manifold.DifferentialForm
import Canon.Manifold.Integral

/-!
# The classes `μ` on the space of irreducible connections

On the product of the space of irreducible connections modulo gauge with `M` the adjoint of the
universal bundle has the connection that is `B` along `M` and, along the connections, has kernel
the forms `b` with `d_B^* b = 0`.  Its curvature at `(B, x)` is the curvature of `B` on two
vectors at `x`, the value `b X` on a horizontal `b` and a vector `X`, and on horizontal `b`, `c`
the section `γ` with `d_B^* d_B γ = -2 ∑ g^{μν} [b_μ, c_ν]`.  The form of `-p₁/4` is
`(1/8π²) tr (F ∧ F)` for the trace of two-by-two matrices, which is `-(1/16π²)` times the inner
product of `so(3)`.  Its slant products with a surface, given by the dual closed one-form, and with
a point, averaged over the volume, are the two forms defined here.

## Main definitions

* `InstantonFloer.Admissible.IsHorizontalPart`: the horizontal part of a tangent vector.
* `InstantonFloer.Admissible.IsVerticalCurvature`: the curvature on two horizontal vectors.
* `InstantonFloer.Admissible.IsSurfaceClassValue`: the two-form `μ(R)` of a surface `R`.
* `InstantonFloer.Admissible.IsPointClassValue`: the four-form `μ(y)` of a point `y`.
-/

open scoped Manifold ContDiff Matrix
open Set Module
open InstantonWeb

noncomputable section

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} (g : BifoldMetric A) (P : BifoldBundle A)

/-- The connection `B` on the bundle is irreducible: only the zero section of the adjoint bundle is
parallel.  Up to the gauge transformations of determinant one these are the points of `B*`. -/
def _root_.InstantonWeb.BifoldBundle.IsIrreducible (B : FrameOneForm A) : Prop :=
  P.IsConnection B ∧ ∀ θ, P.IsZeroForm θ → (∀ i, ∀ x ∈ A.domain i, covDeriv B θ i x = 0) → θ = 0

/-- The contraction `∑ g^{μν} [b_μ, c_ν]` of two 1-forms. -/
def contractedBracket (b c : FrameOneForm A) : FrameZeroForm A :=
  fun i x => ∑ μ, ∑ ν, (g.gram i x)⁻¹ μ ν • (b i x μ * c i x ν - c i x ν * b i x μ)

/-- The 1-form `bh` is the horizontal part at `B` of the 1-form `b`: `b` less an exact form
`d_B θ`, with `d_B^* bh = 0`.  At an irreducible connection there is exactly one. -/
def IsHorizontalPart (B b bh : FrameOneForm A) : Prop :=
  P.IsOneForm bh ∧ ∃ θ, P.IsZeroForm θ ∧ ∀ i, ∀ x ∈ A.domain i,
    (∀ μ, bh i x μ = b i x μ - covDeriv B θ i x μ) ∧ covAdjoint g B bh i x = 0

/-- The section `γ` is the curvature of the universal connection at `B` on the horizontal vectors
`b` and `c`: `d_B^* d_B γ = -2 ∑ g^{μν} [b_μ, c_ν]`.  At an irreducible connection there is exactly
one. -/
def IsVerticalCurvature (B b c : FrameOneForm A) (γ : FrameZeroForm A) : Prop :=
  P.IsZeroForm γ ∧ ∀ i, ∀ x ∈ A.domain i,
    covAdjoint g B (covDeriv B γ) i x = (-2 : ℝ) • contractedBracket g b c i x

/-- The three-form `Ω` on `M` is `ρ dx₀ ∧ dx₁ ∧ dx₂` in every chart. -/
def HasCoefficient (Ω : (p : M) → TangentSpace I p [⋀^Fin 3]→L[ℝ] ℝ)
    (ρ : A.Index → Coord 3 → ℝ) : Prop :=
  ∀ i, ∀ x ∈ A.domain i, Ω (A.chart i x) (fun k =>
    mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x (EuclideanSpace.single k 1)) = ρ i x

/-- The component along the coordinate `μ` of the one-form `η` on `M` in the chart `i`. -/
def chartComponent (η : (p : M) → TangentSpace I p [⋀^Fin 1]→L[ℝ] ℝ) (i : A.Index) (x : Coord 3)
    (μ : Fin 3) : ℝ :=
  η (A.chart i x) fun _ => mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x (EuclideanSpace.single μ 1)

/-- The two-form on `M` that the universal four-form leaves from the horizontal vectors `b`, `c`
with vertical curvature `γ`: `-(1/8π²) (⟨γ, F_B⟩ - ⟨b ∧ c⟩)`. -/
def slantTwoForm (B b c : FrameOneForm A) (γ : FrameZeroForm A) (i : A.Index) (x : Coord 3)
    (μ ν : Fin 3) : ℝ :=
  -(1 / (8 * Real.pi ^ 2)) * (innerEnd (γ i x) (curvature B i x μ ν) -
    (innerEnd (b i x μ) (c i x ν) - innerEnd (b i x ν) (c i x μ)))

/-- The function on `M` that the universal four-form leaves from four horizontal vectors with the
vertical curvatures `γ`: `-(1/8π²) (⟨γ₀₁, γ₂₃⟩ - ⟨γ₀₂, γ₁₃⟩ + ⟨γ₀₃, γ₁₂⟩)`. -/
def slantFunction (γ : Fin 4 → Fin 4 → FrameZeroForm A) (i : A.Index) (x : Coord 3) : ℝ :=
  -(1 / (8 * Real.pi ^ 2)) * (innerEnd (γ 0 1 i x) (γ 2 3 i x) -
    innerEnd (γ 0 2 i x) (γ 1 3 i x) + innerEnd (γ 0 3 i x) (γ 1 2 i x))

variable [IsManifold I ∞ M]

/-- The coefficient of the volume form of the metric for the orientation `o`: the density of the
metric with the sign of the chart. -/
def volumeCoefficient (o : Manifold.Orientation I M) (i : A.Index) (x : Coord 3) : ℝ :=
  Manifold.frameSign (o.toFun (A.chart i x)) (fun k => mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x
    (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ))) *
      Real.sqrt (g.gram i x).det

variable [T2Space M] [CompactSpace M]

/-- The number `r` is the value at the irreducible connection `B` on the tangent vectors `b` of the
two-form that the universal four-form leaves on the homology class dual to the closed one-form `η`:
the integral over `M` of `η ∧ W`, with `W` the slant by the horizontal parts of `b`. -/
def IsDualClassValue (o : Manifold.Orientation I M)
    (η : (p : M) → TangentSpace I p [⋀^Fin 1]→L[ℝ] ℝ) (B : FrameOneForm A)
    (b : Fin 2 → FrameOneForm A) (r : ℝ) : Prop :=
  (Manifold.IsSmoothForm I η ∧ Manifold.extDeriv I η = 0) ∧ P.IsIrreducible B ∧
    (∀ l, P.IsOneForm (b l)) ∧
      ∃ (bh : Fin 2 → FrameOneForm A) (γ : FrameZeroForm A)
        (Ω : (p : M) → TangentSpace I p [⋀^Fin 3]→L[ℝ] ℝ),
        (∀ l, IsHorizontalPart g P B (b l) (bh l)) ∧ IsVerticalCurvature g P B (bh 0) (bh 1) γ ∧
          HasCoefficient Ω (fun i x => ∑ k, chartComponent η i x k *
            slantTwoForm B (bh 0) (bh 1) γ i x (k + 1) (k + 2)) ∧
          r = Manifold.integral I o Ω

/-- The number `r` is the value at the irreducible connection `B` on the tangent vectors `b` of the
two-form that represents the class `μ(R)` of the closed oriented surface `R` in `M`.  On the space
of irreducible connections modulo gauge transformations these values are a closed form, whose de
Rham class is `-(1/4) p₁ / [R]` for the adjoint of the universal bundle:
`InstantonFloer.Admissible.exists_surfaceClassForm`, and
`InstantonFloer.Admissible.exists_surfaceClassForm_of_cover` with the bundle, the surface and the
Pontryagin form written out.  That form represents the topological class `p₁`:
`ComparisonTheorems.FramingNumber.representsClass_of_isRealChernWeilForm`.

See more: kronheimer-mrowka-knots-sutures-excision p.39 ; kronheimer-mrowka-knots-sutures-excision p.40 ; standard
Convention: `μ(R) = -(1/4) p₁ / [R]` for the universal adjoint bundle, half of Muñoz's class `α`; the universal four-form is not integrated over `R` itself but, times the closed one-form dual to `R`, over `M`, which gives the same class. -/
def IsSurfaceClassValue (o : Manifold.Orientation I M) (R : FibreSurface I M) (B : FrameOneForm A)
    (b : Fin 2 → FrameOneForm A) (r : ℝ) : Prop :=
  IsDualClassValue g P o R.dualForm B b r

/-- The number `r` is the value at the irreducible connection `B` on the tangent vectors `b` of the
four-form that represents the class `μ(y)` of a point `y` of the connected manifold `M`: the average
for the volume of the universal four-form on the horizontal parts of `b`.  On the space of
irreducible connections modulo gauge transformations these values are a closed form, whose de Rham
class is `-(1/4) p₁ / [y]` for the adjoint of the universal bundle and every point `y`:
`InstantonFloer.Admissible.exists_pointClassForm`, and
`InstantonFloer.Admissible.exists_pointClassForm_of_cover` with the bundle and its Pontryagin form
written out.  For the topological class `p₁`:
`InstantonFloer.Admissible.exists_representsClass_pointClass`.

See more: kronheimer-mrowka-knots-sutures-excision p.39 ; kronheimer-mrowka-knots-sutures-excision p.40 ; standard
Convention: `μ(y) = -(1/4) p₁ / [y]` for the universal adjoint bundle, `-1/4` of Muñoz's class `β`; all points of a connected manifold give one class, which the average over the points represents too. -/
def IsPointClassValue (o : Manifold.Orientation I M) (B : FrameOneForm A)
    (b : Fin 4 → FrameOneForm A) (r : ℝ) : Prop :=
  ConnectedSpace M ∧ P.IsIrreducible B ∧ (∀ l, P.IsOneForm (b l)) ∧
    ∃ (bh : Fin 4 → FrameOneForm A) (γ : Fin 4 → Fin 4 → FrameZeroForm A)
      (V Ω : (p : M) → TangentSpace I p [⋀^Fin 3]→L[ℝ] ℝ),
      (∀ l, IsHorizontalPart g P B (b l) (bh l)) ∧
        (∀ l m, IsVerticalCurvature g P B (bh l) (bh m) (γ l m)) ∧
        HasCoefficient V (volumeCoefficient g o) ∧
        HasCoefficient Ω (fun i x => volumeCoefficient g o i x * slantFunction γ i x) ∧
        r = Manifold.integral I o Ω / Manifold.integral I o V

end InstantonFloer.Admissible
