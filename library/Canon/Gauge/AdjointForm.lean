/-
Forms with values in the adjoint bundle of a flat connection on a three-manifold, the twisted
Laplacian and the propagator kernel.
-/
import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil.Universal
import Canon.Gauge.FlatConnectionSpace
import Canon.Jacobi.ConfigurationIntegral
import Canon.Manifold.DifferentialForm
import Canon.Manifold.HodgeStar

/-!
# Forms with values in an adjoint bundle

Let `P → M` be a smooth principal `G`-bundle over a three-manifold and `Θ` one of its flat
connections (`PrincipalBundle.flatConnections`), so that every point of `P` lies on a parallel
local section.  A form of degree `k` with values in `ad P` is given as a family `η p`, for the
points `p` of `P`, of
forms on the tangent space of `M` at the image of `p` with values in the Lie algebra, with
`η (p g) = Ad g⁻¹ (η p)`.  On an open set with a parallel section `s` it is the form
`x ↦ η (s x)` with values in the Lie algebra, and the twisted derivative is its derivative.

With a metric `μ` on `M` this gives the codifferential `(-1)ᵏ ⋆ d ⋆` on forms of degree `k` and
the twisted Laplacian `Δ = d d* + d* d`.  The kernel `L` of `d* Δ⁻¹` is the two-form on pairs of
points with values in `ad P ⊠ ad P` that gives this operator by integration over the second
point.

## Main definitions

* `Gauge.IsAdjointForm Θ η`: a smooth form with values in `ad P`.
* `Gauge.IsTwistedDeriv Θ η ζ`: `ζ = d η`.
* `Gauge.IsAcyclic Θ`: the twisted de Rham cohomology vanishes in every degree.
* `Gauge.IsTwistedLaplacian`: `ψ = Δ φ`.
* `Gauge.IsPropagatorKernel`: `L` is the Schwartz kernel of `d* Δ⁻¹`.
* `Gauge.IsInvariantUnderAdjointAction I G B`: `B` is invariant under `Ad`.
-/

open MulOpposite Set Module
open scoped Manifold ContDiff

noncomputable section

namespace Gauge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} (Θ : P.flatConnections I I' hP)

/-- The bilinear form `B` on the Lie algebra of `G` is **invariant under the adjoint action of
the group**: `B (Ad g x) (Ad g y) = B x y` for every `g` in `G`.

See more: standard textbooks
See more: goldman-invariant-functions p.7
Convention: invariance under the adjoint representation of the group, as a form on the adjoint bundle needs; symmetry and non-degeneracy of an orthogonal structure are separate conditions; it implies `B [z, x] y + B x [z, y] = 0` and is equivalent to it only for connected `G`. -/
def IsInvariantUnderAdjointAction (I : ModelWithCorners ℝ E H) (G : Type*) [TopologicalSpace G] [ChartedSpace H G]
    [Group G] [LieGroup I ∞ G] (B : LinearMap.BilinForm ℝ E) : Prop :=
  ∀ (g : G) (x y : GroupLieAlgebra I G),
    B (LieGroup.adjoint I G g x) (LieGroup.adjoint I G g y) = B x y

/-- The section `s` of `P` over the open set `U` is smooth and parallel for `Θ`.  As `Θ` is
flat, such sections pass through every point of `P`. -/
def IsParallelSection (U : Set M) (s : M → P.E) : Prop :=
  IsOpen U ∧ ContMDiffOn (𝓡 3) I' ∞ s U ∧
    ∀ x ∈ U, P.proj (s x) = x ∧ ∀ v,
      (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) (s x)
        (mfderiv (𝓡 3) I' s x v) = 0

/-- The form `x ↦ η (s x)` on the base with values in the Lie algebra. -/
def sectionForm {k : ℕ} (η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) (s : M → P.E) :
    (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] E :=
  fun x => η (s x)

/-- The family `η` is a **smooth form of degree `k` on `M` with values in `ad P`**: it changes by
`Ad g⁻¹` under the right action of `g` and is smooth along parallel local sections.

See more: ohtsuki-problems-invariants p.104
Convention: a form with values in `ad P = P ×_Ad 𝔤` is given by its components at the points of `P`. `Θ` is a flat connection of the smooth bundle `P`, so through every point of `P` there is a parallel local section and smoothness along these is smoothness of the form. -/
def IsAdjointForm {k : ℕ} (η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) : Prop :=
  (∀ (a : G) (p : P.E) (v : Fin k → EuclideanSpace ℝ (Fin 3)),
    η (op a • p) v = LieGroup.adjoint I G a⁻¹ (η p v)) ∧
  ∀ (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ x₀ : M,
    ContDiffOn ℝ ∞ (Manifold.formInChartB (𝓡 3) x₀ (sectionForm η s))
      ((extChartAt (𝓡 3) x₀).target ∩ (extChartAt (𝓡 3) x₀).symm ⁻¹' U)

/-- The form `ζ` with values in `ad P` is the twisted exterior derivative of `η`. -/
def IsTwistedDeriv {k : ℕ} (η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E)
    (ζ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E) : Prop :=
  ∀ (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ x ∈ U,
    ζ (s x) = Manifold.extDeriv (𝓡 3) (sectionForm η s) x

/-- The connection `Θ` is **acyclic**: the twisted de Rham cohomology `H^k(M; ad P)` vanishes in
every degree: a closed form of degree zero is zero and a closed form of degree `k + 1` is the
derivative of a smooth form.

See more: ohtsuki-problems-invariants p.104
Convention: `Θ` is a flat connection of the smooth bundle `P`; forms with values in `ad P` are equivariant families over the points of `P`, differentiated along its parallel local sections, which pass through every point of `P`. -/
def IsAcyclic : Prop :=
  (∀ η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] E,
    IsAdjointForm Θ η → IsTwistedDeriv Θ η 0 → η = 0) ∧
  ∀ (k : ℕ) (η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E),
    IsAdjointForm Θ η → IsTwistedDeriv Θ η 0 →
      ∃ ζ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E,
        IsAdjointForm Θ ζ ∧ IsTwistedDeriv Θ ζ η

variable (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  (o : Manifold.Orientation (𝓡 3) M)

/-- The Hodge star of a form with values in `ad P`. -/
def starAdjoint {k : ℕ} (l : ℕ) (η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) (p : P.E) :
    EuclideanSpace ℝ (Fin 3) [⋀^Fin l]→L[ℝ] E :=
  Manifold.hodgeStar g o l (fun _ : M => η p) (P.proj p)

/-- The form `ξ` is the twisted codifferential `(-1)^(k+1) ⋆ d ⋆ η` of the form `η` of degree
`k + 1`. -/
def IsTwistedCodiff {k : ℕ} (η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E)
    (ξ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) : Prop :=
  ∃ ζ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (2 - k + 1)]→L[ℝ] E,
    IsTwistedDeriv Θ (starAdjoint g o (2 - k) η) ζ ∧
      ∀ p, ξ p = (-1 : ℝ) ^ (k + 1) • starAdjoint g o k ζ p

/-- The form `ψ` is the twisted Laplacian `Δ φ = d d* φ + d* d φ` of the form `φ`.

See more: ohtsuki-problems-invariants p.104
Convention: the non-negative Laplacian, codifferential `(-1)ᵏ ⋆ d ⋆` in degree `k`; `φ` is not required smooth, off the source's smooth forms a derivative reads `0` where it does not exist; `Θ` is flat, so derivatives along parallel sections determine the derived forms at every point of `P`. -/
def IsTwistedLaplacian : {k : ℕ} → (P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) →
    (P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) → Prop
  | 0, φ, ψ => ∃ b, IsTwistedDeriv Θ φ b ∧ IsTwistedCodiff Θ g o b ψ
  | k + 1, φ, ψ => ∃ (a : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E)
      (b : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1 + 1)]→L[ℝ] E) (c d : P.E →
        EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E),
      IsTwistedCodiff Θ g o φ a ∧ IsTwistedDeriv Θ φ b ∧ IsTwistedDeriv Θ a c ∧
        IsTwistedCodiff Θ g o b d ∧ ψ = c + d

/-- The value at the points `p` over `x` and `q` over `y` of the three-form in `y` whose integral
gives the component along `ξ` of the value on `v` of the image of `ψ` under the kernel `L`: on
`w` it is the value of `L ∧ ψ` on `(0, w), (v, 0)`, the coefficients being contracted. -/
def kernelPairing
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    {k : ℕ} (ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E) (p q : P.E) (ξ : E)
    (v : Fin k → EuclideanSpace ℝ (Fin 3)) (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let u : Fin (2 + (k + 1)) → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := fun i =>
    Fin.append (fun j => (0, w j)) (fun j => (v j, 0)) (Fin.cast (by omega) i)
  ((2 * (k + 1).factorial : ℕ) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin (2 + (k + 1))),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      L p q ![u (σ (Fin.castAdd (k + 1) 0)), u (σ (Fin.castAdd (k + 1) 1))] ξ
        (ψ q fun j => (u (σ (Fin.natAdd 2 j))).2)

/-- The form `z ↦ L (s z.1) (t z.2)` on pairs of points, with coefficients in bilinear forms. -/
def kernelSectionForm
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (s t : M → P.E) :
    (z : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) z [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  fun z => L (s z.1) (t z.2)

/-- The family `L` is the **propagator kernel**, the Schwartz kernel of `d* Δ⁻¹`, of the flat
connection `Θ` for the metric `g` and the invariant inner product `B`: a two-form on pairs of
distinct points of `M` with values in `ad P ⊠ ad P`,
paired with `ad P ⊠ ad P` by the inner product `B`, smooth there, such that for every smooth form
`ψ` with values in `ad P` of positive degree, with `ψ = Δ φ`, the form `d* φ` is at `x` the
integral over `y` of `L(x, y) ∧ ψ(y)`, absolutely convergent; acyclicity is `Gauge.IsAcyclic`.

See more: ohtsuki-problems-invariants p.104
Convention: `L p q v ξ ζ` is the inner product of the value on `v` with `ξ ⊗ ζ`; the integral takes the vectors at `y` first; values on the diagonal play no part; degree zero is sent to zero; the source's connections are acyclic, so `Δ` is invertible; otherwise only the range of `Δ` is constrained. -/
def IsPropagatorKernel [T2Space M] [CompactSpace M] (B : LinearMap.BilinForm ℝ E)
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)) : Prop :=
  (B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B) ∧
  (∀ (a b : G) (p q : P.E) (v : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    (ξ ζ : E), L (op a • p) (op b • q) v ξ ζ =
      L p q v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G b ζ)) ∧
  (∀ (U W : Set M) (s t : M → P.E), IsParallelSection Θ U s → IsParallelSection Θ W t →
    ∀ p₀ : M × M, ContDiffOn ℝ ∞
      (Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2) ((𝓡 3).prod (𝓡 3)) p₀
        (kernelSectionForm L s t))
      ((extChartAt ((𝓡 3).prod (𝓡 3)) p₀).target ∩ (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm ⁻¹'
        {z | z.1 ∈ U ∧ z.2 ∈ W ∧ z.1 ≠ z.2})) ∧
  ∀ (k : ℕ) (φ ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E)
    (η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E),
    IsAdjointForm Θ φ → IsAdjointForm Θ ψ → IsTwistedLaplacian Θ g o φ ψ →
      IsTwistedCodiff Θ g o φ η →
      ∀ (p : P.E) (ξ : E) (v : Fin k → EuclideanSpace ℝ (Fin 3)) (q : M → P.E),
        (∀ y, P.proj (q y) = y) →
          Jacobi.Diagram.IsIntegralOverConfigurations o
            (fun (y : Fin 1 → M) (u : Fin 1 × Fin 3 → EuclideanSpace ℝ (Fin 3)) =>
              kernelPairing L ψ p (q (y 0)) ξ v fun i => u (0, i))
            (B (η p v) ξ)

end Gauge

end
