/-
Covariant derivatives and Sobolev completions of orbifold forms with values in the adjoint
bundle.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Canon.InstantonFloer.ConeBundle

/-!
# Sobolev completions of orbifold forms

The covariant derivative of tensors with values in the adjoint bundle combines the Levi-Civita
connection of the orbifold metric with the connection of the bundle.  Its iterates give the norm
`‖a‖² = ∑_{l ≤ k} ∫_{X ∖ S} |∇^l a|² dvol`, and the Sobolev space `Ľ²_k` is the completion of the
smooth orbifold sections in this norm.

## Main definitions

* `InstantonFloer.covDeriv G A a`: the covariant derivative in a chart.
* `InstantonFloer.ConeBundle.sobolevNormSq B k a`: the square of the norm.
* `InstantonFloer.ConeBundle.IsSobolevCompletion B p k H e`: the Sobolev space of orbifold
  `p`-forms, a complete inner product space with a dense isometric image of the smooth forms.
-/

open Matrix MeasureTheory
open scoped ContDiff ENNReal

noncomputable section

namespace InstantonFloer

/-- The Christoffel symbols `Γ^ρ_{μν}` of the metric with Gram matrix `G`:
`(1/2) ∑_σ G^{ρσ} (∂_μ G_{νσ} + ∂_ν G_{μσ} - ∂_σ G_{μν})`. -/
def christoffel (G : Coord → Matrix (Fin 4) (Fin 4) ℝ) (x : Coord) (μ ν ρ : Fin 4) : ℝ :=
  (1 / 2) * ∑ σ, (G x)⁻¹ ρ σ * (partialDeriv μ (fun y => G y ν σ) x +
    partialDeriv ν (fun y => G y μ σ) x - partialDeriv σ (fun y => G y μ ν) x)

/-- The covariant derivative of a tensor field for the Levi-Civita connection of `G` and the
connection with components `A`: the component on `(μ, ν₁, …, ν_p)` is
`∂_μ a_{ν₁…} + A_μ × a_{ν₁…} - ∑_s ∑_ρ Γ^ρ_{μ ν_s} a_{ν₁…ρ…}`. -/
def covDeriv {p : ℕ} (G : Coord → Matrix (Fin 4) (Fin 4) ℝ) (A : Coord → Fin 4 → Fin 3 → ℝ)
    (a : TensorField p) : TensorField (p + 1) := fun x idx =>
  partialDeriv (idx 0) (fun y => a y (Fin.tail idx)) x +
      crossProduct (A x (idx 0)) (a x (Fin.tail idx)) -
    ∑ s, ∑ ρ, christoffel G x (idx 0) (idx s.succ) ρ • a x (Function.update (Fin.tail idx) s ρ)

/-- The iterated covariant derivative `∇^l a`. -/
def iterCovDeriv {p : ℕ} (G : Coord → Matrix (Fin 4) (Fin 4) ℝ)
    (A : Coord → Fin 4 → Fin 3 → ℝ) (a : TensorField p) : (l : ℕ) → TensorField (p + l)
  | 0 => a
  | l + 1 => covDeriv G A (iterCovDeriv G A a l)

/-- The square of the length of a tensor `v` of degree `q` with values in `ℝ³`, for the Gram
matrix `G`: the full contraction of `v` with itself by the inverse of `G` and the scalar product
of `ℝ³`. -/
def tensorLengthSq {q : ℕ} (G : Matrix (Fin 4) (Fin 4) ℝ) (v : (Fin q → Fin 4) → Fin 3 → ℝ) :
    ℝ :=
  ∑ idx : Fin q → Fin 4, ∑ idx' : Fin q → Fin 4, (∏ s, G⁻¹ (idx s) (idx' s)) * (v idx ⬝ᵥ v idx')

/-- The image under an orbifold chart `f`, a map of degree two, with the domain `D` and the Gram
matrix `G`, of half the Riemannian measure: `√(det G) / 2` times Lebesgue measure on `D`. -/
def chartMeasure {Y : Type*} [MeasurableSpace Y] (f : Coord → Y) (D : Set Coord)
    (G : Coord → Matrix (Fin 4) (Fin 4) ℝ) : Measure Y :=
  Measure.map f (((volume : Measure Coord).restrict D).withDensity fun x =>
    ENNReal.ofReal (Real.sqrt (G x).det / 2))

namespace ConeBundle

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {S : Set X}
  (B : ConeBundle X S)

/-- The Riemannian measure of the orbifold metric on the Borel sets: the least measure on `X` that
is at least `chartMeasure` for each orbifold chart.  The charts agree on their overlaps, so this is
the measure which they glue to. -/
def volume : @Measure X (borel X) :=
  letI : MeasurableSpace X := borel X
  ⨆ i, chartMeasure (B.coverChart i) (B.coverDomain i) (B.metric i)

/-- The energy density `|∇^l a|²` at a point of `X`, for `∇` formed with `Ǎ₁`: its value at the
points of the orbifold charts over it, which agree for an orbifold form, as a supremum. -/
def energyDensity {p : ℕ} (l : ℕ) (a : B.Index → TensorField p) (x : X) : ℝ≥0∞ :=
  ⨆ (i : B.Index) (r ∈ B.coverDomain i) (_ : B.coverChart i r = x),
    ENNReal.ofReal (tensorLengthSq (B.metric i r)
      (iterCovDeriv (B.metric i) (B.connection i) (a i) l r) / p.factorial)

/-- The square of the norm of `Ľ²_{k, Ǎ₁}`: the sum over `l ≤ k` of the integrals of `|∇^l a|²`
over `X ∖ S`. -/
def sobolevNormSq {p : ℕ} (k : ℕ) (a : B.Index → TensorField p) : ℝ≥0∞ :=
  letI : MeasurableSpace X := borel X
  ∑ l ∈ Finset.range (k + 1), ∫⁻ x in Sᶜ, B.energyDensity l a x ∂B.volume

/-- The linear map `e` makes the complete inner product space `H` the completion of the space `N`
of sections in the norm `Ľ²_{k, Ǎ₁}`: its range is dense and it carries this norm to that of
`H`. -/
def IsNormCompletion {p : ℕ} (k : ℕ) (N : Submodule ℝ (B.Index → TensorField p)) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (e : N →ₗ[ℝ] H) : Prop :=
  DenseRange e ∧
    ∀ a : N, ENNReal.ofReal (‖e a‖ ^ 2) = B.sobolevNormSq k (a : B.Index → TensorField p)

/-- The complete inner product space `H`, with the linear map `e` on all smooth orbifold
`p`-forms with values in the adjoint bundle, is the Sobolev space `Ľ²_k(X̌; Λ^p ⊗ g_P̌)`: the
completion of these forms in the norm `Ľ²_{k, Ǎ₁}`.  Two such spaces are isometric by a unique
map compatible with the two maps from the forms.

See more: kronheimer-mrowka-unknot-detector p.20
See more: kronheimer-mrowka-unknot-detector p.21; kronheimer-mrowka-unknot-detector p.21
Convention: the completion is known by its universal property, a complete space with the smooth orbifold forms densely and isometrically inside; a `p`-form has the length of forms, the full contraction over `p!`. -/
def IsSobolevCompletion (p k : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (e : B.forms p →ₗ[ℝ] H) : Prop :=
  B.IsNormCompletion k (B.forms p) H e

end ConeBundle

end InstantonFloer
