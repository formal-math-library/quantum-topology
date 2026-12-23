/-
The fibre BV integral of a half-density over a Lagrangian subspace, for a quadratic exponent.
-/
import Canon.FieldTheory.BVBFV.GaussianPushforward
import Canon.FieldTheory.BVBFV.GradedLinearMap
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# BV pushforwards with a quadratic exponent

Let `(V, b)` be odd symplectic, `Φ : V₀ → V` a map preserving the forms, and `L` a Lagrangian
subspace of the orthogonal of the image.  A half-density on `V` restricts to `V₀` times `L` as a
half-density on `V₀` times a density on `L`, which is then integrated over `L`.

When the density is `exp (i Q / ħ) g`, with `Q` a nondegenerate quadratic form on `L` and `g` a
formal function, the integral is the Gaussian integral of `exp (i Q / ħ)` times the expectation
value of `g` for this weight, which is a power series in `ħ` given by Wick's rule.

## Main definitions

* `BVBFV.gaussianIntegral deg q ħ`: the Gaussian integral over a graded space.
* `BVBFV.expectationValue deg q W g`: the expectation value of a formal function.
* `BVBFV.IsBVPushforward b Φ L Q √ħ Ψ Ψ₀`: the half-density `Ψ₀` is the fibre integral of `Ψ`.
-/

open Module Filter
open scoped Matrix Topology

noncomputable section

namespace BVBFV

/-- The **Gaussian integral** `∫ exp (i/ħ · ½ ∑ q r s t_r t_s) dt` over the graded space with
coordinates `t r` of degrees `deg r`.

* Over the coordinates of even degree it is the oscillatory integral: the limit for `ε → 0` of the
  integrals with the damping factor `exp (-ε x · x)`.
* Over those of odd degree, `k` in number, it is the Berezin integral
  `(i/ħ) ^ (k/2) |det q₁| ^ (1/2)`, for the block `q₁` of `q`.

See more: cmr-perturbative-quantum-gauge p.7
See more: standard textbooks
Convention: up to sign, as the source's states are: of the Pfaffian of the odd block the absolute value is taken; meant for nonzero `ħ` and a graded symmetric `q` of even degree with nondegenerate blocks, where the limit exists. -/
def gaussianIntegral {m : ℕ} (deg : Fin m → ℤ) (q : Matrix (Fin m) (Fin m) ℝ) (ħ : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun ε : ℝ => ∫ x : {r // Even (deg r)} → ℝ, Complex.exp
    (Complex.I / (2 * ħ) * (x ⬝ᵥ q.submatrix Subtype.val Subtype.val *ᵥ x : ℝ) -
      ε * (x ⬝ᵥ x : ℝ))) *
  ((Complex.I / ħ) ^ (Fintype.card {r // Odd (deg r)} / 2) *
    (Real.sqrt |(q.submatrix (fun r : {r // Odd (deg r)} => r.1) (fun r => r.1)).det| : ℝ))

section Expectation

variable {S R : Type*} [CommRing S] [CommRing R] [Algebra S R]

/-- One Wick contraction: `∑ q⁻¹ r s g (e r :: e s :: l)`. -/
def wickContraction {m : ℕ} (deg : Fin m → ℤ) (q : Matrix (Fin m) (Fin m) S) (W : GradedSpace.{0})
    (g : List (W.prod (lineSpace deg)).Point → R) :
    List (W.prod (lineSpace deg)).Point → R :=
  fun l => ∑ r, ∑ s, q⁻¹ r s • g (⟨Sum.inr r, (1 : ℝ)⟩ :: ⟨Sum.inr s, (1 : ℝ)⟩ :: l)

/-- The **expectation value** of a formal function `g` of coordinates `t` on lines and of
parameters for the Gaussian weight `exp (i/ħ · ½ ∑ q r s t_r t_s)`, with `q` an invertible graded
symmetric matrix, as a formal power series in `ħ`.

The entries of `q` lie in any ring `S` over which the values of `g` form an algebra: real numbers
for an action, complex numbers or rational functions for a weight `exp (-H(t, t) / 2)`, which is
that of `q = i H` for `ħ = 1`.

By Wick's rule the coordinates are contracted pairwise, `t_r` and `t_s` with `iħ q⁻¹ r s`.  On a
list of parameters the coefficient of `ħ ^ k` is thus `(i/2) ^ k / k!` times `Cᵏ g`, for `C` one
contraction with `q⁻¹`.

See more: cmr-perturbative-quantum-gauge p.7
See more: dimofte-garoufalidis-quantum-content-gluing p.6
See more: standard textbooks
Convention: meant for graded symmetric `q` of even degree; the weight is `exp (i q(t, t) / 2ħ)`, so where a source has `exp (-H(t, t) / 2)`, `H` is `-i q / ħ`; normalised, so that the value of `1` is `1`; functions are given by their Taylor coefficients on lists, with values in any commutative algebra. -/
def expectationValue [Algebra ℂ R] {m : ℕ} (deg : Fin m → ℤ) (q : GL (Fin m) S)
    (W : GradedSpace.{0}) (g : List (W.prod (lineSpace deg)).Point → R) :
    List W.Point → PowerSeries R :=
  fun l => PowerSeries.mk fun k => ((Complex.I / 2) ^ k / (k.factorial : ℂ)) •
    (wickContraction deg (q : Matrix (Fin m) (Fin m) S) W)^[k] g
      (l.map fun x => ⟨Sum.inl x.1, x.2⟩)

end Expectation

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {V₀ : ℤ → Type} [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)]

/-- The vectors `e r` are a basis of `L`, the vectors `f r` are dual to them and orthogonal to the
image of `Φ`, and the basis `v` of `V` is made of both and of the image of the basis `u` of `V₀`. -/
def IsFibreFrame (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (Φ : ∀ g, V₀ g →ₗ[ℝ] V g)
    (L : ∀ g, Submodule ℝ (V g)) {m : ℕ} (u : GradedBasis V₀) (e f : Fin m → Σ g, V g)
    (v : GradedBasis V) : Prop :=
  (∀ r, (e r).2 ∈ L (e r).1) ∧
  (∀ k, Submodule.span ℝ {x : V k | ∃ r, e r = ⟨k, x⟩} = L k) ∧
  (∀ r, (f r).2 ∈ orthogonal b (fun k => LinearMap.range (Φ k)) (f r).1) ∧
  (∀ r s, b (e r).1 (f s).1 (e r).2 (f s).2 = if r = s then 1 else 0) ∧
  ∀ k x, x ∈ Set.range (v k) ↔
    (∃ i, x = Φ k (u k i)) ∨ (∃ r, e r = ⟨k, x⟩) ∨ ∃ r, f r = ⟨k, x⟩

/-- The quadratic functions on the lines have no constant term. -/
theorem lineQuadratic_nil {m : ℕ} (deg : Fin m → ℤ) (q : Matrix (Fin m) (Fin m) ℝ) (c : ℂ)
    (W : GradedSpace.{0}) : lineQuadratic deg q c W [] = 0 := rfl

/-- The map `V₀ × B × lines → V × B` given by `Φ`, the identity and the vectors `e r`. -/
def fibreMap {B : GradedSpace.{0}} (Φ : ∀ g, V₀ g →ₗ[ℝ] V g) {m : ℕ} (e : Fin m → Σ g, V g) :
    GradedLinearMap (((GradedSpace.ofDegrees V₀).prod B).prod (lineSpace fun r => (e r).1))
      ((GradedSpace.ofDegrees V).prod B) 0 where
  toFun
    | Sum.inl (Sum.inl g) => toDegreePart (Sum.inl g) (add_zero _).symm (Φ g.down)
    | Sum.inl (Sum.inr i) => toDegreePart (Sum.inr i) (add_zero _).symm
        (LinearMap.id (R := ℝ) (M := B.space i))
    | Sum.inr r => toDegreePart (Sum.inl ⟨(e r).1⟩) (add_zero _).symm
        (LinearMap.toSpanSingleton ℝ (V (e r).1) (e r).2)

/-- The half-density `Ψ₀` on `V₀` with values in functions of parameters `B` is the **fibre BV
integral** of the half-density `Ψ` on `V` over the Lagrangian `L`, for the quadratic exponent `Q`.
Here `b` makes `V` odd symplectic, `Φ` embeds `V₀` as a symplectic subspace, `L` is a Lagrangian
subspace of the orthogonal of the image, and `Q` is a graded symmetric form of even degree.

The values lie in a Hausdorff topological field `K` of functions of Planck's constant `ħ`: the
complex numbers for a number `ħ`, or the formal Laurent series in `√ħ`, where the sum below is taken
coefficient by coefficient and is the asymptotic expansion of the integral for `ħ → 0`.

A basis `u` of `V₀` and a basis `e` of `L` are completed to a basis `v` of `V` by vectors `f`
orthogonal to the image with `b (e r, f s) = δ`.  Such `e`, `f` and `v` exist for each `u`, and for
all of them

* the matrix `q r s = Q (e r, e s)` is invertible;
* the restriction of `Ψ v` to `V₀ × B × L` is `exp (i Q / ħ) g` for a formal function `g`;
* on each list of parameters `Ψ₀ u` is the sum of the stationary phase series: the Gaussian integral
  of `exp (i Q / ħ)`, which is that for `ħ = 1` times `√ħ` to the superdimension of `L`, times the
  expectation value of `g` as a power series in `ħ`.

See more: cmr-perturbative-quantum-gauge p.15
See more: cmr-perturbative-quantum-gauge p.18
See more: cmr-perturbative-quantum-gauge p.20
Convention: the case of a linear fibre and a quadratic exponent, for `ħ > 0`, or a formal `ħ` with the asymptotic expansion as value, and formal functions, up to sign; half-densities on `B` are functions, on which alone `Ω` acts; `Ψ (Φ u, e, f)` is the density on `L` at `e` times that on `V₀` at `u`. -/
def IsBVPushforward {K : Type*} [Field K] [Algebra ℂ K] [TopologicalSpace K]
    [IsTopologicalDivisionRing K] [T2Space K] {B : GradedSpace.{0}}
    (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (Φ : ∀ g, V₀ g →ₗ[ℝ] V g) (L : ∀ g, Submodule ℝ (V g))
    (Q : ∀ g h, V g → V h → ℝ) (sqrtħ : K)
    (Ψ : GradedBasis V → List ((GradedSpace.ofDegrees V).prod B).Point → K)
    (Ψ₀ : GradedBasis V₀ → List ((GradedSpace.ofDegrees V₀).prod B).Point → K) : Prop :=
  sqrtħ ≠ 0 ∧ IsOddSymplectic b ∧ IsOddSymplectic (fun g h => (b g h).compl₁₂ (Φ g) (Φ h)) ∧
  IsLagrangianIn b L (orthogonal b fun k => LinearMap.range (Φ k)) ∧
  IsEvenForm Q ∧ IsHalfDensity Ψ ∧ (∀ v, Ψ v ∈ formalFunctions _ K) ∧
  (∀ u, ∃ (m : ℕ) (e f : Fin m → Σ g, V g) (v : GradedBasis V), IsFibreFrame b Φ L u e f v) ∧
  ∀ (u : GradedBasis V₀) (m : ℕ) (e f : Fin m → Σ g, V g) (v : GradedBasis V),
    IsFibreFrame b Φ L u e f v → ∃ q : GL (Fin m) ℝ,
      (∀ r s, q r s = Q (e r).1 (e s).1 (e r).2 (e s).2) ∧
      ∃ g ∈ formalFunctions (((GradedSpace.ofDegrees V₀).prod B).prod
          (lineSpace fun r => (e r).1)) K,
        (fibreMap Φ e).comap (Ψ v) = mul (exponential (fun l =>
          lineQuadratic (fun r => (e r).1) q Complex.I _ l • (sqrtħ ^ 2)⁻¹) (zero_smul ℂ _)) g ∧
        ∀ l, HasSum (fun k : ℕ => gaussianIntegral (fun r => (e r).1) q 1 •
          (sqrtħ ^ (2 * k + ∑ r, ((e r).1.negOnePow : ℤ)) *
            (expectationValue _ q _ g l).coeff k)) (Ψ₀ u l)

end BVBFV
