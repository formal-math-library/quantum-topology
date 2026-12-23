/-
The resolved conifold in coordinates, its Kähler forms and the conifold transition.
-/
import Canon.Geometry.Conifold.CotangentSphere
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The resolved conifold and the conifold transition

A point of `ℂP¹` is recorded by the unit vector `n` of `ℝ³` for which the line is the eigenline
of eigenvalue one of the Pauli matrix `n₀σ₁ + n₁σ₂ + n₂σ₃`, and a point of the resolved conifold
over it by a `2 × 2` complex matrix with both columns in that line.  The cone is the locus
`det W = 0`, which is the quadric `z₀² + z₁² + z₂² + z₃² = 0` in the coordinates with
`W = [[z₀ + i z₁, z₂ + i z₃], [-z₂ + i z₃, z₀ - i z₁]]`.

## Main definitions

* `ConifoldTransition.resolvedConifold`, `ConifoldTransition.zeroSection`: the resolved conifold
  and its zero section.
* `ConifoldTransition.complexStructure`, `ConifoldTransition.holomorphicVolume`: the complex
  structure and the holomorphic volume form.
* `ConifoldTransition.IsKahlerForm`, `ConifoldTransition.zeroSectionArea`: Kähler forms and the
  area of the zero section.
* `ConifoldTransition.conifoldMap`: the transition `T^*S³ ∖ S³ → X ∖ P`.
* `ConifoldTransition.conifoldDiscrepancy`: the closed two-form `Ψ^*η - ω₀`.
* `ConifoldTransition.IsAsymptoticToConeForm`: forms asymptotic to that of the cone.
-/

open scoped RealInnerProductSpace ContDiff Matrix
open Real

noncomputable section

namespace ConifoldTransition

/-- Half of one plus the Pauli matrix of `n`: for a unit `n` the orthogonal projection of `ℂ²` on
the line that `n` stands for. -/
def lineProjection (n : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℂ)⁻¹ • !![1 + (n 2 : ℂ), (n 0 : ℂ) - (n 1 : ℂ) * Complex.I;
    (n 0 : ℂ) + (n 1 : ℂ) * Complex.I, 1 - (n 2 : ℂ)]

/-- The derivative of `lineProjection` in the direction `u`, half the Pauli matrix of `u`. -/
def lineProjectionDeriv (u : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℂ)⁻¹ • !![(u 2 : ℂ), (u 0 : ℂ) - (u 1 : ℂ) * Complex.I;
    (u 0 : ℂ) + (u 1 : ℂ) * Complex.I, -(u 2 : ℂ)]

/-- The resolved conifold `X`, the total space of `O(-1) ⊕ O(-1)` over `ℂP¹`: the pairs of a
line in `ℂ²`, given by a unit vector `n` of `ℝ³`, and two vectors in it, the two columns of the
matrix `W`.

See more: ekholm-shende-skeins-branes p.4
See more: ekholm-shende-skeins-branes p.44
Convention: `ℂP¹` is the unit sphere of `ℝ³`, `n` standing for the image of the projection `(1 + n·σ)/2` for the Pauli matrices `σ`; the two vectors are the columns of `W`. -/
def resolvedConifold : Set ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :=
  {x | x.1 ⬝ᵥ x.1 = 1 ∧ lineProjection x.1 * Matrix.of x.2 = Matrix.of x.2}

/-- The zero section `P ≅ ℂP¹` of the resolved conifold.

See more: ekholm-shende-skeins-branes p.44 -/
def zeroSection : Set ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :=
  {x | x ∈ resolvedConifold ∧ x.2 = 0}

/-- The tangent space of the resolved conifold `X` at its point `x = (n, W)`: the pairs `(u, V)` on
which the derivatives of the equations `n · n = 1` and `P W = W` of `X` vanish, `P` the projection
of `n`.

See more: standard textbooks
Convention: at a pair outside the resolved conifold there are no tangent vectors: the set is empty there. -/
def resolvedConifoldTangent (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    Set ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :=
  {v | x ∈ resolvedConifold ∧ x.1 ⬝ᵥ v.1 = 0 ∧ lineProjectionDeriv v.1 * Matrix.of x.2 +
    lineProjection x.1 * Matrix.of v.2 = Matrix.of v.2}

/-- The complex structure of the resolved conifold on tangent vectors: a quarter turn of the
sphere about `n`, and multiplication by `i` on the matrix.

See more: standard textbooks
Convention: the sphere is oriented by the outward normal, so that the turn is `u ↦ n × u`; with this orientation the line of `n` depends holomorphically on `n`. -/
def complexStructure (x v : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
  (x.1 ⨯₃ v.1, Complex.I • v.2)

/-- The holomorphic volume form `Ω` of the resolved conifold.  In the chart in which the line is
spanned by `(1, u)` and the two vectors are `s (1, u)` and `t (1, u)` it is `du ∧ ds ∧ dt`; in
coordinate-free terms it is the alternating sum over the orderings `(v, v', v'')` of the three
vectors of `(P a)ᵀ ε (dP v) (P b)`, where `a` is the first column of `dW v'`, `b` the second
column of `dW v''` and `ε = [[0, 1], [-1, 0]]`.

See more: ekholm-shende-skeins-branes p.13
Convention: a holomorphic volume form is fixed only up to a non-vanishing holomorphic function; the one whose value on `du, ds, dt` is one is taken. -/
def holomorphicVolume (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ))
    (v : Fin 3 → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) : ℂ :=
  ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    (((lineProjection x.1) *ᵥ fun i => (v (σ 1)).2 i 0) ⬝ᵥ
      ((!![0, 1; -1, 0] * lineProjectionDeriv (v (σ 0)).1) *ᵥ
        ((lineProjection x.1) *ᵥ fun i => (v (σ 2)).2 i 1)))

/-- A Kähler form on the resolved conifold, given as the restriction of a smooth two-form `η` of
the ambient space: on tangent vectors it is closed, invariant under the complex structure and
positive.

See more: standard textbooks
Convention: forms are restrictions of smooth forms of the ambient vector space, as all smooth forms of a closed submanifold are; positive means `η(v, J v) > 0`. -/
def IsKahlerForm (η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  ContDiff ℝ ∞ η ∧ ∀ x ∈ resolvedConifold,
    (∀ u ∈ resolvedConifoldTangent x, ∀ v ∈ resolvedConifoldTangent x,
      ∀ w ∈ resolvedConifoldTangent x, extDeriv η x ![u, v, w] = 0) ∧
    (∀ u ∈ resolvedConifoldTangent x, ∀ v ∈ resolvedConifoldTangent x,
      η x ![complexStructure x u, complexStructure x v] = η x ![u, v]) ∧
    ∀ v ∈ resolvedConifoldTangent x, v ≠ 0 → 0 < η x ![v, complexStructure x v]

/-- The point of the unit sphere with polar angle `θ` and azimuth `φ`. -/
def sphericalPoint (θ φ : ℝ) : Fin 3 → ℝ :=
  ![sin θ * cos φ, sin θ * sin φ, cos θ]

/-- The integral of a two-form over the surface parametrised by `g` on `[0, π] × [0, 2π]`. -/
def sphereIntegral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (η : V → V [⋀^Fin 2]→L[ℝ] ℝ) (g : ℝ → ℝ → V) : ℝ :=
  ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
    η (g θ φ) ![deriv (fun t => g t φ) θ, deriv (fun t => g θ t) φ]

/-- The area of the zero section for a two-form `η`: its integral over `P`.

See more: ekholm-shende-skeins-branes p.4
Convention: `P` has its complex orientation, that of polar angle and azimuth in this order. -/
def zeroSectionArea (η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ) : ℝ :=
  sphereIntegral η fun θ φ => (sphericalPoint θ φ, 0)

/-- The period of a two-form of `T^*S³ ∖ S³` on the generator of the second homology of the
cosphere bundle: its integral over the fibre sphere at `(1, 0, 0, 0)`, that is over the unit
covectors there.  The covector `(0, n₂, n₁, n₀)` is the one that the conifold transition sends
over the point `n` of the zero section.

See more: ekholm-shende-skeins-branes p.15
Convention: the fibre sphere is oriented so that the conifold transition carries it with degree one to the zero section; for a form that is not closed the value is that on this sphere. -/
def fibreSpherePeriod
    (β : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
      (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) [⋀^Fin 2]→L[ℝ] ℝ) : ℝ :=
  sphereIntegral β fun θ φ => (EuclideanSpace.single 0 1,
    !₂[0, sphericalPoint θ φ 2, sphericalPoint θ φ 1, sphericalPoint θ φ 0])

/-- The map that normalises `q` and makes `p` orthogonal to it: a retraction onto `T^*S³` from
the pairs with `q ≠ 0`. -/
def cotangentRetraction (a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  (‖a.1‖⁻¹ • a.1, a.2 - (⟪a.1, a.2⟫ / ‖a.1‖ ^ 2) • a.1)

/-- The point `z = x + i y` of the quadric cone, `x = √|p| q` and `y = -p / √|p|`, of the covector
`(q, p)`. -/
def conePoint (a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (k : Fin 4) : ℂ :=
  (√‖a.2‖ * a.1 k : ℝ) - ((a.2 k / √‖a.2‖ : ℝ) : ℂ) * Complex.I

/-- The point `z` of `ℂ⁴` with `W = [[z₀ + i z₁, z₂ + i z₃], [-z₂ + i z₃, z₀ - i z₁]]`.  On the
resolved conifold this is the collapse onto the cone `∑ zᵢ² = 0`. -/
def quadricPoint (W : Fin 2 → Fin 2 → ℂ) : Fin 4 → ℂ :=
  ![(W 0 0 + W 1 1) / 2, -(Complex.I * (W 0 0 - W 1 1)) / 2, (W 0 1 - W 1 0) / 2,
    -(Complex.I * (W 0 1 + W 1 0)) / 2]

open scoped Classical in
/-- The conifold transition `Ψ : T^*S³ ∖ S³ → X ∖ P`.  The covector `(q, p)` gives the point
`z = √|p| q - i p / √|p|` of the cone `X₀ = {∑ zᵢ² = 0}`, and `Ψ (q, p)` is the point of the
resolved conifold off its zero section that the collapse `(n, W) ↦ z` of `X` onto `X₀` sends
there; the collapse is injective off the zero section.  `Ψ` pulls back `∑ dxᵢ ∧ dyᵢ` to `ω₀`.

See more: ekholm-shende-skeins-branes p.44
See more: ekholm-shende-skeins-branes p.15
See more: ekholm-shende-skeins-branes p.4
Convention: the cone is identified with `det W = 0` by `W = [[z₀ + i z₁, z₂ + i z₃], [-z₂ + i z₃, z₀ - i z₁]]`, so `|p| = ∑ |zᵢ|² / 2`; pairs off `T^*S³` are first retracted to it by normalising `q` and making `p` orthogonal to it, and where this gives no non-zero covector the value is `(0, 0)`, outside `X`. -/
def conifoldMap (a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
  if cotangentRetraction a ∈ cotangentSphere ∧ (cotangentRetraction a).2 ≠ 0 then
    Function.invFunOn (fun x => quadricPoint x.2) (resolvedConifold \ zeroSection)
      (conePoint (cotangentRetraction a))
  else (0, 0)

/-- The radial flow of the resolved conifold, `(n, W) ↦ (n, e^{s/2} W)`, which the conifold
transition matches with the Liouville flow.

See more: ekholm-shende-skeins-branes p.44
Convention: the exponent is `s / 2` as `|p|` is half of `∑ |zᵢ|²`. -/
def conifoldFlow (s : ℝ) (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
  (x.1, Real.exp (s / 2) • x.2)

/-- The pullback of a two-form by a map. -/
def pullbackTwoForm {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] (f : V → V')
    (η : V' → V' [⋀^Fin 2]→L[ℝ] ℝ) (a : V) : V [⋀^Fin 2]→L[ℝ] ℝ :=
  (η (f a)).compContinuousLinearMap (fderiv ℝ f a)

/-- The two-form `β = Ψ^*η - ω₀` of `T^*S³ ∖ S³`, for a form `η` on the resolved conifold; it is
closed when `η` is a Kähler form of the resolved conifold.  It is extended to
the pairs `(q, p)` with `q ≠ 0` and `p` not parallel to `q` by the retraction
that normalises `q` and makes `p` orthogonal to it.

See more: ekholm-shende-skeins-branes p.44
Convention: as a form on an open set of `ℝ⁴ × ℝ⁴` it is the pullback by the retraction, which changes nothing on tangent vectors of `T^*S³`; where the retraction is undefined or reaches `p = 0` the value has no meaning. -/
def conifoldDiscrepancy (η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ)
    (a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) [⋀^Fin 2]→L[ℝ] ℝ :=
  pullbackTwoForm (fun b => conifoldMap (cotangentRetraction b)) η a -
    pullbackTwoForm cotangentRetraction canonicalForm a

/-- The form `η` is asymptotic at infinity to the Kähler cone form `∑ dxᵢ ∧ dyᵢ` of the singular
quadric: its discrepancy `β = Ψ^*η - ω₀`, moved by the Liouville flow from level `e^s` to the
unit cosphere bundle, is small there in every derivative compared with the factor `e^s` of `ω₀`,
by some exponential rate.

See more: ekholm-shende-skeins-branes p.44
Convention: asymptotic is read with all derivatives and with some exponential rate `ε > 0` in the symplectisation coordinate; the source's form `d(e^t pdq) + η`, `η` independent of `t`, has `ε = 1`. -/
def IsAsymptoticToConeForm (η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  ∃ ε > 0, ∀ k : ℕ, ∃ C : ℝ, ∀ s, 0 ≤ s → ∀ a ∈ cotangentSphere, ‖a.2‖ = 1 →
    ‖iteratedFDeriv ℝ k (pullbackTwoForm (liouvilleFlow s) (conifoldDiscrepancy η)) a‖ ≤
      C * Real.exp ((1 - ε) * s)

end ConifoldTransition
