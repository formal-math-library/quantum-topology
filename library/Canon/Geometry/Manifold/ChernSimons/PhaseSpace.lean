import Canon.Geometry.Manifold.ChernSimons.Action
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Calculus.TangentCone.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

open Complex ContinuousLinearMap Set
open scoped Real Matrix MatrixGroups

noncomputable section

namespace ChernSimons

variable {Γ : Type*} [Group Γ]

/-- The peripheral eigenvalue pairs `(l, m)` of `ρ` for the basis `(γ_l, γ_m)`: `ρ(γ_l)` and
`ρ(γ_m)` have a common eigenvector `v ≠ 0` with eigenvalues `l` and `m`, i.e. after conjugation
`ρ(γ_l) = (l, *; 0, 1/l)` and `ρ(γ_m) = (m, *; 0, 1/m)`.
See more: gukov-a-polynomial, §2.2, eq. (2.10).
Catalogue: qt-def-eigenvalue-coordinates-on-the-character-variety-of-the-perip. -/
def peripheralEigenvalues (γl γm : Γ) (ρ : Γ →* SL(2, ℂ)) : Set (ℂˣ × ℂˣ) :=
  {p | ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ρ γl • v = (p.1 : ℂ) • v ∧ ρ γm • v = (p.2 : ℂ) • v}

/-- The log-holonomy coordinates: `(u, v) ∈ ℂ²` is sent to `(l, m) = (exp u, exp v) ∈ ℂ* × ℂ*`;
`u, v` are local coordinates on `P`, defined modulo `2πi`.
See more: gukov-a-polynomial, eq. (3.4).
Catalogue: qt-not-logarithmic-holonomy-coordinates-u-v. -/
def holonomyOfLog (w : ℂ × ℂ) : ℂˣ × ℂˣ :=
  (Units.mk0 (exp w.1) (exp_ne_zero _), Units.mk0 (exp w.2) (exp_ne_zero _))

/-- The Poisson bracket on functions of `(u, v)` induced by Chern–Simons theory at level `k` with
`t = k + σ`, `t̄ = k − σ` (`σ = i s`): `{u, v} = 4π/t`, `{ū, v̄} = 4π/t̄`, `{u, v̄} = {ū, v} = 0`,
i.e.
`{f, g} = (4π/t)(∂ᵤf ∂ᵥg − ∂ᵥf ∂ᵤg) + (4π/t̄)(∂ᵤ̄f ∂ᵥ̄g − ∂ᵥ̄f ∂ᵤ̄g)` with Wirtinger derivatives.
The derivatives are formed from Mathlib's `fderiv ℝ`, which is `0` at a point where the function
is not real-differentiable: for such `f` or `g` the bracket at `w` is formed with that value, and
no differentiability is asked in the type.
The page inverts the matrix of these brackets to write its 2-form, `ω = ω_{ij} dx^i ∧ dx^j`
(p. 21), the sum being over all `i, j`. With the library's wedge (see `omegaK`) the library's
`omega` has `ω(eᵢ, eⱼ) = 2 ω_{ij}`: `omega` is twice the inverse of this bracket, not the
inverse.
See more: gukov-a-polynomial, §3.1, eqs. (3.2)-(3.6).
Catalogue: qt-con-poisson-structure-on-the-classical-phase-space-p-from-chern. -/
def poissonBracket (k : ℤ) (s : ℂ) (f g : ℂ × ℂ → ℂ) (w : ℂ × ℂ) : ℂ :=
  let D (h : ℂ × ℂ → ℂ) (z : ℂ × ℂ) : ℂ := fderiv ℝ h w z
  let du h := (D h (1, 0) - I * D h (I, 0)) / 2
  let dub h := (D h (1, 0) + I * D h (I, 0)) / 2
  let dv h := (D h (0, 1) - I * D h (0, I)) / 2
  let dvb h := (D h (0, 1) + I * D h (0, I)) / 2
  4 * π / (k + sigma s) * (du f * dv g - dv f * du g) +
    4 * π / (k - sigma s) * (dub f * dvb g - dvb f * dub g)

/-- `ω_k = dRe(v) ∧ dRe(u) + dIm(u) ∧ dIm(v)` on `ℂ²` with coordinates `(u, v)`, where
`(α ∧ β)(ξ, η) = α ξ β η − α η β ξ`.
See more: gukov-a-polynomial, §3.1, eqs. (3.7)-(3.10).
Catalogue: qt-con-the-complex-2-form-omega-on-p-and-its-decomposition-into-ome. -/
def omegaK : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((reCLM ∘L snd ℝ ℂ ℂ).smulRight (.ofSubsingleton ℝ _ ℝ 0 (reCLM ∘L fst ℝ ℂ ℂ)) +
      (imCLM ∘L fst ℝ ℂ ℂ).smulRight (.ofSubsingleton ℝ _ ℝ 0 (imCLM ∘L snd ℝ ℂ ℂ)))

/-- `ω_σ = −dRe(u) ∧ dIm(v) + dRe(v) ∧ dIm(u)` on `ℂ²` with coordinates `(u, v)`.
See more: gukov-a-polynomial, §3.1, eqs. (3.7)-(3.10).
Catalogue: qt-con-the-complex-2-form-omega-on-p-and-its-decomposition-into-ome. -/
def omegaSigma : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    (-(reCLM ∘L fst ℝ ℂ ℂ).smulRight (.ofSubsingleton ℝ _ ℝ 0 (imCLM ∘L snd ℝ ℂ ℂ)) +
      (reCLM ∘L snd ℝ ℂ ℂ).smulRight (.ofSubsingleton ℝ _ ℝ 0 (imCLM ∘L fst ℝ ℂ ℂ)))

/-- The complex 2-form `ω = (k/π) ω_k + i (σ/π) ω_σ` in the coordinates `(u, v)`, `σ = i s`.
The page obtains it by inverting the matrix of Poisson brackets of the coordinates (p. 21).
The sum is over all `i, j`, so each pair
of the coordinates `(Re u, Im u, Re v, Im v)` is counted twice, and `ω_{ij}` is the inverse of
the matrix of brackets. With the library's wedge, `(α ∧ β)(ξ, η) = α ξ β η − α η β ξ` (see
`omegaK`), `ω(eᵢ, eⱼ) = 2 ω_{ij}`: `omega` is twice the inverse of `poissonBracket`, not the
inverse. With the same wedge and `d(f dg) = df ∧ dg`, the page's canonical 1-form
`θ = (k/π) θ_k + i (σ/π) θ_σ` (eqs. (3.26)-(3.28), p. 26) has `dθ = ω` exactly.
See more: gukov-a-polynomial, §3.1, eqs. (3.7)-(3.10).
Catalogue: qt-con-the-complex-2-form-omega-on-p-and-its-decomposition-into-ome. -/
def omega (k : ℤ) (s : ℂ) : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℂ :=
  ((k / π : ℂ)) • ofRealCLM.compContinuousAlternatingMap omegaK +
    (I * sigma s / π) • ofRealCLM.compContinuousAlternatingMap omegaSigma

/-- `ω` as a 2-form on `P = ℂ* × ℂ* ⊆ ℂ²` in the coordinates `(l, m)`: the pullback of `omega`
along `du = dl/l`, `dv = dm/m` (junk `0` off `P`).
Because of that value, at a point with `l = 0` or `m = 0` the isotropy clause of
`Symplectic.IsLagrangian (omegaOnP k s)` holds for every subspace: of a set that meets `l = 0`
or `m = 0` the predicate is decided there by the junk value, not by `ω`. A set is to be cut down
to `P` (`l ≠ 0`, `m ≠ 0`) before the predicate is asked of it.
See more: gukov-a-polynomial, §3.1, eqs. (3.7)-(3.10).
Catalogue: qt-con-the-complex-2-form-omega-on-p-and-its-decomposition-into-ome. -/
def omegaOnP (k : ℤ) (s : ℂ) (p : ℂ × ℂ) : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℂ :=
  (omega k s).compContinuousLinearMap ((p.1⁻¹ • ContinuousLinearMap.id ℝ ℂ).prodMap
    (p.2⁻¹ • ContinuousLinearMap.id ℝ ℂ))

end ChernSimons

namespace Symplectic

/-- The Liouville (canonical, tautological) 1-form `θ = Σᵢ pᵢ dqᵢ` on `T*ℝⁿ = ℝⁿ × ℝⁿ` with
points `(q, p)`: `θ_{(q,p)}(δq, δp) = Σᵢ pᵢ δqᵢ`.
See more: gukov-a-polynomial, eq. (3.16).
Catalogue: qt-def-liouville-form. -/
def liouvilleForm (n : ℕ) (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    ((Fin n → ℝ) × (Fin n → ℝ)) [⋀^Fin 1]→L[ℝ] ℝ :=
  .ofSubsingleton ℝ _ ℝ 0 (∑ i, x.2 i • (proj i ∘L fst ℝ (Fin n → ℝ) (Fin n → ℝ)))

/-- `L ⊆ E` is Lagrangian for the 2-form field `ω`: `L` is an embedded `C¹` submanifold (near
each `x ∈ L`, `L ∩ U` is the homeomorphic image of an open `V ⊆ ℝᵈ` under a `C¹` map `φ` with
injective derivative), and at every `x ∈ L` its tangent space, the span of the tangent cone, has
half the dimension of `E` and `ω_x` vanishes on it, `ω|_L = 0`.

Gukov (p. 22) defines a Lagrangian as a middle-dimensional subvariety on which `ω` restricts
to zero. The page's defining words are "middle dimensional subvariety",
and it does not say what the restriction of `ω` to `L` means at a singular point of `L`. This
predicate reads those words as a submanifold: it asks an embedded `C¹` submanifold at EVERY
point of `L`. A set that is not one near some point of it is therefore not Lagrangian here,
whatever its tangent cones; in particular a curve with a singular point, a point near which it
is not an embedded `C¹` submanifold (a node, where two branches cross), is not Lagrangian in
this sense. On such sets the predicate is narrower than the page's use of its term: the page
applies it to the whole zero locus of the A-polynomial, with no word on singular points. In
this library that statement is made on the regular part of the curve only,
the points of the zero locus at which the derivative of the defining function is not zero.
Here `E` is a finite-dimensional real vector space and `ω` any field of 2-forms on it (neither
closed nor non-degenerate is asked); the page's `ω` is the symplectic form of its phase space.
See more: gukov-a-polynomial, eq. (3.11), prose.
Catalogue: qt-def-lagrangian-submanifold. -/
def IsLagrangian {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ω : E → E [⋀^Fin 2]→L[ℝ] F) (L : Set E) : Prop :=
  ∀ x ∈ L, (∃ (d : ℕ) (φ : (Fin d → ℝ) → E) (V : Set (Fin d → ℝ)) (U : Set E), IsOpen V ∧
      IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ 1 φ V ∧ (∀ y ∈ V, Function.Injective (fderiv ℝ φ y)) ∧
      φ '' V = L ∩ U ∧ Topology.IsEmbedding (V.domRestrict φ)) ∧
    2 * Module.finrank ℝ (Submodule.span ℝ (tangentConeAt ℝ L x)) = Module.finrank ℝ E ∧
    ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ L x), ∀ w ∈ Submodule.span ℝ (tangentConeAt ℝ L x),
      ω x ![v, w] = 0

end Symplectic
