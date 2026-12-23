/-
The operators on a cylinder that orient the ends of holomorphic currents in a symplectisation,
and the canonical framing of the operator of an elliptic end.
-/
import Canon.FloerApplications.TaubesIsomorphism.NormalOperator
import Canon.InstantonFloer.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Operators of ends

In a positive frame `(ψ, J ψ)` of the contact planes along a cover of a closed Reeb orbit, written
on `ℝ/ℤ`, the linearised Cauchy-Riemann operator of the trivial cylinder is `∂ₛ + i ∂ₜ + S(t)`,
where `S = -i Φ' Φ⁻¹` for the linearised flow `Φ`.  The orientation of the end is that of the
determinant line of the operator whose potential is switched, as `s` decreases through zero, from
`S` to its complex linear part.  For an elliptic end this line has a canonical orientation: `S` is
deformed through nondegenerate potentials to a complex linear one and complex operators are
oriented by their complex structure.

## Main definitions

* `FarFloer.Taubes.asymptoticPotential`: the potential `S` of a cover.
* `FarFloer.Taubes.endOperator`: the switched operator.
* `FarFloer.Taubes.IsCanonicalFraming`: the canonical orientation of an elliptic end.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set SingularInstanton

noncomputable section

namespace FarFloer.Taubes

universe u

/-- A function on the cylinder `ℝ × ℝ/ℤ` with complex values, as a function of two reals. -/
abbrev CylinderField : Type := ℝ → ℝ → ℂ

/-- The complex linear part of a real linear map of the plane. -/
def complexPart (L : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ :=
  (1 / 2 : ℝ) • (L - mulI.comp (L.comp mulI))

/-- The Cauchy-Riemann operator `∂ₛ + i ∂ₜ + S` with the potential `S`. -/
def cylinderOperator (S : ℝ → ℝ → ℂ →L[ℝ] ℂ) (f : CylinderField) : CylinderField := fun s t =>
  deriv (fun s' => f s' t) s + Complex.I * deriv (f s) t + S s t (f s t)

/-- The potential that is `S` for `s ≥ 0` and `S₀` for `s ≤ -1`, with a fixed switch between. -/
def switchedPotential (S S₀ : ℝ → ℂ →L[ℝ] ℂ) (s t : ℝ) : ℂ →L[ℝ] ℂ :=
  (1 - Real.smoothTransition (-s)) • S t + Real.smoothTransition (-s) • S₀ t

/-- The functions on the cylinder on which the operators act: smooth, of period one in `t`,
decaying exponentially as `s` tends to plus infinity and growing less than every exponential as it
tends to minus infinity. -/
def cylinderFields : Set CylinderField :=
  {f | ContDiff ℝ ∞ (fun q : ℝ × ℝ => f q.1 q.2) ∧ (∀ s, Function.Periodic (f s) 1) ∧
    (∃ δ > 0, ∃ C : ℝ, ∀ s ≥ 0, ∀ t, ‖f s t‖ ≤ C * Real.exp (-δ * s)) ∧
    ∀ η > 0, ∃ C : ℝ, ∀ s ≤ 0, ∀ t, ‖f s t‖ ≤ C * Real.exp (-η * s)}

/-- The evaluations at a point of the cylinder followed by a linear form on the plane. -/
def cylinderForms : Set (CylinderField → ℝ) :=
  {l | ∃ (s t : ℝ) (w : ℂ →L[ℝ] ℝ), l = fun f => w (f s t)}

section Orbit

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
  (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)
  (ψ : (x : M) → TangentSpace (𝓡 3) x)

/-- The potential `S = -i Φ' Φ⁻¹` along the trajectory of `x` over the time `τ`, rescaled to the
unit interval: `Φ t` is the linearised flow `φ` at time `τ t` in the frame `(ψ, J ψ)`. -/
def asymptoticPotential (φ : ℝ → M → M) (x : M) (τ t : ℝ) : ℂ →L[ℝ] ℂ :=
  -(mulI.comp ((deriv (fun t' => EmbeddedContact.framedFlow α J ψ φ x (τ * t')) t).comp
    (EmbeddedContact.framedFlow α J ψ φ x (τ * t)).inverse))

/-- The operator of the end at the cover of period `τ` of the orbit through `x`: its potential is
`S` for `s ≥ 0` and the complex linear part of `S` for `s ≤ -1`, where `S = -i Φ' Φ⁻¹` for the
linearised flow `Φ` over the time `τ t` in the frame `(ψ, J ψ)`.

See more: Hutchings–Taubes, Gluing pseudoholomorphic curves along branched covered cylinders II, §9 ; standard
Convention: `∂/∂s + i ∂/∂t` plus a potential, `S = -i Φ' Φ⁻¹` for `s ≥ 0` and its complex linear part for `s ≤ -1`; `ψ` and `J ψ` frame the planes with area one; outside that domain, where `dα (ψ, J ψ) = 0` or `Φ` is not invertible, `S` is zero; the formula is given on all functions, and the orientations take it on `cylinderFields` (smooth, period one, decaying exponentially as `s → ∞`, growing less than every exponential as `s → -∞`), so that a degenerate complex part does no harm. -/
def endOperator (φ : ℝ → M → M) (x : M) (τ : ℝ) : CylinderField → CylinderField :=
  cylinderOperator (switchedPotential (asymptoticPotential α J ψ φ x τ)
    fun t => complexPart (asymptoticPotential α J ψ φ x τ t))

end Orbit

/-- The periodic potential `S` is nondegenerate: `i ξ' + S ξ = 0` has no periodic solution but
zero. -/
def IsNondegeneratePotential (S : ℝ → ℂ →L[ℝ] ℂ) : Prop :=
  ∀ ξ : ℝ → ℂ, Differentiable ℝ ξ → Function.Periodic ξ 1 →
    (∀ t, Complex.I * deriv ξ t + S t (ξ t) = 0) → ξ = 0

/-- The periodic potentials `P r`, `0 ≤ r ≤ 1`, deform `S` through nondegenerate ones to a complex
linear one: each is smooth, of period one, symmetric and nondegenerate, they depend continuously
on both variables, and the last commutes with `i`. -/
def IsEllipticDeformation (P : ℝ → ℝ → ℂ →L[ℝ] ℂ) (S : ℝ → ℂ →L[ℝ] ℂ) : Prop :=
  P 0 = S ∧ Continuous (fun q : ℝ × ℝ => P q.1 q.2) ∧
    (∀ r ∈ Icc (0 : ℝ) 1, ContDiff ℝ ∞ (P r) ∧ Function.Periodic (P r) 1 ∧
      (∀ t v w, ⟪P r t v, w⟫ = ⟪v, P r t w⟫) ∧ IsNondegeneratePotential (P r)) ∧
    ∀ t v, P 1 t (Complex.I * v) = Complex.I * P 1 t v

/-- Along the family `D` the border `b` is carried with the sign one to a complex framing of
`D 1`, for the complex structures `J` and `JT`. -/
def IsCarriedToComplex {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
    (D : ℝ → U → T) (J : U → U) (JT : T → T) (U0 : Set U) (T0 : Set T) (Q0 : Set (U → ℝ))
    (b : Border U T) : Prop :=
  ∃ c : Border U T, c.IsComplexFraming (D 1) J JT U0 T0 Q0 ∧ TransportSign D U0 T0 Q0 b c 1

/-- The border `b` is a *canonical framing* of the end operator with potential `S`: for some
deformation of `S` through nondegenerate potentials to a complex linear one, made only on the side
`s ≥ 0`, it is carried with the sign one to a complex framing of the complex linear operator at
the end of the deformation.  Only elliptic and negative hyperbolic covers have such deformations.

See more: Hutchings–Taubes, Gluing pseudoholomorphic curves along branched covered cylinders II, §9 ; standard
Convention: complex linear operators have the orientation of a complex border; the side `s ≤ -1` keeps the complex linear part of `S`, only the other side is deformed, through symmetric potentials. -/
def IsCanonicalFraming (S : ℝ → ℂ →L[ℝ] ℂ) (b : Border CylinderField CylinderField) : Prop :=
  ∃ P : ℝ → ℝ → ℂ →L[ℝ] ℂ, IsEllipticDeformation P S ∧
    IsCarriedToComplex
      (fun r => cylinderOperator (switchedPotential (P r) fun t => complexPart (S t)))
      (fun f s t => Complex.I * f s t) (fun f s t => Complex.I * f s t) cylinderFields
      cylinderFields cylinderForms b

end FarFloer.Taubes

end
