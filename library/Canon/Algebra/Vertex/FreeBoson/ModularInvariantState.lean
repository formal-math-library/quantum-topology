import Canon.Algebra.Vertex.FreeBoson.TwistedState

open Complex ConformalFieldTheory
open scoped Real

noncomputable section

namespace FreeBoson

variable {g : ℕ} {V V' X H : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [AddCommGroup H]

/-- A family `p ↦ |Σ; p⟩` of chiral states, normalised by (7.109), of the current
`J(t) = ∑ a_n t^{-n-1}` of a free boson, for a canonical homology basis `A_i`, `B_i`: every mode
`f_i` of `B_i` acts by `a[f_i]|Σ; p⟩ = (2πi)⁻¹ ∂/∂p_i |Σ; p⟩`. By (7.108) the coefficient is the
bracket `a[f_i] a[g_i] - a[g_i] a[f_i]` on the bras; for `A_i · B_i = 1` it is `(2πi)⁻¹`, and the
vacuum component of `|Σ; p⟩` is the Gaussian `exp(iπ p·τ·p)` of the period matrix `τ`. The overall
constant (`(det ∂̄₀)^{-1/2}` in (7.115)) is left free but nonzero.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.109), p. 143.
Catalogue: qt-def-final-modular-invariant-state-sigma-as-a-sum-over-left-right. -/
structure ChiralStateFamily (J : VertexOperator ℂ V) (c : BoundaryCoordinates X 1)
    (ι : H →+ H →+ ℤ) (loop : H → ℝ → X) (A B : Fin g → H) where
  /-- The cycles are a canonical homology basis. -/
  isSymplecticBasis : IsSymplecticBasis ι A B
  /-- `[a_m, a_n] = m δ_{m+n,0}` on the bras. -/
  ncoeff_comm : ∀ m n : ℤ, VertexOperator.ncoeff J m * VertexOperator.ncoeff J n -
    VertexOperator.ncoeff J n * VertexOperator.ncoeff J m = if m + n = 0 then (m : ℂ) • 1 else 0
  /-- The chiral state `|Σ; p⟩`. -/
  state : ∀ p, VertexOperator.chiralStates J c ι loop A p
  /-- It depends holomorphically on `p`. -/
  differentiable : ∀ v, Differentiable ℂ fun p => (state p : Module.Dual ℂ V) v
  /-- (7.109). -/
  smear_B : ∀ p i, ∀ F ∈ RiemannSurface.integralCycleModes c ι loop (B i), ∀ v,
    (state p : Module.Dual ℂ V) (VertexOperator.smear J F v) =
      (2 * π * I)⁻¹ * deriv (fun t => (state (Function.update p i t) : Module.Dual ℂ V) v) (p i)
  /-- Every member is nonzero: the overall constant of (7.115) is not `0`. -/
  state_ne_zero : ∀ p, (state p : Module.Dual ℂ V) ≠ 0

/-- A family `p̄ ↦ |Σ; p̄⟩` of antiholomorphic chiral states of `J̄`, normalised by the conjugate of
(7.109): every mode `f_i` of `B_i` acts by `ā[f̄_i]|Σ; p̄⟩ = -(2πi)⁻¹ ∂/∂p̄_i |Σ; p̄⟩`, with the
complex conjugate of the coefficient of `ChiralStateFamily`. The vacuum component is then the
Gaussian `exp(-iπ p̄·τ̄·p̄)`; the overall constant of (7.115) is left free but nonzero.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.109)-(7.110), p. 143.
Catalogue: qt-def-final-modular-invariant-state-sigma-as-a-sum-over-left-right. -/
structure AntichiralStateFamily (Jb : VertexOperator ℂ V') (c : BoundaryCoordinates X 1)
    (ι : H →+ H →+ ℤ) (loop : H → ℝ → X) (A B : Fin g → H) where
  /-- The cycles are a canonical homology basis. -/
  isSymplecticBasis : IsSymplecticBasis ι A B
  /-- `[ā_m, ā_n] = m δ_{m+n,0}` on the bras. -/
  ncoeff_comm : ∀ m n : ℤ, VertexOperator.ncoeff Jb m * VertexOperator.ncoeff Jb n -
    VertexOperator.ncoeff Jb n * VertexOperator.ncoeff Jb m = if m + n = 0 then (m : ℂ) • 1 else 0
  /-- The antiholomorphic chiral state `|Σ; p̄⟩`. -/
  state : ∀ p, VertexOperator.antichiralStates Jb c ι loop A p
  /-- It depends holomorphically on the variable `p̄`. -/
  differentiable : ∀ v, Differentiable ℂ fun p => (state p : Module.Dual ℂ V') v
  /-- The conjugate of (7.109). -/
  smear_B : ∀ p i, ∀ F ∈ RiemannSurface.integralCycleModes c ι loop (B i), ∀ v,
    (state p : Module.Dual ℂ V') (VertexOperator.smear Jb (F.map (starRingEnd ℂ)) v) =
      -(2 * π * I)⁻¹ * deriv (fun t => (state (Function.update p i t) : Module.Dual ℂ V') v) (p i)
  /-- Every member is nonzero: the overall constant of (7.115) is not `0`. -/
  state_ne_zero : ∀ p, (state p : Module.Dual ℂ V') ≠ 0

/-- The modular-invariant state `|Σ⟩ = Σ_{(p, p̄) ∈ Γ_R^g} |Σ; p⟩ ⊗ |Σ; p̄⟩` of the boson on a circle
of radius `R`, paired with a left bra `x` and a right bra `y`, for normalised families `s` of chiral
states of the current `J` and `sb` of antiholomorphic chiral states of `J̄`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, Eq. (7.110), p. 143.
Catalogue: qt-def-final-modular-invariant-state-sigma-as-a-sum-over-left-right. -/
def modularInvariantState {J : VertexOperator ℂ V} {Jb : VertexOperator ℂ V'}
    {c : BoundaryCoordinates X 1} {ι : H →+ H →+ ℤ} {loop : H → ℝ → X} {A B : Fin g → H} (R : ℝ)
    (s : ChiralStateFamily J c ι loop A B) (sb : AntichiralStateFamily Jb c ι loop A B)
    (x : V) (y : V') : ℂ :=
  ∑' p : Fin g → momentumLattice R,
    (s.state fun i => ((p i : ℝ × ℝ).1 : ℂ) : Module.Dual ℂ V) x *
      (sb.state fun i => ((p i : ℝ × ℝ).2 : ℂ) : Module.Dual ℂ V') y

end FreeBoson
