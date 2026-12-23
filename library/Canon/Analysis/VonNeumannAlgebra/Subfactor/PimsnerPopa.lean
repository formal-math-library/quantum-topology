import Canon.Analysis.VonNeumannAlgebra.Factor
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Basis.Defs


universe u v w

open scoped InnerProductSpace ComplexOrder

namespace VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure IsTraceVector (M : VonNeumannAlgebra H) (Ω : H) : Prop where
  norm_eq_one : ‖Ω‖ = 1
  inner_mul_comm : ∀ x ∈ M, ∀ y ∈ M, ⟪Ω, (x * y) Ω⟫_ℂ = ⟪Ω, (y * x) Ω⟫_ℂ
  eq_zero_of_apply_eq_zero : ∀ x ∈ M, x Ω = 0 → x = 0

structure JonesTower (N M : VonNeumannAlgebra H) where
  alg : ℕ → VonNeumannAlgebra H
  jonesProj : ℕ → H →L[ℂ] H
  traceVec : H
  alg_zero : alg 0 = N
  alg_one : alg 1 = M
  le : N ≤ M
  isTypeIIOne_alg : ∀ k, (alg k).IsTypeIIOne
  isTraceVector : ∀ k, (alg k).IsTraceVector traceVec
  isStarProjection_jonesProj : ∀ k, IsStarProjection (jonesProj k)
  jonesProj_ne_zero : ∀ k, jonesProj k ≠ 0
  jonesProj_comm : ∀ k, ∀ x ∈ alg k, x * jonesProj k = jonesProj k * x
  jonesProj_mul_jonesProj : ∀ k, ∀ x ∈ alg (k + 1), ∃ y ∈ alg k,
    y traceVec = (Submodule.span ℂ ((fun z : H →L[ℂ] H => z traceVec) '' (alg k : Set _))
      ).topologicalClosure.starProjection (x traceVec) ∧
    jonesProj k * x * jonesProj k = y * jonesProj k
  coe_alg_add_two : ∀ k, (alg (k + 2) : Set (H →L[ℂ] H)) =
    Set.centralizer (Set.centralizer (insert (jonesProj k) (alg (k + 1) : Set (H →L[ℂ] H))))

namespace JonesTower

variable {N M : VonNeumannAlgebra H}

open Classical in
noncomputable def condExpN (T : JonesTower N M) (x : H →L[ℂ] H) : H →L[ℂ] H :=
  if hx : x ∈ T.alg 1 then Classical.choose (T.jonesProj_mul_jonesProj 0 x hx) else 0

end JonesTower

end VonNeumannAlgebra

structure FusionAlgebra (I : Type v) (A : Type w) [Ring A] where
  basis : Module.Basis I ℤ A
  unit : I
  basis_unit : basis unit = 1
  dual : I → I
  dual_dual : ∀ i, dual (dual i) = i
  coeff_nonneg : ∀ i j k, 0 ≤ basis.repr (basis i * basis j) k
  coeff_unit_dual : ∀ i, basis.repr (basis i * basis (dual i)) unit = 1
  coeff_unit_of_ne : ∀ i j, j ≠ dual i → basis.repr (basis i * basis j) unit = 0
  coeff_frobenius : ∀ i j k,
    basis.repr (basis i * basis j) k = basis.repr (basis (dual i) * basis k) j
  coeff_dual : ∀ i j k,
    basis.repr (basis i * basis j) k = basis.repr (basis (dual j) * basis (dual i)) (dual k)
