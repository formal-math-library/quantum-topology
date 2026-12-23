/-
Ribbon weak quasi-Hopf algebras and the quantum dimension of their representations.
-/
import Canon.Hopf.QuasiRibbon
import Canon.Lemmas.Hopf.TensorSwap
import Canon.RingTheory.HopfAlgebra.QuasiHopf.Reassociator
import Mathlib.LinearAlgebra.Trace

/-!
# Quantum dimension in the quasi-Hopf case

In a ribbon Hopf algebra with Drinfel'd element `u` and ribbon element `v` the quantum
dimension of a finite-dimensional representation `τ` is the trace of `τ(u⁻¹ v)`, which equals
the trace of `τ(S(u) v⁻¹)`. In a ribbon weak quasi-Hopf algebra the coproduct is coassociative
only up to an associator `φ`, which has a quasi-inverse `ϕ`, the antipode comes with two
elements `α`, `β`, the Drinfel'd element `u` involves `ϕ`, and the quantum dimension becomes the
trace of `τ(S(β u) v⁻¹ α)`.

## Main definitions

* `Hopf.RibbonWeakQuasiHopf k H`: the structures of a ribbon weak quasi-Hopf algebra on the
  algebra `H`.
* `Hopf.quasiQuantumDim G τ`: the number `Tr τ(S(β u) v⁻¹ α)`.

Triple tensors are bracketed to the left, `(H ⊗ H) ⊗ H`.
-/

open TensorProduct

namespace Hopf

universe u v w

/-- A ribbon weak quasi-Hopf algebra structure on an algebra `H` with unit `e` over a field
`k`. It consists of

* a coproduct `Δ : H → H ⊗ H`, linear and multiplicative, with `Δ(e) ≠ e ⊗ e` allowed, a counit
  `ε : H → k`, an associator `φ` in `H ⊗ H ⊗ H` and a quasi-inverse `ϕ` of it, such that `φ` is
  a re-associator for `(H, Δ, ε)` with quasi-inverse `ϕ` — in particular
  `φ (Δ ⊗ id)Δ(ξ) = (id ⊗ Δ)Δ(ξ) φ`, `φ ϕ = (id ⊗ Δ)Δ(e)`, `ϕ φ = (Δ ⊗ id)Δ(e)` and
  `φ ϕ φ = φ` and the pentagon
  `(id ⊗ id ⊗ Δ)(φ) (Δ ⊗ id ⊗ id)(φ) = (e ⊗ φ) (id ⊗ Δ ⊗ id)(φ) (φ ⊗ e)` — and `ϕ φ ϕ = ϕ`;
* an antipode `(S, α, β)`: a bijective linear map `S : H → H` with `S(a b) = S(b) S(a)` and
  elements `α`, `β` of `H` with `∑ S(ξ¹) α ξ² = ε(ξ) α` and `∑ ξ¹ β S(ξ²) = ε(ξ) β` for all
  `ξ`, where `Δ(ξ) = ∑ ξ¹ ⊗ ξ²`, with `∑ φ¹ β S(φ²) α φ³ = e` and
  `∑ S(ϕ¹) α ϕ² β S(ϕ³) = e`;
* a universal R-element `R` in `H ⊗ H` with a quasi-inverse `R⁻¹`: `R R⁻¹ = Δ'(e)`,
  `R⁻¹ R = Δ(e)` and `Δ'(ξ) R = R Δ(ξ)` for all `ξ`, where `Δ'` is `Δ` followed by the flip,
  `(Δ ⊗ id)(R) = φ₃₁₂ R₁₃ ϕ₁₃₂ R₂₃ φ` and `(id ⊗ Δ)(R) = ϕ₂₃₁ R₁₃ φ₂₁₃ R₁₂ ϕ`;
* a ribbon element `v`: an invertible element in the centre of `H` with `v² = u S(u)`,
  `S(v) = v`, `ε(v) = 1` and `Δ(v) = R⁻¹ (R⁻¹)' (v ⊗ v)`, where
  `u = ∑ S(ϕ² β S(ϕ³)) S(r²) α r¹ ϕ¹` is the Drinfel'd element, `R = ∑ r¹ ⊗ r²`, and `(R⁻¹)'`
  is the flip of `R⁻¹`.

Here `φ₃₁₂` has the first factor of `φ` in the third place, the second in the first place and
the third in the second place, and likewise for the other indices.

Convention: no `*`-operation is part of the structure, so the law `v* = v⁻¹` of the source's Hopf-`*`-algebras is absent; the quasi-inverse of the associator is normalised by `ϕ φ ϕ = ϕ`; `(R'R)⁻¹` in `Δ(v)` is read as `R⁻¹ (R⁻¹)'`.

See more: alekseev-grosse-schomerus-i p.38
See more: alekseev-grosse-schomerus-i p.36
See more: alekseev-grosse-schomerus-i p.37 -/
structure RibbonWeakQuasiHopf (k : Type u) (H : Type v) [Field k] [Ring H] [Algebra k H] where
  /-- The coproduct `Δ`, multiplicative and not necessarily unital. -/
  comul : H →ₙₐ[k] H ⊗[k] H
  /-- The counit `ε`. -/
  counit : H →ₐ[k] k
  /-- The associator `φ`. -/
  assoc : (H ⊗[k] H) ⊗[k] H
  /-- The quasi-inverse `ϕ` of the associator. -/
  assocInv : (H ⊗[k] H) ⊗[k] H
  /-- The antipode `S`. -/
  antipode : H →ₗ[k] H
  /-- The element `α` of the antipode. -/
  alpha : H
  /-- The element `β` of the antipode. -/
  beta : H
  /-- The universal R-element `R`. -/
  rMatrix : H ⊗[k] H
  /-- The quasi-inverse `R⁻¹` of the universal R-element. -/
  rMatrixInv : H ⊗[k] H
  /-- The ribbon element `v`. -/
  ribbon : Hˣ
  /-- `φ` is a re-associator for `(H, Δ, ε)` with quasi-inverse `ϕ`. -/
  isReassociator : comul.IsReassociator counit (TensorProduct.assoc k H H H assoc)
    (TensorProduct.assoc k H H H assocInv)
  /-- `ϕ φ ϕ = ϕ`. -/
  assocInv_mul_assoc_mul : assocInv * assoc * assocInv = assocInv
  /-- `S` is bijective. -/
  antipode_bijective : Function.Bijective antipode
  /-- `S` reverses products. -/
  antipode_mul : ∀ a b : H, antipode (a * b) = antipode b * antipode a
  /-- `∑ S(ξ¹) α ξ² = ε(ξ) α`. -/
  antipode_alpha : ∀ ξ : H, mulInsertTwo antipode alpha LinearMap.id (comul ξ) = counit ξ • alpha
  /-- `∑ ξ¹ β S(ξ²) = ε(ξ) β`. -/
  antipode_beta : ∀ ξ : H, mulInsertTwo LinearMap.id beta antipode (comul ξ) = counit ξ • beta
  /-- `∑ φ¹ β S(φ²) α φ³ = e`. -/
  antipode_assoc : mulInsertThree LinearMap.id beta antipode alpha LinearMap.id assoc = 1
  /-- `∑ S(ϕ¹) α ϕ² β S(ϕ³) = e`. -/
  antipode_assocInv : mulInsertThree antipode alpha LinearMap.id beta antipode assocInv = 1
  /-- `R R⁻¹ = Δ'(e)`. -/
  rMatrix_mul_rMatrixInv : rMatrix * rMatrixInv = TensorProduct.comm k H H (comul 1)
  /-- `R⁻¹ R = Δ(e)`. -/
  rMatrixInv_mul_rMatrix : rMatrixInv * rMatrix = comul 1
  /-- `Δ'(ξ) R = R Δ(ξ)`. -/
  comul_flip_mul_rMatrix : ∀ ξ : H, TensorProduct.comm k H H (comul ξ) * rMatrix =
    rMatrix * comul ξ
  /-- `(Δ ⊗ id)(R) = φ₃₁₂ R₁₃ ϕ₁₃₂ R₂₃ φ`. -/
  hexagon_fst : (comul : H →ₗ[k] H ⊗[k] H).rTensor H rMatrix =
    swapLast k H (swapFirst k H assoc) *
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
        (AlgHom.id k H) rMatrix *
      swapLast k H assocInv *
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
        (AlgHom.id k H) rMatrix * assoc
  /-- `(id ⊗ Δ)(R) = ϕ₂₃₁ R₁₃ φ₂₁₃ R₁₂ ϕ`. -/
  hexagon_snd : (TensorProduct.assoc k H H H).symm
      ((comul : H →ₗ[k] H ⊗[k] H).lTensor H rMatrix) =
    swapFirst k H (swapLast k H assocInv) *
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
        (AlgHom.id k H) rMatrix *
      swapFirst k H assoc * rMatrix ⊗ₜ[k] (1 : H) * assocInv
  /-- `v` lies in the centre of `H`. -/
  ribbon_central : ∀ x : H, (ribbon : H) * x = x * ribbon
  /-- `v² = u S(u)`. -/
  ribbon_sq : (ribbon : H) * ribbon = quasiDrinfeldElement antipode alpha beta assocInv rMatrix *
    antipode (quasiDrinfeldElement antipode alpha beta assocInv rMatrix)
  /-- `S(v) = v`. -/
  antipode_ribbon : antipode (ribbon : H) = ribbon
  /-- `ε(v) = 1`. -/
  counit_ribbon : counit (ribbon : H) = 1
  /-- `Δ(v) = R⁻¹ (R⁻¹)' (v ⊗ v)`. -/
  comul_ribbon : comul (ribbon : H) =
    rMatrixInv * TensorProduct.comm k H H rMatrixInv * (ribbon : H) ⊗ₜ[k] (ribbon : H)

variable {k : Type u} {H : Type v} {V : Type w} [Field k] [Ring H] [Algebra k H]
  [AddCommGroup V] [Module k V]

/-- The quantum dimension of a finite-dimensional representation `τ` of a ribbon weak
quasi-Hopf algebra `G` with antipode `(S, α, β)`, quasi-inverse `ϕ` of the associator, universal
R-element `R` and ribbon element `v`: the number `d = Tr τ(S(β u) v⁻¹ α)`, where
`u = ∑ S(ϕ² β S(ϕ³)) S(r²) α r¹ ϕ¹` is the Drinfel'd element of `G` and `Tr` is the ordinary
trace of linear maps on the space `V` of `τ`.

See more: alekseev-grosse-schomerus-i p.39 -/
noncomputable def quasiQuantumDim [Module.Finite k V] (G : RibbonWeakQuasiHopf k H)
    (τ : H →ₐ[k] Module.End k V) : k :=
  LinearMap.trace k V (τ (G.antipode
    (G.beta * quasiDrinfeldElement G.antipode G.alpha G.beta G.assocInv G.rMatrix) *
      ↑G.ribbon⁻¹ * G.alpha))

end Hopf
