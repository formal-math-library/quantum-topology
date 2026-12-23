/-
Antipodes of quasi-bialgebra structures on an algebra of formal series.
-/
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.RingTheory.PiTensorProduct
import Canon.Hadic.FormalSeries
import Canon.Lemmas.Hadic.FormalSeriesComplete

/-!
# Antipodes of quasi-bialgebras of formal series

Let `U` be an algebra over a commutative ring `k` and `H = U[[h]]` the algebra of formal series,
an algebra over `k⟦X⟧`.  Its tensor powers in the `h`-adic sense are the algebras `U^{⊗ n}[[h]]`
of formal series over the tensor powers of `U`.  A quasi-bialgebra structure on `H` has a
coproduct `Δ : H → U^{⊗ 2}[[h]]`, a counit `ε : H → k⟦X⟧` and an invertible associator `Φ` in
`U^{⊗ 3}[[h]]`; it is a quasi-Hopf algebra when it has an antipode `(S, α, β)` with `S` bijective.

## Main definitions

* `Hadic.FormalSeries.mulLegs k f`: the `k⟦X⟧`-linear map `U^{⊗ n}[[h]] → U[[h]]` that sends the
  series `∑ hᵐ tₘ` to `∑ hᵐ L(tₘ)`, where `L(a₁ ⊗ ⋯ ⊗ aₙ) = f₁(a₁) ⋯ fₙ(aₙ)` for the linear maps
  `fᵢ` of `U[[h]]`.
* `Hadic.FormalSeries.IsQuasiAntipode k Δ ε Φ S α β`: the triple `(S, α, β)` is an antipode, with
  `S` bijective, for the coproduct `Δ`, the counit `ε` and the associator `Φ`.
-/

open PowerSeries
open scoped TensorProduct

namespace Hadic

namespace FormalSeries

variable (k : Type*) [CommRing k] {U : Type*} [Ring U] [Algebra k U]

/-- The `k`-linear map `U → U[[h]]` that sends `a` to the value of a `k⟦X⟧`-linear map `g` of
`U[[h]]` on the constant series `a`. -/
noncomputable def constLeg (g : FormalSeries U →ₗ[k⟦X⟧] FormalSeries U) :
    U →ₗ[k] PowerSeries U where
  toFun a := toPowerSeries (g (toPowerSeries.symm (C a)))
  map_add' a b := by rw [map_add, map_add, map_add, map_add]
  map_smul' c a := by
    have h : toPowerSeries.symm (C (c • a) : PowerSeries U) =
        (C c : k⟦X⟧) • (toPowerSeries.symm (C a) : FormalSeries U) := by
      apply toPowerSeries.injective
      rw [toPowerSeries_smul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, map_C,
        ← map_mul, Algebra.smul_def]
    rw [h, map_smul, toPowerSeries_smul, map_C, RingHom.id_apply]
    ext n
    rw [coeff_C_mul, PowerSeries.coeff_smul, Algebra.smul_def]

/-- The `k`-linear map `U^{⊗ n} → U[[h]]` that sends `a₁ ⊗ ⋯ ⊗ aₙ` to the product
`f₁(a₁) ⋯ fₙ(aₙ)`, in this order, of the values of `k⟦X⟧`-linear maps `fᵢ` of `U[[h]]` on the
constant series `aᵢ`. -/
noncomputable def mulLegsConst {n : ℕ} (f : Fin n → FormalSeries U →ₗ[k⟦X⟧] FormalSeries U) :
    (⨂[k] (_ : Fin n), U) →ₗ[k] PowerSeries U :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebraFin k n (PowerSeries U)).compLinearMap fun i => constLeg k (f i))

/-- The `k⟦X⟧`-linear map `U^{⊗ n}[[h]] → U[[h]]` attached to `k⟦X⟧`-linear maps `f₁, …, fₙ` of
`U[[h]]`: the series `∑ hᵐ tₘ` goes to `∑ hᵐ L(tₘ)`, where `L : U^{⊗ n} → U[[h]]` is the
`k`-linear map with `L(a₁ ⊗ ⋯ ⊗ aₙ) = f₁(a₁) ⋯ fₙ(aₙ)`, the `aᵢ` taken as constant series; the
coefficient of `h^N` of the image is the finite sum over `m + j = N` of the coefficients of
`h^j` of the `L(tₘ)`.  For `n = 2` and `f = (S, id)` it is the map `x ⊗ y ↦ S(x) y`. -/
noncomputable def mulLegs {n : ℕ} (f : Fin n → FormalSeries U →ₗ[k⟦X⟧] FormalSeries U) :
    FormalSeries (⨂[k] (_ : Fin n), U) →ₗ[k⟦X⟧] FormalSeries U where
  toFun z := toPowerSeries.symm (PowerSeries.mk fun N =>
    ∑ p ∈ Finset.antidiagonal N, coeff p.2 (mulLegsConst k f (coeff p.1 (toPowerSeries z))))
  map_add' z w := by
    apply toPowerSeries.injective
    ext N
    simp only [map_add, RingEquiv.apply_symm_apply, coeff_mk, Finset.sum_add_distrib]
  map_smul' r z := by
    apply toPowerSeries.injective
    ext N
    simp only [RingHom.id_apply, toPowerSeries_smul, coeff_mul, coeff_map,
      RingEquiv.apply_symm_apply, coeff_mk, map_sum, ← Algebra.smul_def, map_smul,
      PowerSeries.coeff_smul, Finset.smul_sum, Finset.sum_sigma']
    apply Finset.sum_nbij' (fun x => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
      (fun x => ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩) <;>
      aesop (add simp [add_assoc])

/-- An antipode of a quasi-bialgebra structure on the algebra `H = U[[h]]` of formal series over
a `k`-algebra `U`, with the tensor powers `U^{⊗ n}[[h]]` of `H`.  The structure has a coproduct
`Δ : H → U^{⊗ 2}[[h]]`, a counit `ε : H → k⟦X⟧` and an associator `Φ` in `U^{⊗ 3}[[h]]`.  The
antipode is a triple `(S, α, β)` of a `k⟦X⟧`-linear map `S : H → H` and two elements `α`, `β` of
`H`, such that

* `S` is a unital antihomomorphism, `S(1) = 1` and `S(ab) = S(b) S(a)`, and is bijective;
* `∑ S(x₁) α x₂ = ε(x) α` and `∑ x₁ β S(x₂) = ε(x) β` for all `x` in `H`, where
  `Δ x = ∑ x₁ ⊗ x₂`;
* `∑ X β S(Y) α Z = 1`, where `Φ = ∑ X ⊗ Y ⊗ Z`;
* `Φ` is invertible and `∑ S(X') α Y' β S(Z') = 1`, where `Φ⁻¹ = ∑ X' ⊗ Y' ⊗ Z'`.

The sums are the values of the maps `Hadic.FormalSeries.mulLegs`: for instance the first one is
the image of `Δ x` under the `k⟦X⟧`-linear map that sends the series `∑ hᵐ tₘ` of `U^{⊗ 2}[[h]]`
to `∑ hᵐ L(tₘ)`, with `L(a ⊗ b) = S(a) α b`.  A quasi-bialgebra with such an antipode is a
quasi-Hopf algebra.  For `Φ = 1` and `α = β = 1` these are the identities
`∑ S(x₁) x₂ = ε(x) 1 = ∑ x₁ S(x₂)` of the antipode of a Hopf algebra.  When `Δ`, `ε` and `Φ`
come from a quasi-bialgebra over `k` (`Hopf.QuasiBialgebra`) and do not involve `h`, a
`k`-linear map `S₀` of `U` applied to the coefficients of series, with constant series `α₀` and
`β₀`, is such an antipode exactly when `(S₀, α₀, β₀)` is an antipode in the sense of
`Hopf.QuasiBialgebra.IsAntipode` and `S₀` is bijective.

See more: egno-tensor-categories p.130
See more: egno-tensor-categories p.129
Convention: the source's antipode `(S, α, β)` with `S` bijective, its condition for a quasi-Hopf algebra, over `k⟦X⟧` in place of a field, with the tensor powers `U^{⊗ n}⟦h⟧` of `H = U⟦h⟧` for `H^{⊗ n}`; `Δ`, `ε` are ring homomorphisms and `Φ` a series; the quasi-bialgebra axioms are not part of the definition. -/
structure IsQuasiAntipode (Δ : PowerSeries U →+* PowerSeries (⨂[k] (_ : Fin 2), U))
    (ε : PowerSeries U →+* PowerSeries k) (Φ : PowerSeries (⨂[k] (_ : Fin 3), U))
    (S : FormalSeries U →ₗ[k⟦X⟧] FormalSeries U) (α β : FormalSeries U) : Prop where
  /-- The antipode is unital. -/
  map_one : S 1 = 1
  /-- The antipode reverses products. -/
  map_mul : ∀ a b : FormalSeries U, S (a * b) = S b * S a
  /-- The antipode is bijective. -/
  bijective : Function.Bijective S
  /-- `∑ S(x₁) α x₂ = ε(x) α`. -/
  antipode_mul : ∀ x : FormalSeries U,
    mulLegs k ![LinearMap.mulRight k⟦X⟧ α ∘ₗ S, LinearMap.id] (Δ x) = ε x • α
  /-- `∑ x₁ β S(x₂) = ε(x) β`. -/
  mul_antipode : ∀ x : FormalSeries U,
    mulLegs k ![LinearMap.mulRight k⟦X⟧ β, S] (Δ x) = ε x • β
  /-- `∑ X β S(Y) α Z = 1` for `Φ = ∑ X ⊗ Y ⊗ Z`. -/
  assoc : mulLegs k ![LinearMap.mulRight k⟦X⟧ β, LinearMap.mulRight k⟦X⟧ α ∘ₗ S, LinearMap.id] Φ = 1
  /-- `Φ` is invertible and `∑ S(X') α Y' β S(Z') = 1` for `Φ⁻¹ = ∑ X' ⊗ Y' ⊗ Z'`. -/
  assoc_inv : ∃ Ψ : PowerSeries (⨂[k] (_ : Fin 3), U), Φ * Ψ = 1 ∧ Ψ * Φ = 1 ∧
    mulLegs k ![LinearMap.mulRight k⟦X⟧ α ∘ₗ S, LinearMap.mulRight k⟦X⟧ β, S] Ψ = 1

end FormalSeries

end Hadic
