/-
The adjoint action of a Hopf algebra on itself, as a linear map on the tensor square.
-/
import Canon.Lemmas.Hopf.AdicCompletionMap
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# The adjoint action of a Hopf algebra on itself

Let `k` be a commutative ring, `I` an ideal of `k`, and `A` a `k`-algebra that is separated and
complete for the `I`-adic topology. The completed tensor square `A ⊗̂ A` is the `I`-adic completion
of `A ⊗ A`. For the ideal `I = 0` every algebra is complete and `A ⊗̂ A` is `A ⊗ A`: this is the
case of an ordinary Hopf algebra over `k`. For `k = ℂ⟦h⟧` and `I = (h)` it is the case of a
topological Hopf algebra, with its `h`-adically completed tensor square.

`Hopf.adjointAction I Δ S` is the left adjoint action of a Hopf algebra `A` with
comultiplication `Δ : A → A ⊗̂ A` and antipode `S` on itself, as the linear map
`ad : A ⊗̂ A → A` with `ad(x ⊗ y) = ∑ x₁ y S(x₂)` for `Δ(x) = ∑ x₁ ⊗ x₂`. One writes `x ▷ y` for
`ad(x ⊗ y)`.

`Hopf.adjointActionTensorPower I hI Δ ε S n` is the action that it induces on the completed
`n`-th tensor power `A^{⊗̂ n}` of `A`, the `I`-adic completion of `⨂[k]^n A`: the bilinear map
`(x, y) ↦ x ▷ₙ y` with `x ▷ₙ (y₁ ⊗ ⋯ ⊗ yₙ) = ∑ (x₁ ▷ y₁) ⊗ ⋯ ⊗ (xₙ ▷ yₙ)`, and
`x ▷₀ c = ε(x) c` for the counit `ε`.
-/

open TensorProduct

namespace Hopf

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

/-- The bilinear map `(x, y) ↦ x ▷ y = ∑ x₁ y S(x₂)` on an algebra `A` that is separated and
complete for an ideal `I`, for linear maps `Δ : A → A ⊗̂ A` and `S : A → A`: the value at
`Δ(x)` of the extension by continuity to the completed tensor square of the linear map
`a ⊗ b ↦ a y S(b)`. -/
noncomputable def adjointActionBilin (I : Ideal k) [IsAdicComplete I A]
    (Δ : A →ₗ[k] AdicCompletion I (A ⊗[k] A)) (S : A →ₗ[k] A) : A →ₗ[k] A →ₗ[k] A :=
  LinearMap.mk₂ k
    (fun x y => (AdicCompletion.ofLinearEquiv I A).symm (AdicCompletion.map I
      (TensorProduct.lift ((LinearMap.mul k A).compl₁₂ (LinearMap.mulRight k y) S)) (Δ x)))
    (fun x x' y => by simp only [map_add])
    (fun c x y => by
      rw [map_smul, ← IsScalarTower.algebraMap_smul (AdicCompletion I k) c (Δ x), map_smul,
        IsScalarTower.algebraMap_smul, map_smul])
    (fun x y y' => by
      have h : TensorProduct.lift ((LinearMap.mul k A).compl₁₂ (LinearMap.mulRight k (y + y')) S) =
          TensorProduct.lift ((LinearMap.mul k A).compl₁₂ (LinearMap.mulRight k y) S) +
            TensorProduct.lift ((LinearMap.mul k A).compl₁₂ (LinearMap.mulRight k y') S) :=
        TensorProduct.ext' fun a b => by simp [mul_add]
      rw [h, AdicCompletion.map_add_apply, map_add])
    (fun c x y => by
      have h : TensorProduct.lift ((LinearMap.mul k A).compl₁₂ (LinearMap.mulRight k (c • y)) S) =
          c • TensorProduct.lift ((LinearMap.mul k A).compl₁₂ (LinearMap.mulRight k y) S) :=
        TensorProduct.ext' fun a b => by simp
      rw [h, AdicCompletion.map_smul_apply, map_smul])

/-- The left adjoint action of a Hopf algebra `A` over a commutative ring `k`, ordinary or
complete, on itself: the `k`-linear map `ad : A ⊗̂ A → A` whose value on an elementary tensor is
`ad(x ⊗ y) = ∑ x₁ y S(x₂)`, where `Δ(x) = ∑ x₁ ⊗ x₂` is the comultiplication of `x` and `S` is
the antipode. In infix form `x ▷ y` is `ad(x ⊗ y)`.

Here `A` is separated and complete for an ideal `I` of `k`, the completed tensor square `A ⊗̂ A`
is the `I`-adic completion of `A ⊗ A`, the comultiplication is a linear map `Δ : A → A ⊗̂ A`, so
that `∑ x₁ ⊗ x₂` may be a convergent infinite sum, and `ad` is the extension by continuity to
`A ⊗̂ A` of the linear map on `A ⊗ A` given by `x ⊗ y ↦ x ▷ y`. For `I = 0` the square `A ⊗̂ A` is
`A ⊗ A` and all sums are finite; for `k = ℂ⟦h⟧` and `I = (h)` the tensor square is the
`h`-adically completed one and `ad` is extended by `h`-adic continuity.

Convention: the map is defined for all linear maps `Δ` and `S`; the axioms of a Hopf algebra are not part of the definition.

See more: habiro-le-unified-simple-lie p.18 -/
noncomputable def adjointAction (I : Ideal k) [IsAdicComplete I A]
    (Δ : A →ₗ[k] AdicCompletion I (A ⊗[k] A)) (S : A →ₗ[k] A) :
    AdicCompletion I (A ⊗[k] A) →ₗ[k] A :=
  (AdicCompletion.ofLinearEquiv I A).symm.toLinearMap ∘ₗ
    (AdicCompletion.map I (TensorProduct.lift (adjointActionBilin I Δ S))).restrictScalars k

section TensorPower

variable (I : Ideal k) {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- The map of `I`-adic completions induced by a linear map `f : M → N`, as a linear function
of `f`. -/
noncomputable def completionMapLinear :
    (M →ₗ[k] N) →ₗ[k] AdicCompletion I M →ₗ[k] AdicCompletion I N where
  toFun f := (AdicCompletion.map I f).restrictScalars k
  map_add' f g := LinearMap.ext fun x => AdicCompletion.map_add_apply I f g x
  map_smul' c f := LinearMap.ext fun x => AdicCompletion.map_smul_apply I c f x

/-- The extension by continuity, to the `I`-adic completion of `M`, of a linear map `f` from
`M` to a module `N` that is separated and complete for `I`, as a linear function of `f`. -/
noncomputable def completionExtend [IsAdicComplete I N] :
    (M →ₗ[k] N) →ₗ[k] AdicCompletion I M →ₗ[k] N :=
  LinearMap.llcomp k _ _ _ (AdicCompletion.ofLinearEquiv I N).symm.toLinearMap ∘ₗ
    completionMapLinear I

/-- The bilinear map `(a, w) ↦ a ⊗ w` from `A` and the `n`-th tensor power of `A` to the
`(n + 1)`-st tensor power of `A`: it puts `a` in the first place. -/
noncomputable def tensorPowerCons (n : ℕ) : A →ₗ[k] ⨂[k]^n A →ₗ[k] ⨂[k]^(n + 1) A :=
  ((TensorProduct.mk k (⨂[k]^1 A) (⨂[k]^n A)).compr₂
      ((TensorPower.cast k A (Nat.add_comm 1 n)).toLinearMap ∘ₗ
        TensorPower.mulEquiv.toLinearMap)) ∘ₗ
    (PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : Fin 1 => A) 0).symm.toLinearMap

/-- The iterated comultiplication `Δ⁽ⁿ⁾ : A → A^{⊗̂ n}`, `x ↦ ∑ x₁ ⊗ ⋯ ⊗ xₙ`, of linear maps
`Δ : A → A ⊗̂ A` and `ε : A → k`, with values in the `I`-adic completion of the `n`-th tensor
power of `A`, for a finitely generated ideal `I`: `Δ⁽⁰⁾ = ε`, `Δ⁽¹⁾ = id` and
`Δ⁽ⁿ⁺²⁾ = (id ⊗̂ Δ⁽ⁿ⁺¹⁾) ∘ Δ`, where `id ⊗̂ Δ⁽ⁿ⁺¹⁾` is the extension by continuity of
`a ⊗ b ↦ a ⊗ Δ⁽ⁿ⁺¹⁾(b)`. -/
noncomputable def comulTensorPower (hI : I.FG) (Δ : A →ₗ[k] AdicCompletion I (A ⊗[k] A))
    (ε : A →ₗ[k] k) : (n : ℕ) → A →ₗ[k] AdicCompletion I (⨂[k]^n A)
  | 0 => AdicCompletion.of I _ ∘ₗ (TensorPower.algebraMap₀ (R := k) (M := A)).toLinearMap ∘ₗ ε
  | 1 => AdicCompletion.of I _ ∘ₗ
      (PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : Fin 1 => A) 0).symm.toLinearMap
  | n + 2 =>
    haveI := AdicCompletion.isAdicComplete (M := ⨂[k]^(n + 2) A) hI
    completionExtend I (TensorProduct.lift
      ((completionMapLinear I ∘ₗ tensorPowerCons (n + 1)).compl₂
        (comulTensorPower hI Δ ε (n + 1)))) ∘ₗ Δ

/-- The action of a Hopf algebra `A` over a commutative ring `k`, ordinary or complete, on the
`n`-th tensor power of its adjoint module: the `k`-bilinear map `(x, y) ↦ x ▷ₙ y`, for `x` in
`A` and `y` in the completed tensor power `A^{⊗̂ n}`, whose value on an elementary tensor is
`x ▷ₙ (y₁ ⊗ ⋯ ⊗ yₙ) = ∑ (x₁ ▷ y₁) ⊗ ⋯ ⊗ (xₙ ▷ yₙ)`. Here `∑ x₁ ⊗ ⋯ ⊗ xₙ` is the iterated
comultiplication of `x` and `x ▷ y` is the adjoint action `Hopf.adjointAction` of `x` on `y`.
For `n = 0` the tensor power is the ground ring and `x ▷₀ c = ε(x) c`, where `ε` is the counit;
for `n = 1` it is the adjoint action.

As for `Hopf.adjointAction`, `A` is separated and complete for an ideal `I` of `k`, and
`A^{⊗̂ n}` is the `I`-adic completion of the tensor power `⨂[k]^n A`: for `I = 0` it is the
tensor power and all sums are finite; for `k = ℂ⟦h⟧` and `I = (h)` it is the `h`-adically
completed tensor power. The iterated comultiplication is `Hopf.comulTensorPower`, and the map
is the extension by continuity, in both variables, of the map on `⨂[k]^n A` given by
`(a₁ ⊗ ⋯ ⊗ aₙ, y₁ ⊗ ⋯ ⊗ yₙ) ↦ (a₁ ▷ y₁) ⊗ ⋯ ⊗ (aₙ ▷ yₙ)`, applied to the iterated
comultiplication of `x`.

Convention: the ideal `I` is finitely generated, as `0` and `(h)` are, so that the completed tensor powers are complete; the iterated comultiplication is `ε` for `n = 0`, the identity for `n = 1` and then `(id ⊗̂ Δ⁽ⁿ⁺¹⁾) ∘ Δ`; `Δ`, `ε` and `S` are any linear maps, no axiom of a Hopf algebra being imposed.

See more: habiro-le-unified-simple-lie p.18 -/
noncomputable def adjointActionTensorPower [IsAdicComplete I A] (hI : I.FG)
    (Δ : A →ₗ[k] AdicCompletion I (A ⊗[k] A)) (ε : A →ₗ[k] k) (S : A →ₗ[k] A) (n : ℕ) :
    A →ₗ[k] AdicCompletion I (⨂[k]^n A) →ₗ[k] AdicCompletion I (⨂[k]^n A) :=
  haveI := AdicCompletion.isAdicComplete (M := ⨂[k]^n A) hI
  ((completionExtend I).comp ((completionMapLinear I).comp
      (PiTensorProduct.map₂ fun _ : Fin n => TensorProduct.curry
        (adjointAction I Δ S ∘ₗ AdicCompletion.of I (A ⊗[k] A)))).flip).flip ∘ₗ
    comulTensorPower I hI Δ ε n

end TensorPower

end Hopf
