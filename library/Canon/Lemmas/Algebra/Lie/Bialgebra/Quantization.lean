/-
The condition of a quantization of a Lie bialgebra on the whole universal enveloping algebra.
-/
import Canon.Algebra.Lie.Bialgebra.Quantization

/-!
# Quantizations and the Poisson cobracket of the universal enveloping algebra

For a quantized universal enveloping algebra the first-order term of `Δ - Δᵒᵖ` is a derivation of
`U(g)` along the comultiplication.  So it recovers the Poisson cobracket of `U(g)` as soon as it
does so on `g`.

## Main results

* `QUEAlgebra.isQuantization_iff`: a quantization of `(g, δ)` is one of the co-Poisson Hopf algebra
  `U(g)`.
-/

open scoped TensorProduct
open FormalLinearMap (seriesComp seriesTensor seriesConst)
open UniversalEnvelopingAlgebra (ι)
open Bialgebra (comulAlgHom)

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

namespace QUEAlgebra

section Derivation

variable {B : Type*} [Ring B] [Algebra k B] {Δ : UniversalEnvelopingAlgebra k g →ₐ[k] B}

/-- A derivation along an algebra map as a homomorphism. -/
private noncomputable def derivationHom (D : UniversalEnvelopingAlgebra k g →ₗ[k] B)
    (hD : ∀ a b, D (a * b) = D a * Δ b + Δ a * D b) :
    UniversalEnvelopingAlgebra k g →ₐ[k] TrivSqZeroExt B B :=
  .ofLinearMap
    { toFun := fun a => .inl (Δ a) + .inr (D a)
      map_add' := fun a b => by ext <;> simp
      map_smul' := fun c a => by ext <;> simp }
    (by
      have h := hD 1 1
      ext <;> simp_all)
    fun a b => by ext <;> simp [hD, add_comm]

/-- Derivations along an algebra map agree if they agree on `g`. -/
private theorem derivation_ext {D D' : UniversalEnvelopingAlgebra k g →ₗ[k] B}
    (hD : ∀ a b, D (a * b) = D a * Δ b + Δ a * D b)
    (hD' : ∀ a b, D' (a * b) = D' a * Δ b + Δ a * D' b) (h : ∀ x, D (ι k x) = D' (ι k x)) :
    D = D' := by
  have key : derivationHom D hD = derivationHom D' hD' :=
    UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun x => TrivSqZeroExt.ext rfl (by
      simpa [derivationHom] using h x))
  exact LinearMap.ext fun a => by
    simpa [derivationHom] using congrArg TrivSqZeroExt.snd (DFunLike.congr_fun key a)

end Derivation

/-- An exchange of the two factors after a product in both factors. -/
private theorem comm_map_interchange {V : Type*} [AddCommGroup V] [Module k V]
    (f f' : V ⊗[k] V →ₗ[k] V) (x y : V ⊗[k] V) :
    TensorProduct.comm k V V
        (TensorProduct.map f f' (TensorProduct.tensorTensorTensorComm k V V V V (x ⊗ₜ y))) =
      TensorProduct.map f' f (TensorProduct.tensorTensorTensorComm k V V V V
        (TensorProduct.comm k V V x ⊗ₜ TensorProduct.comm k V V y)) := by
  have : (TensorProduct.comm k V V).toLinearMap ∘ₗ TensorProduct.map f f' ∘ₗ
      (TensorProduct.tensorTensorTensorComm k V V V V).toLinearMap =
      TensorProduct.map f' f ∘ₗ (TensorProduct.tensorTensorTensorComm k V V V V).toLinearMap ∘ₗ
        TensorProduct.map (TensorProduct.comm k V V).toLinearMap
          (TensorProduct.comm k V V).toLinearMap :=
    TensorProduct.ext_fourfold' fun _ _ _ _ => by simp
  exact LinearMap.congr_fun this (x ⊗ₜ y)

/-- The first-order term of `Δ - Δᵒᵖ`. -/
private noncomputable def firstOrder (A : QUEAlgebra k g) : UniversalEnvelopingAlgebra k g →ₗ[k]
    UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g :=
  A.comul 1 - (TensorProduct.comm k _ _).toLinearMap ∘ₗ A.comul 1

/-- It is a derivation along the comultiplication. -/
private theorem firstOrder_mul (A : QUEAlgebra k g) (a b : UniversalEnvelopingAlgebra k g) :
    A.firstOrder (a * b) =
      A.firstOrder a * comulAlgHom k _ b + comulAlgHom k _ a * A.firstOrder b := by
  have h := LinearMap.congr_fun (congrFun A.comul_mul 1) (a ⊗ₜ[k] b)
  have h0 (c) : A.comul 0 c = Coalgebra.comul c := LinearMap.congr_fun A.comul_zero c
  have hm (x y : UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) :
      TensorProduct.map (LinearMap.mul' k _) (LinearMap.mul' k _)
        (TensorProduct.tensorTensorTensorComm k _ _ _ _ (x ⊗ₜ y)) = x * y :=
    (LinearMap.congr_fun LinearMap.mul'_tensor (x ⊗ₜ y)).symm
  simp [seriesComp, seriesTensor, seriesConst, Finset.Nat.antidiagonal_succ, A.mul_zero, h0,
    hm] at h
  have h' := congrArg (TensorProduct.comm k _ _) h
  simp only [map_add, comm_map_interchange, Coalgebra.comm_comul] at h'
  have hτ (x y : UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) :
      TensorProduct.comm k _ _ (x * y) = TensorProduct.comm k _ _ x * TensorProduct.comm k _ _ y :=
    map_mul (Algebra.TensorProduct.comm k _ _) x y
  rw [hτ, hτ, Coalgebra.comm_comul, Coalgebra.comm_comul] at h'
  simp only [firstOrder, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, sub_mul,
    mul_sub, Bialgebra.comulAlgHom_apply]
  rw [eq_sub_of_add_eq' h', eq_sub_of_add_eq' h]
  abel

/-- **Quantizations of a Lie bialgebra are quantizations of its co-Poisson Hopf algebra.** The
condition on `g` says the same as that on all of `U(g)`: exactly one derivation `D` of `U(g)` along
the comultiplication agrees with `δ` on `g`, the Poisson cobracket of `U(g)`, and for every element
`a` of `U(g)[[h]]` the term of index `1` of `Δ(a) - Δᵒᵖ(a)` is the value of `D` at the reduction of
`a` modulo `h`. -/
theorem isQuantization_iff (A : QUEAlgebra k g) (δ : g →ₗ[k] g ⊗[k] g) :
    A.IsQuantization δ ↔ ∃ D : UniversalEnvelopingAlgebra k g →ₗ[k]
        UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g,
      (∀ D', D' = D ↔
        (∀ a b, D' (a * b) = D' a * comulAlgHom k _ b + comulAlgHom k _ a * D' b) ∧
          ∀ x, D' (ι k x) = TensorProduct.map (ι k).toLinearMap (ι k).toLinearMap (δ x)) ∧
      ∀ a : ℕ → UniversalEnvelopingAlgebra k g, ∑ p ∈ Finset.antidiagonal 1,
        (A.comul p.1 (a p.2) - TensorProduct.comm k _ _ (A.comul p.1 (a p.2))) = D (a 0) := by
  have key (a : ℕ → UniversalEnvelopingAlgebra k g) : ∑ p ∈ Finset.antidiagonal 1,
      (A.comul p.1 (a p.2) - TensorProduct.comm k _ _ (A.comul p.1 (a p.2))) =
        A.firstOrder (a 0) := by
    have h0 (c) : A.comul 0 c = Coalgebra.comul c := LinearMap.congr_fun A.comul_zero c
    simp [Finset.Nat.antidiagonal_succ, h0, firstOrder]
  constructor
  · intro h
    refine ⟨A.firstOrder, fun D' => ⟨?_, fun h' => ?_⟩, key⟩
    · rintro rfl
      exact ⟨A.firstOrder_mul, LinearMap.congr_fun h⟩
    · exact derivation_ext h'.1 A.firstOrder_mul fun x =>
        (h'.2 x).trans (LinearMap.congr_fun h x).symm
  · rintro ⟨D, hD, h⟩
    exact LinearMap.ext fun x => (key fun _ => ι k x).symm.trans
      ((h fun _ => ι k x).trans (((hD D).1 rfl).2 x))

end QUEAlgebra
