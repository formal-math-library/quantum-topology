/-
Restriction with a twist is the tensor product with the twisted bimodule.
-/
import Canon.Lemmas.Checks.PDG.TwistedBimodule
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Tensoring with a twisted bimodule

The twisted restriction of a p-DG module `M` along `φ : B → A` is the tensor product over `A` of the
twisted bimodule with `M`.

## Main result

* `Checks.PDGBimodule.exists_tensor_twistedRestrict`
-/

open PDG MulOpposite
open scoped TensorProduct

namespace Checks.PDGBimodule

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}
  {φ : AlgHom B A} {c : A.carrier}

/-- **The twisted restriction is a tensor product.**  Let `X` be the twisted bimodule of `φ` and
`c`, with the generator `g`.  The twisted restriction of `M` is `X ⊗_A M`, with `g ⊗ m = m`: it is
the quotient of `X ⊗_k M` by the elements `x a ⊗ m - x ⊗ a m`, with `b (x ⊗ m) = b x ⊗ m`, with the
differential `∂ (x ⊗ m) = ∂ x ⊗ m + x ⊗ ∂ m`, and the degree of `x ⊗ m` is the sum of those of `x`
and `m`.  It is the value of the functor `PDG.twistedBimoduleTensor` at `M`. -/
theorem exists_tensor_twistedRestrict (M : Mod A) (hc : IsTwist φ c) {X : Bimodule B A}
    {g : X.carrier} (hX : IsTwisted φ c X g) :
    (twistedBimoduleTensor φ hc).obj M = M.twistedRestrict φ c hc ∧
    ∃ τ : X.carrier ⊗[k] M.carrier →ₗ[k] (M.twistedRestrict φ c hc).carrier,
      (∀ m : M.carrier, τ (g ⊗ₜ m) = m) ∧
      LinearMap.ker τ = .span k {t | ∃ (x : X.carrier) (a : A.carrier) (m : M.carrier),
        t = (op a • x) ⊗ₜ m - x ⊗ₜ (a • m)} ∧
      ∀ x m, (∀ b : B.carrier, τ ((b • x) ⊗ₜ m) = b • τ (x ⊗ₜ m)) ∧
        (M.twistedRestrict φ c hc).d (τ (x ⊗ₜ m)) = τ (X.d x ⊗ₜ m + x ⊗ₜ M.d m) ∧
        ∀ i j, x ∈ X.grading i → m ∈ M.grading j →
          τ (x ⊗ₜ m) ∈ (M.twistedRestrict φ c hc).grading (i + j) := by
  have := X.isScalarTowerRight
  -- the bimodule is free on its generator
  let e : A.carrier ≃ₗ[k] X.carrier := LinearEquiv.ofBijective
    { toFun := fun a => op a • g
      map_add' := fun a b => by rw [op_add, add_smul]
      map_smul' := fun r a => by rw [op_smul, smul_assoc, RingHom.id_apply] } hX.bijective
  have he (a : A.carrier) : e a = op a • g := rfl
  let τ : X.carrier ⊗[k] M.carrier →ₗ[k] M.carrier := TensorProduct.lift
    (LinearMap.mk₂ k (fun x m => e.symm x • m) (fun x y m => by rw [map_add, add_smul])
      (fun r x m => by rw [map_smul, smul_assoc]) (fun x m n => smul_add _ m n)
      fun r x m => smul_comm _ r m)
  have hτ (a : A.carrier) (m : M.carrier) : τ ((op a • g) ⊗ₜ m) = a • m := by
    rw [← he]
    exact congrArg (· • m) (e.symm_apply_apply a)
  have hg (m : M.carrier) : τ (g ⊗ₜ m) = m := by simpa using hτ 1 m
  let S : Submodule k (X.carrier ⊗[k] M.carrier) := .span k
    {t | ∃ (x : X.carrier) (a : A.carrier) (m : M.carrier), t = (op a • x) ⊗ₜ m - x ⊗ₜ (a • m)}
  have hmem (t : X.carrier ⊗[k] M.carrier) : t - g ⊗ₜ τ t ∈ S := by
    induction t with
    | zero => simp
    | add s t hs ht =>
      rw [map_add, TensorProduct.tmul_add, add_sub_add_comm]
      exact S.add_mem hs ht
    | tmul x m =>
      obtain ⟨a, rfl⟩ := e.surjective x
      rw [he, hτ]
      exact Submodule.subset_span ⟨g, a, m, rfl⟩
  have hker : LinearMap.ker τ = S := by
    refine le_antisymm (fun t ht => ?_) (Submodule.span_le.2 ?_)
    · have h := hmem t
      rwa [LinearMap.mem_ker.1 ht, TensorProduct.tmul_zero, sub_zero] at h
    · rintro _ ⟨x, a, m, rfl⟩
      obtain ⟨y, rfl⟩ := e.surjective x
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, he, smul_smul, ← op_mul, hτ, hτ, mul_smul,
        sub_self]
  have hact (x : X.carrier) (m : M.carrier) (b : B.carrier) :
      τ ((b • x) ⊗ₜ m) = φ.toNonUnitalAlgHom b • τ (x ⊗ₜ m) := by
    obtain ⟨a, rfl⟩ := e.surjective x
    rw [he, smul_comm, hX.smul_gen, smul_smul, ← op_mul, hτ, hτ, mul_smul]
  have hd (x : X.carrier) (m : M.carrier) :
      M.twistD c (τ (x ⊗ₜ m)) = τ (X.d x ⊗ₜ m + x ⊗ₜ M.d m) := by
    obtain ⟨a, rfl⟩ := e.surjective x
    rw [he, hX.d_smul, map_add, hτ, hτ, hτ, Mod.twistD_apply, M.leibniz, add_smul, mul_smul]
    abel
  have hdeg (x : X.carrier) (m : M.carrier) (i j : ℤ) (hx : x ∈ X.grading i)
      (hm : m ∈ M.grading j) : τ (x ⊗ₜ m) ∈ M.grading (i + j) := by
    obtain ⟨a, rfl⟩ := e.surjective x
    rw [he, hτ]
    exact M.smul_mem ((hX.mem_iff i a).1 hx) hm
  exact ⟨rfl, τ, hg, hker, fun x m => ⟨hact x m, hd x m, hdeg x m⟩⟩

end Checks.PDGBimodule
