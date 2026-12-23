/-
The inverse of a universal R-matrix of a topological Hopf algebra, and its invariance under the
antipode.
-/
import Canon.Lemmas.Hadic.Truncation.RMatrix
import Canon.Lemmas.Hadic.Truncation.Separation

/-!
# The universal R-matrix and the antipode

Let `A` be a topological Hopf algebra over `k⟦X⟧` with antipode `S` and universal R-matrix `R`.
Then `R⁻¹ = (S ⊗̂ id)(R) = (id ⊗̂ S⁻¹)(R)` and `(S ⊗̂ S)(R) = R`.  The identities hold modulo every
power of `h = X`, where `A` is a Hopf algebra in the algebraic sense.

## Main results

* `Checks.HadicRMatrix.ringInverse_eq_antipode_id`: `R⁻¹ = (S ⊗̂ id)(R)`.
* `Checks.HadicRMatrix.ringInverse_eq_id_antipode_symm`: `R⁻¹ = (id ⊗̂ S⁻¹)(R)`.
* `Checks.HadicRMatrix.antipode_antipode`: `(S ⊗̂ S)(R) = R`.
-/

open PowerSeries TensorProduct Hadic

namespace Checks.HadicRMatrix

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

attribute [local instance] isAdicComplete_tensorProduct_truncatedSeries

/-- The reduction modulo `hⁿ` of `(f ⊗̂ g)(z)`, for linear maps `f` and `g`. -/
theorem tensorMk_completionLinearMap (n : ℕ) (f g : A →ₗ[k⟦X⟧] A) (z : completedTensor k A A) :
    Truncation.tensorMk k n A A (completionLinearMap k (TensorProduct.map f g) z) =
      TensorProduct.map (Truncation.map k n f) (Truncation.map k n g)
        (Truncation.tensorMk k n A A z) :=
  linearMap_comp_tensorHom_ext k n (Truncation.mk k A n) (Truncation.mk k A n)
    ((Truncation.tensorMk k n A A).toLinearMap ∘ₗ completionLinearMap k (TensorProduct.map f g))
    ((TensorProduct.map (Truncation.map k n f) (Truncation.map k n g)).restrictScalars k⟦X⟧)
    (fun a b => by
      rw [LinearMap.comp_apply, completionLinearMap_map_tmul, AlgHom.toLinearMap_apply,
        Truncation.tensorMk_tmul]
      rfl) z

variable [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
  {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A}

/-- A universal R-matrix is invariant under the antipode: `(S ⊗̂ S)(R) = R`. -/
theorem antipode_antipode (h : IsAntipode k Δ ε S) (hR : IsUniversalRMatrix k Δ R) :
    completionLinearMap k (TensorProduct.map S S) R = R :=
  Truncation.eq_of_forall_tensorMk_eq k fun n => by
    let := Truncation.hopfAlgebra k n h
    rw [tensorMk_completionLinearMap]
    exact (Truncation.isUniversalRMatrix_tensorMk k n h hR).map_antipode

/-- The inverse of a universal R-matrix is `(S ⊗̂ id)(R)`. -/
theorem ringInverse_eq_antipode_id (h : IsAntipode k Δ ε S) (hR : IsUniversalRMatrix k Δ R) :
    Ring.inverse R = completionLinearMap k (TensorProduct.map S LinearMap.id) R := by
  have key : completionLinearMap k (TensorProduct.map S LinearMap.id) R * R = 1 :=
    Truncation.eq_of_forall_tensorMk_eq k fun n => by
      let := Truncation.hopfAlgebra k n h
      have hid : Truncation.map k n (LinearMap.id : A →ₗ[k⟦X⟧] A) = LinearMap.id :=
        LinearMap.ext fun z => by
          obtain ⟨a, rfl⟩ := Truncation.mk_surjective k A n z
          rw [Truncation.map_mk, LinearMap.id_apply, LinearMap.id_apply]
      rw [map_mul, tensorMk_completionLinearMap, map_one, hid]
      exact (Truncation.isUniversalRMatrix_tensorMk k n h hR).antipode_rTensor_mul
  rw [(Ring.eq_mul_inverse_iff_mul_eq _ _ _ hR.isUnit).2 key, one_mul]

/-- The inverse of a universal R-matrix is `(id ⊗̂ S⁻¹)(R)`. -/
theorem ringInverse_eq_id_antipode_symm (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) :
    Ring.inverse R = completionLinearMap k (TensorProduct.map LinearMap.id
      (LinearEquiv.ofBijective S h.bijective).symm.toLinearMap) R := by
  have hc : completionLinearMap k (TensorProduct.map LinearMap.id
        (LinearEquiv.ofBijective S h.bijective).symm.toLinearMap) ∘ₗ
      completionLinearMap k (TensorProduct.map S S) =
        completionLinearMap k (TensorProduct.map S LinearMap.id) :=
    completedTensor_linearMap_ext k fun a b => by
      rw [LinearMap.comp_apply, completionLinearMap_map_tmul, completionLinearMap_map_tmul,
        completionLinearMap_map_tmul]
      congr 1
      exact (LinearEquiv.ofBijective S h.bijective).symm_apply_apply b
  rw [ringInverse_eq_antipode_id h hR, ← hc, LinearMap.comp_apply, antipode_antipode h hR]

end Checks.HadicRMatrix
