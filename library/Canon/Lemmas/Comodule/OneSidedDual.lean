/-
Finite-dimensional comodules that have duals on one side only.
-/
import Canon.Lemmas.Comodule.Abelian
import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.Hopf.TakeuchiHopf
import Canon.Lemmas.TensorCat.LengthFunction
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Duals on one side only

Over every Hopf algebra a finite-dimensional comodule has a right dual
(`FDComod.nonempty_hasRightDual`). It has a left dual only if the transpose of its matrix of
coefficients is invertible. In Takeuchi's Hopf algebra this fails for the first matrix of
generators. So the finite-dimensional comodules over that Hopf algebra are a monoidal category in
which every object has a right dual, but not a rigid one.

## Main results

* `FDComod.induction_simple_extension`: every finite-dimensional comodule is built from a zero
  object by finitely many extensions by simple comodules.
* `FDComod.isUnit_transpose_of_exactPairing`: if the comodule of a matrix has a left dual, then the
  transpose of the matrix is invertible.
* `FDComod.exists_isEmpty_exactPairing`: a comodule over Takeuchi's Hopf algebra with no left dual.
-/

open scoped TensorProduct Matrix

open CategoryTheory MonoidalCategory Limits

universe u v

namespace FDComod

section Coalgebra

variable {k : Type u} {A : Type v} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- Induction along extensions by simple comodules: a property that holds for zero objects, and
passes from `X` to `Y` whenever `i : X ⟶ Y` is a monomorphism with a cokernel `p : Y ⟶ Z` onto a
simple comodule, holds for every finite-dimensional comodule. -/
theorem induction_simple_extension {P : FDComod k A → Prop} (zero : ∀ X, IsZero X → P X)
    (step : ∀ {X Y Z : FDComod k A} (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0), Mono i →
      Nonempty (IsColimit (CokernelCofork.ofπ p w)) → P X → Simple Z → P Y)
    (X : FDComod k A) : P X := by
  refine TensorCat.induction_simple_extension_of_lengthFunction
    (fun X : FDComod k A => Module.finrank k X) (fun X h => ?_)
    (fun _ hS => finrank_of_shortExact hS) zero step X
  have : Subsingleton X := Module.finrank_zero_iff.1 h
  exact (IsZero.iff_id_eq_zero X).2 (hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _))

end Coalgebra

section Bialgebra

variable {k : Type u} {A : Type v} [Field k] [Semiring A] [Bialgebra k A] {d : ℕ}

/-- If the comodule of a matrix of coefficients has a left dual, then the transpose of the matrix is
invertible: its inverse is the matrix of the left dual in the dual basis. -/
theorem isUnit_transpose_of_exactPairing {c : Fin d → Fin d → A} (hc : IsComatrix (k := k) c)
    (Y : FDComod k A) [ExactPairing Y (ofMatrix c hc)] : IsUnit (Matrix.of c)ᵀ := by
  let η : k →ₗ[k] Y ⊗[k] (Fin d → k) := Hom.toLinearMap (η_ Y (ofMatrix c hc))
  let ε : (Fin d → k) ⊗[k] Y →ₗ[k] k := Hom.toLinearMap (ε_ Y (ofMatrix c hc))
  obtain ⟨w, hw⟩ := TensorProduct.eq_repr_basis_right (Pi.basisFun k (Fin d)) (η 1)
  simp only [Finsupp.sum_fintype, TensorProduct.zero_tmul, implies_true, Pi.basisFun_apply] at hw
  have h1 : ∀ i j : Fin d, ε (Pi.single i 1 ⊗ₜ w j) = if i = j then 1 else 0 := by
    intro i j
    have h := LinearMap.congr_fun (congrArg Hom.toLinearMap
      (ExactPairing.coevaluation_evaluation Y (ofMatrix c hc))) (Pi.single i (1 : k) ⊗ₜ[k] (1 : k))
    change ε.rTensor (Fin d → k) ((TensorProduct.assoc k (Fin d → k) Y (Fin d → k)).symm
      (Pi.single i (1 : k) ⊗ₜ[k] η 1)) = (TensorProduct.lid k (Fin d → k)).symm
        (TensorProduct.rid k (Fin d → k) (Pi.single i (1 : k) ⊗ₜ[k] (1 : k))) at h
    rw [← hw] at h
    have h' := congrArg (fun t => TensorProduct.lid k (Fin d → k) t j) h
    simpa [TensorProduct.tmul_sum, Pi.single_apply, eq_comm] using h'
  have h2 : ∀ y : Y, ∑ i, ε (Pi.single i 1 ⊗ₜ y) • w i = y := by
    intro y
    have h := LinearMap.congr_fun (congrArg Hom.toLinearMap
      (ExactPairing.evaluation_coevaluation Y (ofMatrix c hc))) ((1 : k) ⊗ₜ[k] y)
    change ε.lTensor Y (TensorProduct.assoc k Y (Fin d → k) Y (η 1 ⊗ₜ[k] y)) =
      (TensorProduct.rid k Y).symm (TensorProduct.lid k Y ((1 : k) ⊗ₜ[k] y)) at h
    rw [← hw] at h
    have h' := congrArg (TensorProduct.rid k Y) h
    simpa [TensorProduct.sum_tmul] using h'
  let Φ : Fin d → Y ⊗[k] A →ₗ[k] A := fun i => (TensorProduct.lid k A).toLinearMap ∘ₗ
    (ε ∘ₗ TensorProduct.mk k (Fin d → k) Y (Pi.single i 1)).rTensor A
  have h3 : ∀ t : Y ⊗[k] A, ∑ i, w i ⊗ₜ[k] Φ i t = t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul y a =>
      simp only [Φ, LinearMap.comp_apply, LinearMap.rTensor_tmul, TensorProduct.mk_apply,
        LinearEquiv.coe_coe, TensorProduct.lid_tmul, ← TensorProduct.smul_tmul,
        ← TensorProduct.sum_tmul, h2]
    | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hs, ht]
  let c' : Matrix (Fin d) (Fin d) A := Matrix.of fun i j => Φ i (Y.coact (w j))
  have hc' : ∀ j, Y.coact (w j) = ∑ i, w i ⊗ₜ[k] c' i j := fun j => (h3 _).symm
  refine ⟨⟨_, c', ?_, ?_⟩, rfl⟩
  · ext a b
    have h := Hom.comm_apply (ε_ Y (ofMatrix c hc)) (Pi.single a (1 : k) ⊗ₜ[k] w b)
    change ε (Pi.single a (1 : k) ⊗ₜ[k] w b) ⊗ₜ[k] (1 : A) = ε.rTensor A
      (mulTensor k (Fin d → k) Y A (matrixCoact c (Pi.single a (1 : k)) ⊗ₜ[k]
        Y.coact (w b))) at h
    rw [matrixCoact_single, hc'] at h
    have h' := congrArg (TensorProduct.lid k A) h
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, mulTensor_tmul,
      LinearMap.rTensor_tmul, TensorProduct.lid_tmul, h1, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h'
    exact h'.symm
  · ext a b
    have h := Hom.comm_apply (η_ Y (ofMatrix c hc)) (1 : k)
    change mulTensor k Y (Fin d → k) A (TensorProduct.map Y.coact (matrixCoact c) (η 1)) =
      η.rTensor A ((1 : k) ⊗ₜ[k] (1 : A)) at h
    rw [LinearMap.rTensor_tmul, ← hw] at h
    let ψ : Y ⊗[k] (Fin d → k) →ₗ[k] k := (TensorProduct.lid k k).toLinearMap ∘ₗ
      TensorProduct.map (ε ∘ₗ TensorProduct.mk k (Fin d → k) Y (Pi.single a 1)) (LinearMap.proj b)
    have hψ : ∀ i j, ψ (w i ⊗ₜ Pi.single j 1) = if a = i then if b = j then 1 else 0 else 0 :=
      fun i j => by
        simp only [ψ, LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.mk_apply, h1,
          LinearEquiv.coe_coe, TensorProduct.lid_tmul, LinearMap.proj_apply, Pi.single_apply,
          ite_smul, one_smul, zero_smul]
    have h' := congrArg (fun t => TensorProduct.lid k A (ψ.rTensor A t)) h
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, TensorProduct.map_tmul,
      hc', matrixCoact_single, mulTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      hψ, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [eq_comm] using h'

end Bialgebra

/-- A finite-dimensional comodule with no left dual: the first matrix of generators of Takeuchi's
Hopf algebra is a matrix of coefficients, and its transpose is not invertible. -/
theorem exists_isEmpty_exactPairing (k : Type u) [Field k] [CharZero k] :
    ∃ X : FDComod k (TakeuchiHopf k 0), ∀ Y, IsEmpty (ExactPairing Y X) := by
  have hc : IsComatrix (k := k) (TakeuchiHopf.gen k 0 0) :=
    ⟨TakeuchiHopf.comul_gen k 0 0, fun i j =>
      (TakeuchiHopf.counit_gen k 0 0 i j).trans (Matrix.one_apply)⟩
  refine ⟨ofMatrix (TakeuchiHopf.gen k 0 0) hc, fun Y => ⟨fun p => ?_⟩⟩
  exact TakeuchiHopf.not_isUnit_transpose_gen k (map_zero _)
    (@isUnit_transpose_of_exactPairing _ _ _ _ _ _ _ hc Y p)

end FDComod
