import Canon.CategoryTheory.Monoidal.DualPairCategory
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Coevaluation
import Mathlib.Tactic.Linarith

universe u

namespace CategoryTheory

open MonoidalCategory
open scoped TensorProduct

namespace DualPairCategory

variable {k : Type u} [Field k]

/-- Every object of `DP_k` satisfies the source's Zorro move on `V`:
`(d ⊗ id_V) ∘ (id_V ⊗ b) = id_V`, with associator and unitors of `TensorProduct` explicit.
Catalogue: qt-def-category-of-dual-pairs-dp-k. -/
theorem zorro_left (P : DualPairCategory k) :
    (death P).rTensor P.left ∘ₗ (TensorProduct.assoc k P.left P.right P.left).symm.toLinearMap ∘ₗ
        (birth P).lTensor P.left =
      (TensorProduct.lid k P.left).symm.toLinearMap ∘ₗ (TensorProduct.rid k P.left).toLinearMap :=
  congrArg ModuleCat.Hom.hom (ExactPairing.coevaluation_evaluation P.right P.left)

/-- Every object of `DP_k` satisfies the source's Zorro move on `U`:
`(id_U ⊗ d) ∘ (b ⊗ id_U) = id_U`, with associator and unitors of `TensorProduct` explicit.
Catalogue: qt-def-category-of-dual-pairs-dp-k. -/
theorem zorro_right (P : DualPairCategory k) :
    (death P).lTensor P.right ∘ₗ (TensorProduct.assoc k P.right P.left P.right).toLinearMap ∘ₗ
        (birth P).rTensor P.right =
      (TensorProduct.rid k P.right).symm.toLinearMap ∘ₗ (TensorProduct.lid k P.right).toLinearMap :=
  congrArg ModuleCat.Hom.hom (ExactPairing.evaluation_coevaluation P.right P.left)

section ofZorro

variable (U V : Type u) [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  (b : k →ₗ[k] U ⊗[k] V) (d : V ⊗[k] U →ₗ[k] k)
  (hV : d.rTensor V ∘ₗ (TensorProduct.assoc k V U V).symm.toLinearMap ∘ₗ b.lTensor V =
    (TensorProduct.lid k V).symm.toLinearMap ∘ₗ (TensorProduct.rid k V).toLinearMap)
  (hU : d.lTensor U ∘ₗ (TensorProduct.assoc k U V U).toLinearMap ∘ₗ b.rTensor U =
    (TensorProduct.rid k U).symm.toLinearMap ∘ₗ (TensorProduct.lid k U).toLinearMap)

/-- The object presented by `(U, V, b, d)` has birth map `b`.
Catalogue: qt-def-category-of-dual-pairs-dp-k. -/
theorem birth_ofZorro : birth (ofZorro U V b d hV hU) = b := rfl

/-- The object presented by `(U, V, b, d)` has death map `d`.
Catalogue: qt-def-category-of-dual-pairs-dp-k. -/
theorem death_ofZorro : death (ofZorro U V b d hV hU) = d := rfl

end ofZorro

/-- A finite-dimensional `U` with `V = U*`, `b` the coevaluation and `d` the evaluation is
an object of `DP_k` (Mathlib's `contractLeft_assoc_coevaluation(')` are its Zorro moves), and its
death map is evaluation, `d(φ ⊗ x) = φ(x)`.
Catalogue: qt-def-category-of-dual-pairs-dp-k. -/
theorem death_ofZorro_dual_tmul (U : Type u) [AddCommGroup U] [Module k U]
    [FiniteDimensional k U] (φ : Module.Dual k U) (x : U) :
    death (ofZorro U (Module.Dual k U) (coevaluation k U) (contractLeft k U)
      (contractLeft_assoc_coevaluation k U) (contractLeft_assoc_coevaluation' k U)) (φ ⊗ₜ x) =
      φ x :=
  contractLeft_apply φ x

/-- Non-instance: a dual pair whose death map is zero has `V = 0` (the Zorro move on `V` would
factor `id_V` through zero); the pair `(k, k, b, 0)` is not an object of `DP_k`.
Catalogue: qt-def-category-of-dual-pairs-dp-k. -/
theorem subsingleton_left_of_death_eq_zero (P : DualPairCategory k) (h : death P = 0) :
    Subsingleton P.left := by
  have hz := zorro_left P
  rw [h, LinearMap.rTensor_zero, LinearMap.zero_comp] at hz
  have key : ∀ z : P.left, z = 0 := fun z => by
    have hz' := LinearMap.congr_fun hz (z ⊗ₜ (1 : k))
    simp only [LinearMap.zero_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.rid_tmul, one_smul, TensorProduct.lid_symm_apply] at hz'
    simpa using congrArg (TensorProduct.lid k P.left) hz'.symm
  exact ⟨fun x y => by rw [key x, key y]⟩

/-- Non-instance: on an object of `DP_ℚ` with `V ≠ 0`, the pair `(f, g) = (2 · id_U, 2 · id_V)` is
not a morphism, since `d ∘ (g ⊗ f) = 4 d ≠ d`.
Catalogue: qt-def-category-of-dual-pairs-dp-k. -/
theorem not_two_smul_hom (P : DualPairCategory ℚ) [Nontrivial P.left] (φ : P ⟶ P)
    (hl : (DualPair.Hom.left φ).hom = (2 : ℚ) • LinearMap.id)
    (hr : (DualPair.Hom.right φ).hom = (2 : ℚ) • LinearMap.id) : False := by
  have hev := congrArg ModuleCat.Hom.hom (DualPair.Hom.ev φ)
  have h0 : death P = 0 := by
    refine TensorProduct.ext' fun v u => ?_
    have h₁ : death P (TensorProduct.map ((2 : ℚ) • LinearMap.id) ((2 : ℚ) • LinearMap.id)
        (v ⊗ₜ u)) = death P (v ⊗ₜ u) := by
      have h₂ := LinearMap.congr_fun hev (v ⊗ₜ u)
      rw [ModuleCat.hom_comp, ModuleCat.hom_tensorHom, hl, hr] at h₂
      exact h₂
    rw [TensorProduct.map_tmul, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.id_apply, TensorProduct.smul_tmul_smul, map_smul, smul_eq_mul] at h₁
    rw [LinearMap.zero_apply]
    linarith
  obtain ⟨x, y, hxy⟩ := exists_pair_ne P.left
  exact hxy ((subsingleton_left_of_death_eq_zero P h0).elim x y)

end DualPairCategory

end CategoryTheory

namespace CategoryTheory

namespace DualPairCategory

open scoped TensorProduct

/-- Value: the object `(ℚ, ℚ, b, d)` of `DP_ℚ` with `b(1) = 1 ⊗ 1` and `d(v ⊗ u) = v u`
(`b = lid⁻¹`, `d = lid`; both Zorro moves checked on `1 ⊗ 1`) has birth `b(2) = 2 • (1 ⊗ 1)`
(`b(2) = 1 ⊗ 2` by construction; moving the scalar across `⊗` is the tensor relation).
Catalogue: qt-def-category-of-dual-pairs-dp-k. -/
theorem birth_ofZorro_rat_two :
    birth (ofZorro ℚ ℚ (TensorProduct.lid ℚ ℚ).symm.toLinearMap
      (TensorProduct.lid ℚ ℚ).toLinearMap
      (TensorProduct.ext (LinearMap.ext_ring (LinearMap.ext_ring (by simp))))
      (TensorProduct.ext (LinearMap.ext_ring (LinearMap.ext_ring (by simp)))))
      2 = (2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) := by
  change (TensorProduct.lid ℚ ℚ).symm (2 : ℚ) = _
  rw [TensorProduct.lid_symm_apply, ← TensorProduct.tmul_smul, smul_eq_mul, mul_one]

/-- Value: the object `(ℚ, ℚ, b, d)` of `DP_ℚ` with `b(1) = 1 ⊗ 1` and `d(v ⊗ u) = v u`
has death `d(1 ⊗ 1) = 1`.
Catalogue: qt-def-category-of-dual-pairs-dp-k. -/
theorem death_ofZorro_rat_one :
    death (ofZorro ℚ ℚ (TensorProduct.lid ℚ ℚ).symm.toLinearMap
      (TensorProduct.lid ℚ ℚ).toLinearMap
      (TensorProduct.ext (LinearMap.ext_ring (LinearMap.ext_ring (by simp))))
      (TensorProduct.ext (LinearMap.ext_ring (LinearMap.ext_ring (by simp)))))
      ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = 1 := by
  change TensorProduct.lid ℚ ℚ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = 1
  simp

end DualPairCategory

end CategoryTheory
