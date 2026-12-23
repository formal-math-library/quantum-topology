import Canon.Algebra.MonoidAlgebra.FoxDerivation
import Canon.Alexander.FoxCalculus
import Canon.Lemmas.Alexander.FoxCalculus
import Canon.Lemmas.Algebra.GroupRingCoeffSum
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Tests for `MonoidAlgebra.foxDerivationSubmodule`

* Laws: a Fox derivation kills `1` and the scalars, and on group elements it is a crossed
  homomorphism, `D (a b) = D a + a · D b`, `D (a⁻¹) = -a⁻¹ · D a`; conversely a linear map that is
  a crossed homomorphism on the group elements is a Fox derivation.
* Examples: the principal derivations `u ↦ (u - ε u) · w`; the free derivatives `∂/∂x_j` of the
  integral group ring of a free group, with the values `(∂/∂B)(A B) = A` and `(∂/∂A)(B A) = B`
  on the free group on `A`, `B`.
* Structure: right multiples of Fox derivations are Fox derivations; on a free group a Fox
  derivation is determined by its values on the generators, these values are arbitrary, and
  `D u = ∑ j, (∂u/∂x_j) · D x_j`.
* Non-examples: the identity and the augmentation are no Fox derivations; the trivial group has
  only the zero derivation.
-/

namespace FoxDerivationSubmoduleSanity

open MonoidAlgebra

section Laws

variable {k G : Type*} [CommRing k] [Group G]
  {D : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G}

/-- A Fox derivation kills `1`. -/
theorem apply_one (hD : D ∈ foxDerivationSubmodule k G) : D 1 = 0 := by
  have h := hD 1 1
  rw [mul_one, sum_coeff_one, one_smul, one_mul] at h
  exact left_eq_add.mp h

/-- A Fox derivation kills the scalars. -/
theorem apply_algebraMap (hD : D ∈ foxDerivationSubmodule k G) (c : k) :
    D (algebraMap k (MonoidAlgebra k G) c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, apply_one hD, smul_zero]

/-- On group elements the rule of a Fox derivation reads `D (a b) = D a + a · D b`: its
restriction to the group is a crossed homomorphism for the action by left multiplication. -/
theorem apply_of_mul (hD : D ∈ foxDerivationSubmodule k G) (a b : G) :
    D (of k G (a * b)) = D (of k G a) + of k G a * D (of k G b) := by
  have h := hD (of k G a) (of k G b)
  rw [sum_coeff_of, one_smul, ← _root_.map_mul] at h
  exact h

/-- The value of a Fox derivation on an inverse: `D (a⁻¹) = -a⁻¹ · D a`. -/
theorem apply_of_inv (hD : D ∈ foxDerivationSubmodule k G) (a : G) :
    D (of k G a⁻¹) = -(of k G a⁻¹ * D (of k G a)) := by
  have h := apply_of_mul hD a⁻¹ a
  rw [inv_mul_cancel, _root_.map_one, apply_one hD] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- A linear map that is a crossed homomorphism on the group elements is a Fox derivation. -/
theorem mem_of_forall_apply_of_mul
    (h : ∀ a b : G, D (of k G (a * b)) = D (of k G a) + of k G a * D (of k G b)) :
    D ∈ foxDerivationSubmodule k G := by
  intro u v
  induction v using MonoidAlgebra.induction_on with
  | of b =>
    rw [sum_coeff_of, one_smul]
    induction u using MonoidAlgebra.induction_on with
    | of a => rw [← _root_.map_mul, h]
    | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, add_mul]; abel
    | smul r x hx => rw [smul_mul_assoc, map_smul, map_smul, hx, smul_add, smul_mul_assoc]
  | add x y hx hy =>
    rw [mul_add, map_add, map_add, hx, hy, sum_coeff_add, add_smul, mul_add]
    abel
  | smul r x hx =>
    rw [mul_smul_comm, map_smul, map_smul, hx, sum_coeff_smul, smul_add, mul_smul, mul_smul_comm]

/-- Right multiples of a Fox derivation are Fox derivations: the Fox derivations form a right
module over the group ring. -/
theorem mulRight_comp_mem (hD : D ∈ foxDerivationSubmodule k G) (w : MonoidAlgebra k G) :
    LinearMap.mulRight k w ∘ₗ D ∈ foxDerivationSubmodule k G := by
  intro u v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
    LinearMap.mulRight_apply, LinearMap.mulRight_apply, hD u v, add_mul, smul_mul_assoc, mul_assoc]

/-- The principal Fox derivations: for every `w` the map `u ↦ (u - ε u) · w` is a Fox
derivation. -/
theorem exists_principal (w : MonoidAlgebra k G) :
    ∃ D ∈ foxDerivationSubmodule k G,
      ∀ u : MonoidAlgebra k G, D u = (u - (u.coeff.sum fun _ c => c) • 1) * w := by
  have key : ∀ u : MonoidAlgebra k G,
      (LinearMap.mulRight k w ∘ₗ (LinearMap.id - Algebra.linearMap k (MonoidAlgebra k G) ∘ₗ
        (MonoidAlgebra.lift k k G 1).toLinearMap)) u =
        (u - (u.coeff.sum fun _ c => c) • 1) * w := by
    intro u
    rw [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, Algebra.linearMap_apply, AlgHom.toLinearMap_apply,
      Algebra.algebraMap_eq_smul_one, sum_coeff_eq_lift]
  refine ⟨_, fun u v => ?_, key⟩
  rw [key, key, key, sum_coeff_mul]
  simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_assoc,
    mul_smul]
  module

/-- The identity is no Fox derivation. -/
theorem id_notMem [Nontrivial k] :
    (LinearMap.id : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G) ∉ foxDerivationSubmodule k G :=
  fun h => one_ne_zero (apply_one h)

/-- The augmentation `u ↦ ε u · 1` is no Fox derivation. -/
theorem augmentation_notMem [Nontrivial k] :
    Algebra.linearMap k (MonoidAlgebra k G) ∘ₗ (MonoidAlgebra.lift k k G 1).toLinearMap ∉
      foxDerivationSubmodule k G := by
  intro h
  have h1 := apply_one h
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, _root_.map_one, Algebra.linearMap_apply,
    _root_.map_one] at h1
  exact one_ne_zero h1

/-- The group ring of the trivial group has no Fox derivation but zero. -/
theorem eq_bot_of_subsingleton [Subsingleton G] : foxDerivationSubmodule k G = ⊥ := by
  rw [eq_bot_iff]
  intro D hD
  rw [Submodule.mem_bot]
  refine LinearMap.ext fun u => ?_
  rw [LinearMap.zero_apply]
  induction u using MonoidAlgebra.induction_on with
  | of g => rw [Subsingleton.elim g 1, _root_.map_one, apply_one hD]
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x hx => rw [map_smul, hx, smul_zero]

end Laws

section Free

variable {α : Type*}

/-- On a free group a Fox derivation is determined by its values on the generators. -/
theorem ext_of_generators {k : Type*} [CommRing k]
    {D₁ D₂ : MonoidAlgebra k (FreeGroup α) →ₗ[k] MonoidAlgebra k (FreeGroup α)}
    (h₁ : D₁ ∈ foxDerivationSubmodule k (FreeGroup α))
    (h₂ : D₂ ∈ foxDerivationSubmodule k (FreeGroup α))
    (h : ∀ a : α, D₁ (of k (FreeGroup α) (FreeGroup.of a)) =
      D₂ (of k (FreeGroup α) (FreeGroup.of a))) : D₁ = D₂ := by
  have hgrp : ∀ w : FreeGroup α, D₁ (of k (FreeGroup α) w) = D₂ (of k (FreeGroup α) w) := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 => rw [_root_.map_one, apply_one h₁, apply_one h₂]
    | of a => exact h a
    | inv_of a ih => rw [apply_of_inv h₁, apply_of_inv h₂, ih]
    | mul x y ihx ihy => rw [apply_of_mul h₁, apply_of_mul h₂, ihx, ihy]
  refine LinearMap.ext fun u => ?_
  induction u using MonoidAlgebra.induction_on with
  | of w => exact hgrp w
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul r x hx => rw [map_smul, map_smul, hx]

variable [DecidableEq α]

/-- The example of the source: the free derivative `∂/∂x_j` of the integral group ring of a free
group is a Fox derivation. -/
theorem foxDerivativeB_mem (j : α) :
    FreeGroup.foxDerivativeB j ∈ foxDerivationSubmodule ℤ (FreeGroup α) :=
  fun u v => FreeGroup.foxDerivative_mul j u v

/-- On the free group on `x_1, …, x_n` the Fox derivations form a free right module on the free
derivatives: `D u = ∑ j, (∂u/∂x_j) · D x_j`. -/
theorem apply_eq_sum_foxDerivativeB [Fintype α]
    {D : MonoidAlgebra ℤ (FreeGroup α) →ₗ[ℤ] MonoidAlgebra ℤ (FreeGroup α)}
    (hD : D ∈ foxDerivationSubmodule ℤ (FreeGroup α)) (u : MonoidAlgebra ℤ (FreeGroup α)) :
    D u = ∑ j, FreeGroup.foxDerivativeB j u * D (of ℤ (FreeGroup α) (FreeGroup.of j)) :=
  FreeGroup.eq_sum_foxDerivative_mul D (fun a b => apply_of_mul hD a b) u

/-- On the free group on `x_1, …, x_n` there is exactly one Fox derivation with prescribed
values on the generators. -/
theorem existsUnique_apply_generators [Fintype α] (w : α → MonoidAlgebra ℤ (FreeGroup α)) :
    ∃! D : MonoidAlgebra ℤ (FreeGroup α) →ₗ[ℤ] MonoidAlgebra ℤ (FreeGroup α),
      D ∈ foxDerivationSubmodule ℤ (FreeGroup α) ∧
        ∀ a : α, D (of ℤ (FreeGroup α) (FreeGroup.of a)) = w a := by
  have hmem : ∑ j, LinearMap.mulRight ℤ (w j) ∘ₗ FreeGroup.foxDerivativeB j ∈
      foxDerivationSubmodule ℤ (FreeGroup α) :=
    Submodule.sum_mem _ fun j _ => mulRight_comp_mem (foxDerivativeB_mem j) (w j)
  have hval : ∀ a : α, (∑ j, LinearMap.mulRight ℤ (w j) ∘ₗ FreeGroup.foxDerivativeB j)
      (of ℤ (FreeGroup α) (FreeGroup.of a)) = w a := by
    intro a
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
      FreeGroup.foxDerivative_of_of, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ a)]
  refine ⟨_, ⟨hmem, hval⟩, ?_⟩
  rintro D ⟨hD, hDw⟩
  exact ext_of_generators hD hmem fun a => by rw [hDw a, hval a]

/-- A value of the source: on the free group on `A`, `B` there is a Fox derivation with
`D A = 0`, `D B = 1`, namely `∂/∂B`, and it has `D (A B) = A`. -/
theorem exists_apply_of_mul_eq_of :
    ∃ D ∈ foxDerivationSubmodule ℤ (FreeGroup (Fin 2)),
      D (of ℤ (FreeGroup (Fin 2)) (FreeGroup.of 0)) = 0 ∧
        D (of ℤ (FreeGroup (Fin 2)) (FreeGroup.of 1)) = 1 ∧
          D (of ℤ (FreeGroup (Fin 2)) (FreeGroup.of 0 * FreeGroup.of 1)) =
            of ℤ (FreeGroup (Fin 2)) (FreeGroup.of 0) := by
  refine ⟨FreeGroup.foxDerivativeB 1, foxDerivativeB_mem 1, ?_, ?_, ?_⟩
  · rw [FreeGroup.foxDerivative_of_of, if_neg (by decide)]
  · rw [FreeGroup.foxDerivative_of_of, if_pos rfl]
  · rw [FreeGroup.foxDerivative_of_mul, FreeGroup.foxDerivative_of_of,
      FreeGroup.foxDerivative_of_of, if_neg (by decide), if_pos rfl, zero_add, mul_one]

/-- The side of the rule: on the free group on `A`, `B` there is a Fox derivation with `D A = 1`,
`D B = 0`, namely `∂/∂A`, and it has `D (B A) = B`, the group ring acting on the left. -/
theorem exists_apply_of_mul_eq_of_left :
    ∃ D ∈ foxDerivationSubmodule ℤ (FreeGroup (Fin 2)),
      D (of ℤ (FreeGroup (Fin 2)) (FreeGroup.of 0)) = 1 ∧
        D (of ℤ (FreeGroup (Fin 2)) (FreeGroup.of 1)) = 0 ∧
          D (of ℤ (FreeGroup (Fin 2)) (FreeGroup.of 1 * FreeGroup.of 0)) =
            of ℤ (FreeGroup (Fin 2)) (FreeGroup.of 1) := by
  refine ⟨FreeGroup.foxDerivativeB 0, foxDerivativeB_mem 0, ?_, ?_, ?_⟩
  · rw [FreeGroup.foxDerivative_of_of, if_pos rfl]
  · rw [FreeGroup.foxDerivative_of_of, if_neg (by decide)]
  · rw [FreeGroup.foxDerivative_of_mul, FreeGroup.foxDerivative_of_of,
      FreeGroup.foxDerivative_of_of, if_neg (by decide), if_pos rfl, zero_add, mul_one]

end Free

end FoxDerivationSubmoduleSanity
