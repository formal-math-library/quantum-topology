/-
Tensor powers: the bracketing, and braids that permute the factors of a tensor.
-/
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.LinearAlgebra.TensorPower.Basic
import Canon.Lemmas.BraidRep.Basic

/-!
# Tensor powers and their factors

Powers that take each further factor on the right are isomorphic to those that take it on the left.
In the category of modules over a commutative ring the tensor power of an object is Mathlib's tensor
power, and a braid acts on it by permuting the factors.

## Main statements

* `ComplementaryLemmas.BraidFactors.nonempty_iso_tensorPow`.
* `ComplementaryLemmas.BraidFactors.exists_equiv_tensorPower`.
-/

noncomputable section

namespace ComplementaryLemmas.BraidFactors

open CategoryTheory MonoidalCategory TensorProduct BraidRep

universe v u

section Bracketing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (X : C)

/-- A factor may be moved from the right of a tensor power to its left. -/
def rotate : (n : ℕ) → (tensorPow X n ⊗ X ≅ X ⊗ tensorPow X n)
  | 0 => λ_ X ≪≫ (ρ_ X).symm
  | n + 1 => α_ X (tensorPow X n) X ≪≫ whiskerLeftIso X (rotate n)

/-- Objects that start with the unit and take each further factor on the right are isomorphic to the
tensor powers. -/
theorem nonempty_iso_tensorPow (T : ℕ → C) (h₀ : Nonempty (T 0 ≅ 𝟙_ C))
    (h : ∀ n, Nonempty (T (n + 1) ≅ T n ⊗ X)) (n : ℕ) : Nonempty (T n ≅ tensorPow X n) := by
  induction n with
  | zero => exact h₀
  | succ n ih => exact ⟨(h n).some ≪≫ whiskerRightIso ih.some X ≪≫ rotate X n⟩

end Bracketing

variable {k : Type u} [CommRing k] (V : ModuleCat.{u} k)

/-- The tensor `v₀ ⊗ (v₁ ⊗ (⋯ ⊗ 1))`. -/
def tensor : (n : ℕ) → (Fin n → V) → (tensorPow V n : ModuleCat.{u} k)
  | 0, _ => (1 : k)
  | n + 1, v => v 0 ⊗ₜ[k] tensor n (Fin.tail v)

theorem tensor_cons (n : ℕ) (a : V) (v : Fin n → V) :
    tensor V (n + 1) (Fin.cons a v) = a ⊗ₜ[k] tensor V n v := rfl

/-- A generator exchanges two neighbouring factors. -/
theorem gen_tensor : ∀ (n : ℕ) (i : Fin n) (v : Fin (n + 1) → V),
    (gen V n i).hom.hom (tensor V (n + 1) v) = tensor V (n + 1) (v ∘ Equiv.swap i.castSucc i.succ)
  | 0, i, _ => i.elim0
  | n + 1, i, v => by
    induction i using Fin.cases with
    | zero =>
      have h : v ∘ Equiv.swap (0 : Fin (n + 1)).castSucc (0 : Fin (n + 1)).succ =
          Fin.cons (v 1) (Fin.cons (v 0) (Fin.tail (Fin.tail v))) := by
        funext j
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
        · simp
        · simp
        · exact congrArg v (Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
            fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h))
      rw [h]
      rfl
    | succ i =>
      have h : v ∘ Equiv.swap i.castSucc.succ i.succ.succ =
          Fin.cons (v 0) (Fin.tail v ∘ Equiv.swap i.castSucc i.succ) := by
        funext j
        refine Fin.cases ?_ (fun j => ?_) j
        · exact congrArg v (Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm
            (Fin.succ_ne_zero _).symm)
        · exact congrArg v ((Fin.succ_injective (n + 1)).swap_apply i.castSucc i.succ j)
      change _ = tensor V (n + 2) (v ∘ Equiv.swap i.castSucc.succ i.succ.succ)
      rw [h, tensor_cons, ← gen_tensor n i]
      rfl

/-- A braid moves the factor in position `i` to the position that its permutation gives to `i`. -/
theorem rep_tensor (n : ℕ) (b : Braid.BraidGroup n) (v : Fin n → V) :
    (rep V n b).hom.hom (tensor V n v) = tensor V n (v ∘ (Braid.BraidGroup.toPerm n b).symm) := by
  have hb : b ∈ Subgroup.closure (Set.range (Braid.BraidGroup.σ (n := n))) := by
    rw [Braid.BraidGroup.closure_range_σ]
    exact Subgroup.mem_top b
  induction hb using Subgroup.closure_induction generalizing v with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    cases n with
    | zero => exact i.elim0
    | succ n =>
      rw [rep_σ V n i, gen_tensor, Braid.BraidGroup.toPerm_σ_eq_swap]
      rfl
  | one =>
    rw [map_one, map_one]
    rfl
  | mul a b _ _ ha hb =>
    rw [map_mul, map_mul]
    change (rep V n a).hom.hom ((rep V n b).hom.hom (tensor V n v)) = _
    rw [hb, ha]
    rfl
  | inv a _ ha =>
    have h := ha (v ∘ Braid.BraidGroup.toPerm n a)
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at h
    rw [map_inv, map_inv, ← h]
    exact congrArg (fun f => f.hom (tensor V n (v ∘ Braid.BraidGroup.toPerm n a)))
      (rep V n a).hom_inv_id

/-- In the category of modules over a commutative ring the tensor power of an object is Mathlib's
tensor power, and a braid acts on it through its permutation of the factors. -/
theorem exists_equiv_tensorPower (n : ℕ) :
    ∃ e : (tensorPow V n : ModuleCat.{u} k) ≃ₗ[k] ⨂[k]^n V, ∀ (b : Braid.BraidGroup n)
      (x : (tensorPow V n : ModuleCat.{u} k)), e ((rep V n b).hom.hom x) =
        PiTensorProduct.reindex k (fun _ => V) (Braid.BraidGroup.toPerm n b) (e x) := by
  have h : ∃ e : (tensorPow V n : ModuleCat.{u} k) ≃ₗ[k] ⨂[k]^n V,
      ∀ v, e (tensor V n v) = PiTensorProduct.tprod k v := by
    induction n with
    | zero =>
      exact ⟨(PiTensorProduct.isEmptyEquiv (Fin 0)).symm, fun v =>
        ((PiTensorProduct.isEmptyEquiv (R := k) (s := fun _ : Fin 0 => V) (Fin 0)).symm_apply_eq
          (x := (1 : k))).2 (PiTensorProduct.isEmptyEquiv_apply_tprod (Fin 0) v).symm⟩
    | succ n ih =>
      obtain ⟨e, he⟩ := ih
      refine ⟨TensorProduct.congr
        (PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : Fin 1 => V) 0).symm e ≪≫ₗ
          TensorPower.mulEquiv ≪≫ₗ TensorPower.cast k V (Nat.add_comm 1 n), fun v => ?_⟩
      change TensorPower.cast k V _ (TensorPower.mulEquiv
        ((PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : Fin 1 => V) 0).symm (v 0) ⊗ₜ[k]
          e (tensor V n (Fin.tail v)))) = _
      rw [he, PiTensorProduct.subsingletonEquiv_symm_apply', ← TensorPower.gMul_def,
        TensorPower.tprod_mul_tprod, TensorPower.cast_tprod, Fin.append_left_eq_cons]
      exact congrArg _ (Fin.cons_self_tail v)
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun b x => ?_⟩
  have hl : e.toLinearMap ∘ₗ (rep V n b).hom.hom ∘ₗ e.symm.toLinearMap =
      (PiTensorProduct.reindex k (fun _ => V) (Braid.BraidGroup.toPerm n b)).toLinearMap := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    change e ((rep V n b).hom.hom (e.symm (PiTensorProduct.tprod k v))) =
      PiTensorProduct.reindex k (fun _ => V) _ (PiTensorProduct.tprod k v)
    rw [← he, e.symm_apply_apply, rep_tensor, he, he, PiTensorProduct.reindex_tprod]
    rfl
  have := LinearMap.congr_fun hl (e x)
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    e.symm_apply_apply] at this

end ComplementaryLemmas.BraidFactors
