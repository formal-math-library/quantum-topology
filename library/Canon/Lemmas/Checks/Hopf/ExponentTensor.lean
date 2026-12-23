/-
The exponent of a representation is the order of the canonical tensor of the bialgebra and its dual.
-/
import Canon.Hopf.Dual
import Canon.RingTheory.HopfAlgebra.SweedlerPower
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# The exponent as the order of the canonical tensor

Let `A` be a bialgebra with a finite basis `b` and `b*` the dual basis of the dual algebra `A*`.
The tensor `t = ∑ bᵢ ⊗ bᵢ*` acts on `V ⊗ A*` for every representation `V` of `A`: the first factor
by the representation, the second by left multiplication.

* `Checks.HopfExponent.tensorAction b ρ`: this endomorphism of `V ⊗ A*`.
* `Checks.HopfExponent.tensorAction_pow_tmul`: its `n`-th power is the action of `∑ bᵢ^[n] ⊗ bᵢ*`,
  with the Sweedler powers of the basis.
* `Checks.HopfExponent.orderOf_tensorAction`: its order is the exponent of the representation.
* `Checks.HopfExponent.orderOf_tensorAction_lmul`: on `A ⊗ A*` its order is the exponent of `A`.
-/

open Coalgebra TensorProduct WithConv

namespace Checks.HopfExponent

variable {R A V ι : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A] [AddCommMonoid V]
  [Module R V] (b : Module.Basis ι R A)

/-- The element `bᵢ*` of the dual algebra: the `i`-th coordinate with respect to the basis. -/
noncomputable def coordinate (i : ι) : Hopf.Dual R A :=
  (Hopf.Dual.linearEquiv R A).symm (b.coord i)

variable [Fintype ι]

/-- A linear form is the combination of the coordinates with its values on the basis. -/
theorem sum_apply_smul_coordinate (φ : Hopf.Dual R A) : ∑ i, φ (b i) • coordinate b i = φ := by
  classical
  refine (Hopf.Dual.linearEquiv R A).injective (b.ext fun j => ?_)
  simp [coordinate, Finsupp.single_apply]
  rfl

/-- The product of two linear maps on a tensor, by coordinates. -/
theorem sum_coord_smul (f g : A →ₗ[R] A) (z : A ⊗[R] A) :
    ∑ i, ∑ j, LinearMap.mul' R R (TensorProduct.map (b.coord i) (b.coord j) z) •
      (f (b i) * g (b j)) = LinearMap.mul' R A (TensorProduct.map f g z) := by
  induction z with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_smul, Finset.sum_add_distrib, hx, hy]
  | tmul x y =>
    have hf := congrArg f (b.sum_repr x)
    have hg := congrArg g (b.sum_repr y)
    simp only [map_sum, map_smul] at hf hg
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, Module.Basis.coord_apply]
    rw [← hf, ← hg, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [smul_mul_smul_comm]

/-- The action of the tensor `t = ∑ bᵢ ⊗ bᵢ*` on `V ⊗ A*`: the sum of the products of the action of
`bᵢ` on `V` with the left multiplication by `bᵢ*`. -/
noncomputable def tensorAction (ρ : A →ₐ[R] Module.End R V) :
    Module.End R (V ⊗[R] Hopf.Dual R A) :=
  ∑ i, TensorProduct.map (ρ (b i)) (LinearMap.mulLeft R (coordinate b i))

/-- The action of the tensor `t` on `v ⊗ φ`. -/
theorem tensorAction_tmul (ρ : A →ₐ[R] Module.End R V) (v : V) (φ : Hopf.Dual R A) :
    tensorAction b ρ (v ⊗ₜ φ) = ∑ i, ρ (b i) v ⊗ₜ (coordinate b i * φ) := by
  simp [tensorAction]

/-- The powers of `t` in `A ⊗ A*` are made of the Sweedler powers of the basis. -/
theorem sum_mul_tmul (n : ℕ) :
    ∑ i, ∑ j, (b i * Hopf.sweedlerPower R A n (b j)) ⊗ₜ[R] (coordinate b i * coordinate b j) =
      ∑ k, Hopf.sweedlerPower R A (n + 1) (b k) ⊗ₜ[R] coordinate b k := by
  have h (i j : ι) : (b i * Hopf.sweedlerPower R A n (b j)) ⊗ₜ[R]
      (coordinate b i * coordinate b j) = ∑ k, ((coordinate b i * coordinate b j) (b k) •
        (b i * Hopf.sweedlerPower R A n (b j))) ⊗ₜ[R] coordinate b k := by
    conv_lhs => rw [← sum_apply_smul_coordinate b (coordinate b i * coordinate b j),
      TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun k _ => (TensorProduct.smul_tmul _ _ _).symm
  simp only [h]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [← TensorProduct.sum_tmul]
  congr 1
  refine (sum_coord_smul b LinearMap.id (Hopf.sweedlerPower R A n) (comul (b k))).trans ?_
  rw [Hopf.sweedlerPower, Hopf.sweedlerPower, pow_succ']
  rfl

/-- **The powers of the tensor `t`** on `V ⊗ A*` act by the Sweedler powers of the basis. -/
theorem tensorAction_pow_tmul (ρ : A →ₐ[R] Module.End R V) (n : ℕ) (v : V) (φ : Hopf.Dual R A) :
    (tensorAction b ρ ^ n) (v ⊗ₜ φ) =
      ∑ i, ρ (Hopf.sweedlerPower R A n (b i)) v ⊗ₜ (coordinate b i * φ) := by
  induction n with
  | zero =>
    have h0 (i : ι) : ρ (Hopf.sweedlerPower R A 0 (b i)) v ⊗ₜ[R] (coordinate b i * φ) =
        v ⊗ₜ ((1 : Hopf.Dual R A) (b i) • coordinate b i * φ) := by
      have h1 : Hopf.sweedlerPower R A 0 (b i) = algebraMap R A (counit (R := R) (b i)) := rfl
      rw [h1, AlgHom.commutes, Module.algebraMap_end_apply, TensorProduct.smul_tmul, smul_mul_assoc]
      rfl
    rw [Finset.sum_congr rfl fun i _ => h0 i, ← TensorProduct.tmul_sum, ← Finset.sum_mul,
      sum_apply_smul_coordinate, one_mul, pow_zero, Module.End.one_apply]
  | succ n ih =>
    have key := congrArg (TensorProduct.map (LinearMap.applyₗ v ∘ₗ ρ.toLinearMap)
      (LinearMap.mulRight R φ)) (sum_mul_tmul b n)
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.applyₗ_apply_apply, LinearMap.mulRight_apply, map_mul, Module.End.mul_apply,
      mul_assoc] at key
    rw [pow_succ', Module.End.mul_apply, ih, map_sum, ← key, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => tensorAction_tmul b ρ _ _

/-- A power of the tensor `t` is the identity of `V ⊗ A*` exactly when the Sweedler powers of that
index act on `V` by the counit. -/
theorem tensorAction_pow_eq_one_iff (ρ : A →ₐ[R] Module.End R V) (n : ℕ) :
    tensorAction b ρ ^ n = 1 ↔
      ∀ (h : A) (v : V), ρ (Hopf.sweedlerPower R A n h) v = counit (R := R) h • v := by
  constructor
  · intro h a v
    have h1 := congrArg (TensorProduct.rid R V ∘ LinearMap.lTensor V
      (LinearMap.applyₗ a ∘ₗ (Hopf.Dual.linearEquiv R A).toLinearMap))
      ((tensorAction_pow_tmul b ρ n v 1).symm.trans (LinearMap.congr_fun h _))
    have h2 := congrArg (fun x => ρ (Hopf.sweedlerPower R A n x) v) (b.sum_repr a)
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] at h2
    simp only [Function.comp_apply, map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      mul_one, Module.End.one_apply] at h1
    exact h2.symm.trans h1
  · intro h
    refine TensorProduct.ext' fun v φ => ?_
    have h0 (x : A) : ρ (Hopf.sweedlerPower R A 0 x) v = counit (R := R) x • v :=
      LinearMap.congr_fun (ρ.commutes (counit (R := R) x)) v
    rw [tensorAction_pow_tmul]
    simp only [h, ← h0]
    rw [← tensorAction_pow_tmul, pow_zero]

/-- **The order of the tensor `t` on `V ⊗ A*` is the exponent of `V`.** -/
theorem orderOf_tensorAction (ρ : A →ₐ[R] Module.End R V) :
    orderOf (tensorAction b ρ) = Hopf.moduleExponent ρ := by
  have h : Hopf.moduleExponent ρ = sInf {n : ℕ | 0 < n ∧ tensorAction b ρ ^ n = 1} := by
    simp only [tensorAction_pow_eq_one_iff]
    rfl
  rw [h]
  rcases Nat.eq_zero_or_pos (orderOf (tensorAction b ρ)) with h0 | hpos
  · rw [h0]
    exact (Nat.sInf_eq_zero.mpr (.inr (Set.eq_empty_of_forall_notMem fun n hn =>
      orderOf_eq_zero_iff'.mp h0 n hn.1 hn.2))).symm
  · have hs : orderOf (tensorAction b ρ) ∈ {n : ℕ | 0 < n ∧ tensorAction b ρ ^ n = 1} :=
      ⟨hpos, pow_orderOf_eq_one _⟩
    have hm := Nat.sInf_mem ⟨_, hs⟩
    exact le_antisymm (orderOf_le_of_pow_eq_one hm.1 hm.2) (Nat.sInf_le hs)

/-- The order of the tensor `t` on `A ⊗ A*` is the exponent of the bialgebra. -/
theorem orderOf_tensorAction_lmul :
    orderOf (tensorAction b (Algebra.lmul R A)) = Hopf.exponent R A := by
  rw [orderOf_tensorAction, Hopf.moduleExponent, Hopf.exponent]
  congr 1
  ext n
  refine and_congr_right fun _ => ⟨fun h a => ?_, fun h a v => ?_⟩
  · simpa using h a 1
  · simp [h a]

end Checks.HopfExponent
