import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Splitting off one vector from an exterior product

Let `M` be a module with a finite basis `e`. `ExteriorAlgebra.splitLast` sends `x` in `ΛM` to
`∑ (x ⌊ eᵢ*) ⊗ eᵢ` in `ΛM ⊗ M`, and `ExteriorAlgebra.mulι` multiplies back. Their composite is
multiplication by `j` on `⋀ʲ M`, and a homogeneous element killed by all vectors from the right
is killed by `rank M - j`.
-/

open TensorProduct
open CliffordAlgebra (contractRight)

namespace ExteriorAlgebra

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype I]

/-- Multiplication `x ⊗ v ↦ x ∧ v` by a vector on the right. -/
noncomputable def mulι : ExteriorAlgebra R M ⊗[R] M →ₗ[R] ExteriorAlgebra R M :=
  TensorProduct.lift ((LinearMap.mul R (ExteriorAlgebra R M)).compl₂ (ι R))

@[simp]
theorem mulι_tmul (x : ExteriorAlgebra R M) (v : M) : mulι (x ⊗ₜ v) = x * ι R v := rfl

/-- The map `x ↦ ∑ (x ⌊ eᵢ*) ⊗ eᵢ` that splits the last vector off a product. -/
noncomputable def splitLast (e : Module.Basis I R M) :
    ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M ⊗[R] M :=
  ∑ i, ((TensorProduct.mk R (ExteriorAlgebra R M) M).flip (e i)).comp
    ((contractRight (Q := (0 : QuadraticForm R M))).flip (e.coord i))

theorem splitLast_apply (e : Module.Basis I R M) (x : ExteriorAlgebra R M) :
    splitLast e x = ∑ i, contractRight x (e.coord i) ⊗ₜ e i := by
  simp [splitLast]

@[simp]
theorem splitLast_one (e : Module.Basis I R M) : splitLast e (1 : ExteriorAlgebra R M) = 0 := by
  rw [splitLast_apply]
  exact Finset.sum_eq_zero fun i _ => by
    rw [CliffordAlgebra.contractRight_one, zero_tmul]

/-- Splitting off a vector of `x ∧ v`: either `v` itself, or one of `x`, then followed by `v`. -/
theorem splitLast_mul_ι (e : Module.Basis I R M) (x : ExteriorAlgebra R M) (v : M) :
    splitLast e (x * ι R v) =
      x ⊗ₜ v - ((LinearMap.mulRight R (ι R v)).rTensor M) (splitLast e x) := by
  rw [splitLast_apply, splitLast_apply, map_sum]
  have h : ∀ i, contractRight (x * ι R v) (e.coord i) ⊗ₜ[R] e i =
      x ⊗ₜ (e.repr v i • e i) -
        ((LinearMap.mulRight R (ι R v)).rTensor M) (contractRight x (e.coord i) ⊗ₜ e i) := by
    intro i
    rw [show contractRight (x * ι R v) (e.coord i) =
        (e.coord i) v • x - contractRight x (e.coord i) * ι R v from
      CliffordAlgebra.contractRight_mul_ι (e.coord i) v x]
    simp [sub_tmul, smul_tmul]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, ← tmul_sum, e.sum_repr]

/-- Vectors anticommute. -/
theorem ι_mul_ι_comm (u v : M) : ι R u * ι R v = -(ι R v * ι R u) :=
  eq_neg_of_add_eq_zero_left (ι_add_mul_swap u v)

/-- Multiplication after inserting `v` at the end is minus inserting `v` after multiplication. -/
theorem mulι_rTensor_mulRight (v : M) (t : ExteriorAlgebra R M ⊗[R] M) :
    mulι (((LinearMap.mulRight R (ι R v)).rTensor M) t) = -(mulι t * ι R v) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x u =>
    rw [LinearMap.rTensor_tmul, mulι_tmul, mulι_tmul, LinearMap.mulRight_apply, mul_assoc,
      mul_assoc, ι_mul_ι_comm v u, mul_neg]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, add_mul, neg_add]

/-- `⋀ʲ⁺¹ M` is spanned by the products of `⋀ʲ M` with a vector on the right. -/
theorem exteriorPower_succ_induction {j : ℕ} {p : ExteriorAlgebra R M → Prop}
    (mul : ∀ x ∈ ⋀[R]^j M, ∀ v, p (x * ι R v)) (add : ∀ x y, p x → p y → p (x + y))
    {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^(j + 1) M) : p x := by
  rw [exteriorPower, pow_succ] at hx
  refine Submodule.mul_induction_on hx ?_ add
  rintro x hx _ ⟨v, rfl⟩
  exact mul x hx v

/-- Splitting off and multiplying back is multiplication by the degree. -/
theorem mulι_splitLast (e : Module.Basis I R M) {j : ℕ} {x : ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^j M) : mulι (splitLast e x) = j • x := by
  induction j generalizing x with
  | zero =>
    rw [exteriorPower, pow_zero, Submodule.one_eq_span, Submodule.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    simp
  | succ j ih =>
    refine exteriorPower_succ_induction (p := fun z => mulι (splitLast e z) = (j + 1) • z)
      (fun y hy v => ?_) (fun a b ha hb => ?_) hx
    · rw [splitLast_mul_ι, map_sub, mulι_tmul, mulι_rTensor_mulRight, ih hy, sub_neg_eq_add,
        smul_mul_assoc, succ_nsmul']
    · rw [map_add, map_add, ha, hb, nsmul_add]

/-- An element of `⋀ʲ M` with zero product by every vector is killed by `rank M - j`. -/
theorem card_sub_smul_eq_zero (e : Module.Basis I R M) {j : ℕ} {x : ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^j M) (h : ∀ v, x * ι R v = 0) :
    ((Fintype.card I : R) - j) • x = 0 := by
  have h₁ : ∀ i, x - contractRight x (e.coord i) * ι R (e i) = 0 := by
    intro i
    have h₂ := CliffordAlgebra.contractRight_mul_ι (Q := (0 : QuadraticForm R M))
      (e.coord i) (e i) x
    rw [show x * CliffordAlgebra.ι 0 (e i) = 0 from h (e i), map_zero, LinearMap.zero_apply] at h₂
    rw [Module.Basis.coord_apply, e.repr_self, Finsupp.single_eq_same, one_smul] at h₂
    exact h₂.symm
  have h₃ := mulι_splitLast e hx
  rw [splitLast_apply, map_sum] at h₃
  simp only [mulι_tmul] at h₃
  have h₄ : ∑ _i : I, x = j • x := by
    rw [← h₃]
    exact Finset.sum_congr rfl fun i _ => sub_eq_zero.1 (h₁ i)
  rw [Finset.sum_const, Finset.card_univ] at h₄
  rw [sub_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, h₄, sub_self]

end ExteriorAlgebra
