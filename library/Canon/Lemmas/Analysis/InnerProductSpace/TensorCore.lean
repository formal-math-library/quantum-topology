/-
Inner products on products and tensor products of finite-dimensional spaces.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Inner products on products and tensor products

Inner products on finite-dimensional spaces, given as `InnerProductSpace.Core`, so that no norm is
chosen on the spaces, have a sum on the product of the spaces and a product on their tensor
product. The product of operators has as adjoint the product of the adjoints.

* `InnerProductSpace.Core.pi`: the inner product of a finite product.
* `InnerProductSpace.Core.tensor`, `InnerProductSpace.Core.piTensor`: the inner product of a tensor
  product of two spaces and of a finite family, with `tensor_tmul` and `piTensor_tprod`.
* `InnerProductSpace.Core.IsAdjoint`: one operator is adjoint to the other.
* `InnerProductSpace.Core.IsAdjoint.single_proj`, `InnerProductSpace.Core.IsAdjoint.tensor`,
  `InnerProductSpace.Core.IsAdjoint.piTensor`: the adjoints of operators on products.
-/

open scoped TensorProduct ComplexConjugate

noncomputable section

namespace InnerProductSpace.Core

variable {𝕜 : Type*} [RCLike 𝕜]

section Basis

variable {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- The inner product for which a finite basis is orthonormal. -/
@[reducible]
def ofBasis {ι : Type*} [Fintype ι] (b : Module.Basis ι 𝕜 V) : InnerProductSpace.Core 𝕜 V where
  inner x y := ∑ i, conj (b.repr x i) * b.repr y i
  conj_inner_symm x y := by simp [map_sum, mul_comm]
  re_inner_nonneg x := by
    rw [map_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    positivity
  add_left x y z := by simp [add_mul, Finset.sum_add_distrib]
  smul_left x y r := by simp [mul_assoc, Finset.mul_sum]
  definite x h := by
    have h' := congrArg RCLike.re h
    rw [map_sum, map_zero, Finset.sum_eq_zero_iff_of_nonneg] at h'
    · refine b.repr.map_eq_zero_iff.1 (Finsupp.ext fun i => ?_)
      have hi := h' i (Finset.mem_univ i)
      rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re] at hi
      simpa using hi
    · intro i _
      rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      positivity

/-- Every inner product on a finite-dimensional space has an orthonormal basis. -/
theorem exists_basis [FiniteDimensional 𝕜 V] (c : InnerProductSpace.Core 𝕜 V) :
    ∃ b : Module.Basis (Fin (Module.finrank 𝕜 V)) 𝕜 V,
      ∀ x y, c.inner x y = ∑ i, conj (b.repr x i) * b.repr y i := by
  let _ : NormedAddCommGroup V := c.toNormedAddCommGroup
  let _ : InnerProductSpace 𝕜 V := InnerProductSpace.ofCore c.toCore
  refine ⟨(stdOrthonormalBasis 𝕜 V).toBasis, fun x y => ?_⟩
  have h := (stdOrthonormalBasis 𝕜 V).sum_inner_mul_inner x y
  refine (h.symm.trans (Finset.sum_congr rfl fun i _ => ?_))
  simp [OrthonormalBasis.repr_apply_apply]

/-- Two inner products with the same values are equal. -/
theorem eq_of_inner {c d : InnerProductSpace.Core 𝕜 V} (h : ∀ x y, c.inner x y = d.inner x y) :
    c = d := by
  obtain ⟨⟨⟨i⟩, _, _, _, _⟩, _⟩ := c
  obtain ⟨⟨⟨j⟩, _, _, _, _⟩, _⟩ := d
  obtain rfl : i = j := funext₂ h
  rfl

/-- An inner product vanishes when its first argument does. -/
theorem inner_zero_left' (c : InnerProductSpace.Core 𝕜 V) (y : V) : c.inner 0 y = 0 := by
  simpa using c.smul_left 0 y 0

/-- An inner product is additive in the second argument. -/
theorem inner_add_right' (c : InnerProductSpace.Core 𝕜 V) (x y z : V) :
    c.inner x (y + z) = c.inner x y + c.inner x z := by
  rw [← c.conj_inner_symm, c.add_left, map_add, c.conj_inner_symm, c.conj_inner_symm]

/-- An inner product is linear in the second argument. -/
theorem inner_smul_right' (c : InnerProductSpace.Core 𝕜 V) (x y : V) (r : 𝕜) :
    c.inner x (r • y) = r * c.inner x y := by
  rw [← c.conj_inner_symm, c.smul_left, map_mul, RCLike.conj_conj, c.conj_inner_symm]

/-- An inner product vanishes when its second argument does. -/
theorem inner_zero_right' (c : InnerProductSpace.Core 𝕜 V) (x : V) : c.inner x 0 = 0 := by
  simpa using c.inner_smul_right' x 0 0

variable (𝕜) in
/-- The inner product of the field of scalars. -/
@[reducible]
def scalar : InnerProductSpace.Core 𝕜 𝕜 :=
  InnerProductSpace.toCore

/-- A positive multiple of an inner product. -/
@[reducible]
def scale (r : ℝ) (hr : 0 < r) (c : InnerProductSpace.Core 𝕜 V) : InnerProductSpace.Core 𝕜 V where
  inner x y := (r : 𝕜) * c.inner x y
  conj_inner_symm x y := by rw [map_mul, c.conj_inner_symm, RCLike.conj_ofReal]
  re_inner_nonneg x := by
    rw [RCLike.re_ofReal_mul]
    exact mul_nonneg hr.le (c.re_inner_nonneg x)
  add_left x y z := by rw [c.add_left, mul_add]
  smul_left x y s := by rw [c.smul_left, mul_left_comm]
  definite x h :=
    c.definite x ((mul_eq_zero.1 h).resolve_left (RCLike.ofReal_ne_zero.2 hr.ne'))

end Basis

section Pi

variable {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module 𝕜 (V i)]
  (c : ∀ i, InnerProductSpace.Core 𝕜 (V i))

/-- The sum of inner products, on a finite product of spaces. -/
@[reducible]
def pi : InnerProductSpace.Core 𝕜 (∀ i, V i) where
  inner x y := ∑ i, (c i).inner (x i) (y i)
  conj_inner_symm x y := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (c i).conj_inner_symm _ _
  re_inner_nonneg x := by
    rw [map_sum]
    exact Finset.sum_nonneg fun i _ => (c i).re_inner_nonneg _
  add_left x y z := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (c i).add_left _ _ _
  smul_left x y r := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (c i).smul_left _ _ _
  definite x h := by
    have h' := congrArg RCLike.re h
    rw [map_sum, map_zero,
      Finset.sum_eq_zero_iff_of_nonneg fun i _ => (c i).re_inner_nonneg _] at h'
    refine funext fun i => (c i).definite _ ?_
    have hi := (c i).conj_inner_symm (x i) (x i)
    rw [RCLike.conj_eq_iff_re] at hi
    rw [← hi, h' i (Finset.mem_univ i), RCLike.ofReal_zero]

variable [∀ i, FiniteDimensional 𝕜 (V i)]

/-- A finite tensor product of spaces with inner products has exactly one inner product that is
multiplicative on pure tensors. -/
theorem existsUnique_piTensor : ∃! C : InnerProductSpace.Core 𝕜 (⨂[𝕜] i, V i), ∀ x y,
    C.inner (PiTensorProduct.tprod 𝕜 x) (PiTensorProduct.tprod 𝕜 y) =
      ∏ i, (c i).inner (x i) (y i) := by
  classical
  refine existsUnique_of_exists_of_unique ?_ fun C D hC hD => eq_of_inner fun x y => ?_
  · choose b hb using fun i => (c i).exists_basis
    refine ⟨ofBasis (Basis.piTensorProduct b), fun x y => ?_⟩
    change ∑ p, conj ((Basis.piTensorProduct b).repr _ p) *
      (Basis.piTensorProduct b).repr _ p = _
    simp only [Basis.piTensorProduct_repr_tprod_apply, map_prod, ← Finset.prod_mul_distrib, hb,
      Finset.prod_univ_sum, Fintype.piFinset_univ]
  · induction x using PiTensorProduct.induction_on with
    | smul_tprod r x =>
      induction y using PiTensorProduct.induction_on with
      | smul_tprod r' y =>
        rw [C.smul_left, D.smul_left, inner_smul_right', inner_smul_right', hC, hD]
      | add y y' hy hy' => rw [inner_add_right', inner_add_right', hy, hy']
    | add x x' hx hx' => rw [C.add_left, D.add_left, hx, hx']

/-- The inner product of a finite tensor product. -/
@[reducible]
def piTensor : InnerProductSpace.Core 𝕜 (⨂[𝕜] i, V i) :=
  (existsUnique_piTensor c).choose

/-- The inner product of pure tensors. -/
theorem piTensor_tprod (x y : ∀ i, V i) :
    (piTensor c).inner (PiTensorProduct.tprod 𝕜 x) (PiTensorProduct.tprod 𝕜 y) =
      ∏ i, (c i).inner (x i) (y i) :=
  (existsUnique_piTensor c).choose_spec.1 x y

end Pi

section Tensor

variable {V W : Type*} [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
  (c : InnerProductSpace.Core 𝕜 V) (d : InnerProductSpace.Core 𝕜 W)

/-- The inner product of the tensor product of two spaces. -/
@[reducible]
def tensor : InnerProductSpace.Core 𝕜 (V ⊗[𝕜] W) :=
  letI : NormedAddCommGroup V := c.toNormedAddCommGroup
  letI : InnerProductSpace 𝕜 V := InnerProductSpace.ofCore c.toCore
  letI : NormedAddCommGroup W := d.toNormedAddCommGroup
  letI : InnerProductSpace 𝕜 W := InnerProductSpace.ofCore d.toCore
  InnerProductSpace.toCore

/-- The inner product of pure tensors. -/
theorem tensor_tmul (x x' : V) (y y' : W) :
    (tensor c d).inner (x ⊗ₜ y) (x' ⊗ₜ y') = c.inner x x' * d.inner y y' :=
  letI : NormedAddCommGroup V := c.toNormedAddCommGroup
  letI : InnerProductSpace 𝕜 V := InnerProductSpace.ofCore c.toCore
  letI : NormedAddCommGroup W := d.toNormedAddCommGroup
  letI : InnerProductSpace 𝕜 W := InnerProductSpace.ofCore d.toCore
  TensorProduct.inner_tmul 𝕜 x x' y y'

end Tensor

section Adjoint

/-- The operator `g` is adjoint to `f`. -/
def IsAdjoint {V : Type*} [AddCommGroup V] [Module 𝕜 V] (c : InnerProductSpace.Core 𝕜 V)
    (f g : Module.End 𝕜 V) : Prop :=
  ∀ x y, c.inner (f x) y = c.inner x (g y)

namespace IsAdjoint

variable {V : Type*} [AddCommGroup V] [Module 𝕜 V] {c : InnerProductSpace.Core 𝕜 V}
  {f g f' g' : Module.End 𝕜 V}

/-- The identity is its own adjoint. -/
theorem one : c.IsAdjoint 1 1 := fun _ _ => rfl

/-- Zero is its own adjoint. -/
theorem zero : c.IsAdjoint 0 0 := fun x y => by
  simp only [LinearMap.zero_apply, inner_zero_left', inner_zero_right']

/-- The adjoint of a sum. -/
theorem add (h : c.IsAdjoint f g) (h' : c.IsAdjoint f' g') : c.IsAdjoint (f + f') (g + g') :=
  fun x y => by
    simp only [LinearMap.add_apply, c.add_left, inner_add_right', h x y, h' x y]

/-- The adjoint of a multiple. -/
theorem smul (h : c.IsAdjoint f g) (r : 𝕜) : c.IsAdjoint (r • f) (conj r • g) := fun x y => by
  simp only [LinearMap.smul_apply, c.smul_left, inner_smul_right', h x y]

/-- The adjoint of a difference. -/
theorem sub (h : c.IsAdjoint f g) (h' : c.IsAdjoint f' g') : c.IsAdjoint (f - f') (g - g') := by
  have h1 := h.add (h'.smul (-1))
  rwa [map_neg, map_one, neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h1

/-- The adjoint of a finite sum. -/
theorem sum {ι : Type*} (s : Finset ι) {f g : ι → Module.End 𝕜 V}
    (h : ∀ i ∈ s, c.IsAdjoint (f i) (g i)) : c.IsAdjoint (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The adjoint of an operator on each member of a finite family. -/
theorem piTensor {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module 𝕜 (V i)] [∀ i, FiniteDimensional 𝕜 (V i)]
    {c : ∀ i, InnerProductSpace.Core 𝕜 (V i)} {f g : ∀ i, Module.End 𝕜 (V i)}
    (h : ∀ i, (c i).IsAdjoint (f i) (g i)) :
    (piTensor c).IsAdjoint (PiTensorProduct.map f) (PiTensorProduct.map g) := fun x y => by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod r' y =>
      rw [map_smul, map_smul, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod,
        (Core.piTensor c).smul_left, (Core.piTensor c).smul_left, inner_smul_right',
        inner_smul_right', piTensor_tprod, piTensor_tprod]
      exact congrArg _ (congrArg _ (Finset.prod_congr rfl fun i _ => h i _ _))
    | add y y' hy hy' => rw [inner_add_right', map_add, inner_add_right', hy, hy']
  | add x x' hx hx' =>
    rw [map_add, (Core.piTensor c).add_left, (Core.piTensor c).add_left, hx, hx']

/-- The adjoint of an operator on each of two factors. -/
theorem tensor {W : Type*} [AddCommGroup W] [Module 𝕜 W] {d : InnerProductSpace.Core 𝕜 W}
    {k l : Module.End 𝕜 W} (h : c.IsAdjoint f g) (h' : d.IsAdjoint k l) :
    (tensor c d).IsAdjoint (TensorProduct.map f k) (TensorProduct.map g l) := fun x y => by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, inner_zero_left', inner_zero_left']
  | tmul x x' =>
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, inner_zero_right', inner_zero_right']
    | tmul y y' => simp only [TensorProduct.map_tmul, tensor_tmul, h x y, h' x' y']
    | add y y' hy hy' => rw [inner_add_right', map_add, inner_add_right', hy, hy']
  | add x x' hx hx' =>
    rw [map_add, (Core.tensor c d).add_left, (Core.tensor c d).add_left, hx, hx']

/-- The adjoint of an operator from one member of a finite product to another. -/
theorem single_proj {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module 𝕜 (V i)] {c : ∀ i, InnerProductSpace.Core 𝕜 (V i)}
    {i j : ι} {f : V i →ₗ[𝕜] V j} {g : V j →ₗ[𝕜] V i}
    (h : ∀ x y, (c j).inner (f x) y = (c i).inner x (g y)) :
    (pi c).IsAdjoint (LinearMap.single 𝕜 V j ∘ₗ f ∘ₗ LinearMap.proj i)
      (LinearMap.single 𝕜 V i ∘ₗ g ∘ₗ LinearMap.proj j) := fun x y => by
  change ∑ t, (c t).inner (Pi.single j (f (x i)) t) (y t) =
    ∑ t, (c t).inner (x t) (Pi.single i (g (y j)) t)
  rw [Finset.sum_eq_single j, Finset.sum_eq_single i, Pi.single_eq_same, Pi.single_eq_same, h]
  · intro t _ ht
    rw [Pi.single_eq_of_ne ht, inner_zero_right']
  · exact fun hi => absurd (Finset.mem_univ i) hi
  · intro t _ ht
    rw [Pi.single_eq_of_ne ht, inner_zero_left']
  · exact fun hj => absurd (Finset.mem_univ j) hj

end IsAdjoint

end Adjoint

end InnerProductSpace.Core
