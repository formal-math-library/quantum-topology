/-
The dimension of finite-dimensional comodules as a homomorphism of the Grothendieck ring.
-/
import Canon.Lemmas.Comodule.Abelian
import Canon.Comodule.Monoidal
import Canon.TensorCat.Grothendieck
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The dimension on the Grothendieck ring of comodules

* `FDComod.linearEquivOfIso`, `FDComod.finrank_eq_of_iso`: isomorphic comodules have the same
  dimension.
* `FDComod.simple_of_finrank_eq_one`: a comodule of dimension one is a simple object; the unit
  comodule of a bialgebra is simple.
* `FDComod.finrankHom`: for a bialgebra `A`, the ring homomorphism from the Grothendieck ring
  of the finite-dimensional `A`-comodules to `ℤ` that sends the class of a comodule to its
  dimension.
* `FDComod.mk_prod`, `FDComod.mk_eq_add_mk_cokernel`, `FDComod.mk_eq_mk_kernel_add`,
  `FDComod.mk_zero`, `FDComod.mk_ne_zero`: the classes of sums, of sub- and quotient comodules,
  of the zero comodule and of the comodules that are not zero.
* `FDComod.tensorComm`: for a bialgebra with commutative multiplication, the flip
  `M ⊗ N ≅ N ⊗ M` is an isomorphism of comodules; so the Grothendieck ring is commutative
  (`FDComod.grothendieckRing_mul_comm`).
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory

universe u v

namespace FDComod

section Coalgebra

variable {k : Type u} {A : Type v} [Field k] [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- The linear equivalence underlying an isomorphism of comodules. -/
def linearEquivOfIso {M N : FDComod k A} (e : M ≅ N) : M ≃ₗ[k] N :=
  LinearEquiv.ofLinearMap (Hom.toLinearMap e.hom) (Hom.toLinearMap e.inv)
    (congrArg Hom.toLinearMap e.inv_hom_id) (congrArg Hom.toLinearMap e.hom_inv_id)

/-- Isomorphic comodules have the same dimension. -/
theorem finrank_eq_of_iso {M N : FDComod k A} (e : M ≅ N) :
    Module.finrank k M = Module.finrank k N :=
  (linearEquivOfIso e).finrank_eq

/-- A comodule of dimension one is a simple object of the category of comodules. -/
theorem simple_of_finrank_eq_one (M : FDComod k A) (h : Module.finrank k M = 1) : Simple M := by
  refine ⟨fun {Y} f _ => ⟨fun hf hf0 => ?_, fun hf0 => ?_⟩⟩
  · have hsurj := ((isIso_iff_bijective_toLinearMap f).1 hf).2
    have hM : Subsingleton M := ⟨fun v w => by
      obtain ⟨y, rfl⟩ := hsurj v
      obtain ⟨z, rfl⟩ := hsurj w
      rw [hf0]
      rfl⟩
    rw [Module.finrank_zero_of_subsingleton] at h
    exact zero_ne_one h
  · have hinj := injective_of_mono f
    have hY : Module.finrank k Y ≠ 0 := by
      intro h0
      have hsub : Subsingleton Y := (Module.finrank_eq_zero_iff_of_free k Y).1 h0
      exact hf0 (hom_ext (LinearMap.ext fun y => by
        rw [Subsingleton.elim y 0, map_zero, map_zero]))
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    have heq : Module.finrank k Y = Module.finrank k M := Nat.le_antisymm hle
        (h.trans_le (Nat.one_le_iff_ne_zero.2 hY))
    exact (isIso_iff_bijective_toLinearMap f).2
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).1 hinj⟩

end Coalgebra

section Bialgebra

variable {k : Type u} {A : Type v} [Field k] [Semiring A] [Bialgebra k A]

/-- The dimension of a tensor product of comodules is the product of the dimensions. -/
theorem finrank_tensorObj (M N : FDComod k A) :
    Module.finrank k (M ⊗ N : FDComod k A) = Module.finrank k M * Module.finrank k N :=
  Module.finrank_tensorProduct

/-- The unit comodule has dimension one. -/
theorem finrank_tensorUnit : Module.finrank k (𝟙_ (FDComod k A)) = 1 :=
  Module.finrank_self k

/-- The unit comodule of a bialgebra is a simple object. -/
instance instSimpleTensorUnit : Simple (𝟙_ (FDComod k A)) :=
  simple_of_finrank_eq_one _ finrank_tensorUnit

/-- The dimension as a multiplicative map on the isomorphism classes of comodules. -/
noncomputable def finrankSkeleton : Skeleton (FDComod k A) →* ℤ where
  toFun X := (Module.finrank k ((fromSkeleton (FDComod k A)).obj X) : ℤ)
  map_one' := by
    rw [Skeleton.one_eq, finrank_eq_of_iso (fromSkeletonToSkeletonIso _), finrank_tensorUnit,
      Nat.cast_one]
  map_mul' X Y := by
    rw [Skeleton.mul_eq, finrank_eq_of_iso (fromSkeletonToSkeletonIso _), finrank_tensorObj,
      Nat.cast_mul]
    rfl

/-- The dimension of the class of a comodule is the dimension of the comodule. -/
theorem finrankSkeleton_toSkeleton (M : FDComod k A) :
    finrankSkeleton (toSkeleton M) = Module.finrank k M :=
  congrArg Nat.cast (finrank_eq_of_iso (fromSkeletonToSkeletonIso M))

/-- The dimension, as a ring homomorphism from the Grothendieck ring of the finite-dimensional
comodules over a bialgebra to the integers: the class of a comodule goes to its dimension. -/
noncomputable def finrankHom : TensorCat.GrothendieckRing (FDComod k A) →+* ℤ :=
  TensorCat.GrothendieckRing.liftRingHom finrankSkeleton fun S hS => by
    rw [finrankSkeleton_toSkeleton, finrankSkeleton_toSkeleton, finrankSkeleton_toSkeleton,
      finrank_of_shortExact hS, Nat.cast_add]

/-- The dimension homomorphism sends the class of a comodule to its dimension. -/
theorem finrankHom_mk (M : FDComod k A) :
    finrankHom (TensorCat.GrothendieckRing.mk M) = Module.finrank k M := by
  rw [finrankHom, TensorCat.GrothendieckRing.liftRingHom_mk, finrankSkeleton_toSkeleton]

end Bialgebra

section Classes

variable {k : Type u} {A : Type v} [Field k] [Semiring A] [Bialgebra k A]

/-- For an injective comodule map `f : M ⟶ N` and a surjective comodule map `g : N ⟶ P` with
`LinearMap.range f = LinearMap.ker g`, the class of `N` in the Grothendieck ring is the sum of
the classes of `M` and `P`. -/
theorem mk_eq_add_of_range_eq_ker {M N P : FDComod k A} (f : M ⟶ N) (g : N ⟶ P) (w : f ≫ g = 0)
    (hf : Function.Injective (Hom.toLinearMap f)) (hg : Function.Surjective (Hom.toLinearMap g))
    (h : LinearMap.range (Hom.toLinearMap f) = LinearMap.ker (Hom.toLinearMap g)) :
    TensorCat.GrothendieckRing.mk N =
      TensorCat.GrothendieckRing.mk M + TensorCat.GrothendieckRing.mk P :=
  TensorCat.GrothendieckRing.mk_shortExact (shortExact_of_range_eq_ker f g w hf hg h)

/-- The class of a direct sum of comodules is the sum of the classes. -/
theorem mk_prod (M N : FDComod k A) :
    TensorCat.GrothendieckRing.mk (prod M N) =
      TensorCat.GrothendieckRing.mk M + TensorCat.GrothendieckRing.mk N :=
  TensorCat.GrothendieckRing.mk_shortExact (shortExact_prod M N)

/-- The class of a comodule is the sum of the classes of a subcomodule and of the quotient by
it: for an injective comodule map `f : M ⟶ N`, `[N] = [M] + [coker f]`. -/
theorem mk_eq_add_mk_cokernel {M N : FDComod k A} (f : M ⟶ N)
    (hf : Function.Injective (Hom.toLinearMap f)) :
    TensorCat.GrothendieckRing.mk N =
      TensorCat.GrothendieckRing.mk M + TensorCat.GrothendieckRing.mk (cokernel f) :=
  TensorCat.GrothendieckRing.mk_shortExact (shortExact_cokernelπ f hf)

/-- For a surjective comodule map `f : M ⟶ N`, `[M] = [ker f] + [N]`. -/
theorem mk_eq_mk_kernel_add {M N : FDComod k A} (f : M ⟶ N)
    (hf : Function.Surjective (Hom.toLinearMap f)) :
    TensorCat.GrothendieckRing.mk M =
      TensorCat.GrothendieckRing.mk (kernel f) + TensorCat.GrothendieckRing.mk N :=
  TensorCat.GrothendieckRing.mk_shortExact (shortExact_kernelι f hf)

/-- The class of the zero comodule is zero. -/
theorem mk_zero : TensorCat.GrothendieckRing.mk (zero k A) = 0 := by
  have h := mk_eq_add_of_range_eq_ker (0 : zero k A ⟶ zero k A) (0 : zero k A ⟶ zero k A)
    Limits.zero_comp (fun x y _ => Subsingleton.elim (α := PUnit.{u + 1}) x y)
    (fun y => ⟨y, Subsingleton.elim (α := PUnit.{u + 1}) _ _⟩)
    (Subsingleton.elim (α := Submodule k PUnit.{u + 1}) _ _)
  exact left_eq_add.1 h

/-- The class of a comodule that is not zero is not zero: its dimension is not zero. -/
theorem mk_ne_zero (M : FDComod k A) (h : Module.finrank k M ≠ 0) :
    TensorCat.GrothendieckRing.mk M ≠ 0 := by
  intro h0
  have h1 := finrankHom_mk M
  rw [h0, map_zero] at h1
  exact h (Nat.cast_eq_zero.1 h1.symm)

/-- Comodules with the same class in the Grothendieck ring have the same dimension. -/
theorem finrank_eq_of_mk_eq {M N : FDComod k A}
    (h : TensorCat.GrothendieckRing.mk M = TensorCat.GrothendieckRing.mk N) :
    Module.finrank k M = Module.finrank k N := by
  have h1 := congrArg finrankHom h
  rw [finrankHom_mk, finrankHom_mk] at h1
  exact Nat.cast_injective h1

end Classes

section Commutative

variable {k : Type u} {A : Type v} [Field k] [Semiring A] [Bialgebra k A]

/-- Over an algebra with commutative multiplication, bringing the module factors together and
multiplying the algebra factors commutes with the flips of the module factors. -/
theorem mulTensor_comm_apply (hA : ∀ a b : A, a * b = b * a) {V W : Type*} [AddCommMonoid V]
    [Module k V] [AddCommMonoid W] [Module k W] (x : V ⊗[k] A) (y : W ⊗[k] A) :
    mulTensor k W V A (y ⊗ₜ[k] x) =
      (TensorProduct.comm k V W).toLinearMap.rTensor A (mulTensor k V W A (x ⊗ₜ[k] y)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul n b => simp [hA b a]
    | add y₁ y₂ h₁ h₂ =>
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, h₁, h₂]
  | add x₁ x₂ h₁ h₂ =>
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, h₁, h₂]

/-- For a bialgebra with commutative multiplication the flip `m ⊗ n ↦ n ⊗ m` is an isomorphism
of comodules `M ⊗ N ≅ N ⊗ M`. -/
def tensorComm (hA : ∀ a b : A, a * b = b * a) (M N : FDComod k A) : M ⊗ N ≅ N ⊗ M :=
  isoOfLinearEquiv (TensorProduct.comm k M N) (by
    apply TensorProduct.ext'
    intro m n
    change tensorCoact N M (n ⊗ₜ[k] m) =
      (TensorProduct.comm k M N).toLinearMap.rTensor A (tensorCoact M N (m ⊗ₜ[k] n))
    rw [tensorCoact_tmul, tensorCoact_tmul, mulTensor_comm_apply hA])

/-- The flip isomorphism is the flip of the tensor factors. -/
theorem toLinearMap_tensorComm_hom (hA : ∀ a b : A, a * b = b * a) (M N : FDComod k A) :
    Hom.toLinearMap (tensorComm hA M N).hom = (TensorProduct.comm k M N).toLinearMap := rfl

/-- For a bialgebra with commutative multiplication the classes of comodules commute in the
Grothendieck ring. -/
theorem mk_mul_mk_comm (hA : ∀ a b : A, a * b = b * a) (M N : FDComod k A) :
    TensorCat.GrothendieckRing.mk M * TensorCat.GrothendieckRing.mk N =
      TensorCat.GrothendieckRing.mk N * TensorCat.GrothendieckRing.mk M := by
  rw [← TensorCat.GrothendieckRing.mk_tensor, ← TensorCat.GrothendieckRing.mk_tensor]
  exact TensorCat.GrothendieckRing.mk_eq_of_iso (tensorComm hA M N)

/-- The Grothendieck ring of the finite-dimensional comodules over a bialgebra with
commutative multiplication is commutative. -/
theorem grothendieckRing_mul_comm (hA : ∀ a b : A, a * b = b * a)
    (x y : TensorCat.GrothendieckRing (FDComod k A)) : x * y = y * x := by
  induction x using TensorCat.GrothendieckRing.induction_on with
  | h_mk M =>
    induction y using TensorCat.GrothendieckRing.induction_on with
    | h_mk N => exact mk_mul_mk_comm hA M N
    | h_add y₁ y₂ h₁ h₂ => rw [mul_add, add_mul, h₁, h₂]
    | h_neg y h => rw [mul_neg, neg_mul, h]
  | h_add x₁ x₂ h₁ h₂ => rw [add_mul, mul_add, h₁, h₂]
  | h_neg x h => rw [neg_mul, mul_neg, h]

end Commutative

end FDComod
