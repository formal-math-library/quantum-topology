/-
Split extensions by a commutative group, and the action of a commutative group on a module over
its group ring.
-/
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Split extensions by a commutative group

For a group `N` with an action `θ` of a commutative group `A` by automorphisms, the kernel of the
projection of the semidirect product `N ⋊ A` onto `A` is a copy of `N`, and conjugation by an
element of `N ⋊ A` acts on it through `θ`, up to an inner automorphism.  A module `M` over the
group ring `ℤ[A]` gives such an action on its additive group.  This file does not use Alexander
modules; it prepares their computation for groups of this form.

* `Alexander.multiKerLeft`, `Alexander.multiKerInl`: the kernel of `N ⋊ A → A` is `N`.
* `Alexander.multiKerLeft_conj`: conjugation on the kernel.
* `Alexander.singleAut A M`: the action of `A` on a module `M` over `ℤ[A]`, by the basis
  elements of the group ring.
-/

namespace Alexander

open SemidirectProduct

variable {A : Type*} [AddCommGroup A] {N : Type*} [Group N] (θ : Multiplicative A →* MulAut N)

/-- The projection of a semidirect product `N ⋊ A` to `N`, which is a homomorphism on the kernel
of the projection to `A`. -/
def multiKerLeft : (rightHom : N ⋊[θ] Multiplicative A →* Multiplicative A).ker →* N where
  toFun k := k.1.left
  map_one' := rfl
  map_mul' k l := by
    have hk : k.1.right = 1 := k.2
    change (k.1 * l.1).left = k.1.left * l.1.left
    rw [mul_left, hk, map_one, MulAut.one_apply]

/-- The projection to `N` of an element of the kernel is its `N`-component. -/
theorem multiKerLeft_apply (k : (rightHom : N ⋊[θ] Multiplicative A →* Multiplicative A).ker) :
    multiKerLeft θ k = k.1.left := rfl

/-- The inclusion of `N` into the kernel of the projection `N ⋊ A → A`. -/
def multiKerInl : N →* (rightHom : N ⋊[θ] Multiplicative A →* Multiplicative A).ker where
  toFun n := ⟨inl n, rightHom_inl n⟩
  map_one' := by ext <;> rfl
  map_mul' a b := by
    apply Subtype.ext
    exact map_mul inl a b

/-- The inclusion of `N` into the kernel followed by the projection is the identity. -/
theorem multiKerLeft_multiKerInl (n : N) : multiKerLeft θ (multiKerInl θ n) = n := rfl

/-- The projection of the kernel to `N` followed by the inclusion is the identity. -/
theorem multiKerInl_multiKerLeft
    (k : (rightHom : N ⋊[θ] Multiplicative A →* Multiplicative A).ker) :
    multiKerInl θ (multiKerLeft θ k) = k := by
  apply Subtype.ext
  have hk : k.1.right = 1 := k.2
  ext
  · rfl
  · exact hk.symm

/-- Conjugation in `N ⋊ A` acts on the kernel of the projection to `A`, identified with `N`, by
the automorphism of the `A`-component followed by an inner automorphism. -/
theorem multiKerLeft_conj (g : N ⋊[θ] Multiplicative A)
    (k : (rightHom : N ⋊[θ] Multiplicative A →* Multiplicative A).ker)
    (h : g * k.1 * g⁻¹ ∈ (rightHom : N ⋊[θ] Multiplicative A →* Multiplicative A).ker) :
    multiKerLeft θ ⟨g * k.1 * g⁻¹, h⟩ = g.left * θ g.right (multiKerLeft θ k) * g.left⁻¹ := by
  have hk : k.1.right = 1 := k.2
  simp only [multiKerLeft_apply, mul_left, mul_right, inv_left, hk, mul_one]
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

variable (A) (M : Type*) [AddCommGroup M] [_root_.Module (AddMonoidAlgebra ℤ A) M]

/-- The action of the group `A` on a module over its group ring, written multiplicatively: `a`
acts as multiplication by the basis element `a`. -/
noncomputable def singleAut : Multiplicative A →* MulAut (Multiplicative M) where
  toFun a :=
    { toFun := fun x => Multiplicative.ofAdd
        ((AddMonoidAlgebra.single a.toAdd (1 : ℤ) : AddMonoidAlgebra ℤ A) • x.toAdd)
      invFun := fun x => Multiplicative.ofAdd
        ((AddMonoidAlgebra.single (-a.toAdd) (1 : ℤ) : AddMonoidAlgebra ℤ A) • x.toAdd)
      left_inv := fun x => by
        apply Multiplicative.toAdd.injective
        simp only [toAdd_ofAdd]
        rw [← mul_smul, AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one]
        exact one_smul _ _
      right_inv := fun x => by
        apply Multiplicative.toAdd.injective
        simp only [toAdd_ofAdd]
        rw [← mul_smul, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]
        exact one_smul _ _
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        simp only [toAdd_ofAdd, toAdd_mul, smul_add] }
  map_one' := by
    ext x
    apply Multiplicative.toAdd.injective
    change (AddMonoidAlgebra.single (0 : A) (1 : ℤ) : AddMonoidAlgebra ℤ A) • x.toAdd = x.toAdd
    exact one_smul _ _
  map_mul' a b := by
    ext x
    apply Multiplicative.toAdd.injective
    change (AddMonoidAlgebra.single (a.toAdd + b.toAdd) (1 : ℤ) : AddMonoidAlgebra ℤ A) • x.toAdd =
      (AddMonoidAlgebra.single a.toAdd (1 : ℤ) : AddMonoidAlgebra ℤ A) •
        (AddMonoidAlgebra.single b.toAdd (1 : ℤ) : AddMonoidAlgebra ℤ A) • x.toAdd
    rw [← mul_smul, AddMonoidAlgebra.single_mul_single, mul_one]

/-- The element `a` of `A` acts on `M` as multiplication by the basis element `a`. -/
theorem singleAut_apply (a : Multiplicative A) (x : Multiplicative M) :
    singleAut A M a x = Multiplicative.ofAdd
      ((AddMonoidAlgebra.single a.toAdd (1 : ℤ) : AddMonoidAlgebra ℤ A) • x.toAdd) :=
  rfl

end Alexander
