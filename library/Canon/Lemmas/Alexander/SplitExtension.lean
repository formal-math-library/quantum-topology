import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Split extensions by the infinite cyclic group

For a group `N` with an action `θ` of the infinite cyclic group by automorphisms, the kernel of
the projection of the semidirect product `N ⋊ ℤ` onto `ℤ` is a copy of `N`, and conjugation by an
element of `N ⋊ ℤ` acts on it through `θ`, up to an inner automorphism. This file does not use
Alexander modules; it prepares their computation for groups of this form.
-/

namespace Alexander

open LaurentPolynomial SemidirectProduct

section general

variable {N : Type*} [Group N] (θ : Multiplicative ℤ →* MulAut N)

/-- The projection of a semidirect product `N ⋊ ℤ` to `N`, which is a homomorphism on the kernel
of the projection to `ℤ`. -/
def kerLeft : (rightHom : N ⋊[θ] Multiplicative ℤ →* Multiplicative ℤ).ker →* N where
  toFun k := k.1.left
  map_one' := rfl
  map_mul' k l := by
    have hk : k.1.right = 1 := k.2
    change (k.1 * l.1).left = k.1.left * l.1.left
    rw [mul_left, hk, map_one, MulAut.one_apply]

theorem kerLeft_apply (k : (rightHom : N ⋊[θ] Multiplicative ℤ →* Multiplicative ℤ).ker) :
    kerLeft θ k = k.1.left := rfl

/-- The inclusion of `N` into the kernel of the projection `N ⋊ ℤ → ℤ`. -/
def kerInl : N →* (rightHom : N ⋊[θ] Multiplicative ℤ →* Multiplicative ℤ).ker where
  toFun n := ⟨inl n, rightHom_inl n⟩
  map_one' := by ext <;> rfl
  map_mul' a b := by
    apply Subtype.ext
    exact map_mul inl a b

theorem kerLeft_kerInl (n : N) : kerLeft θ (kerInl θ n) = n := rfl

theorem kerInl_kerLeft (k : (rightHom : N ⋊[θ] Multiplicative ℤ →* Multiplicative ℤ).ker) :
    kerInl θ (kerLeft θ k) = k := by
  apply Subtype.ext
  have hk : k.1.right = 1 := k.2
  ext
  · rfl
  · exact hk.symm

/-- The kernel of the projection `N ⋊ ℤ → ℤ` is isomorphic to `N`. -/
def kerEquiv : (rightHom : N ⋊[θ] Multiplicative ℤ →* Multiplicative ℤ).ker ≃* N :=
  { kerLeft θ with
    invFun := kerInl θ
    left_inv := kerInl_kerLeft θ
    right_inv := kerLeft_kerInl θ }

/-- Conjugation in `N ⋊ ℤ` acts on the kernel of the projection to `ℤ`, identified with `N`, by
the automorphism of the `ℤ`-component followed by an inner automorphism. -/
theorem kerLeft_conj (g : N ⋊[θ] Multiplicative ℤ)
    (k : (rightHom : N ⋊[θ] Multiplicative ℤ →* Multiplicative ℤ).ker)
    (h : g * k.1 * g⁻¹ ∈ (rightHom : N ⋊[θ] Multiplicative ℤ →* Multiplicative ℤ).ker) :
    kerLeft θ ⟨g * k.1 * g⁻¹, h⟩ = g.left * θ g.right (kerLeft θ k) * g.left⁻¹ := by
  have hk : k.1.right = 1 := k.2
  simp only [kerLeft_apply, mul_left, mul_right, inv_left, hk, mul_one]
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

end general

section module

variable (M : Type*) [AddCommGroup M] [Module ℤ[T;T⁻¹] M]

/-- The action of the infinite cyclic group on a module over the Laurent polynomials, written
multiplicatively: `n` acts as multiplication by `T ^ n`. -/
noncomputable def monomialAut : Multiplicative ℤ →* MulAut (Multiplicative M) where
  toFun n :=
    { toFun := fun x => Multiplicative.ofAdd ((T n.toAdd : ℤ[T;T⁻¹]) • x.toAdd)
      invFun := fun x => Multiplicative.ofAdd ((T (-n.toAdd) : ℤ[T;T⁻¹]) • x.toAdd)
      left_inv := fun x => by
        apply Multiplicative.toAdd.injective
        simp only [toAdd_ofAdd]
        rw [← mul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]
      right_inv := fun x => by
        apply Multiplicative.toAdd.injective
        simp only [toAdd_ofAdd]
        rw [← mul_smul, ← T_add, add_neg_cancel, T_zero, one_smul]
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        simp only [toAdd_ofAdd, toAdd_mul, smul_add] }
  map_one' := by
    ext x
    apply Multiplicative.toAdd.injective
    simp
  map_mul' m n := by
    ext x
    apply Multiplicative.toAdd.injective
    change (T (m.toAdd + n.toAdd) : ℤ[T;T⁻¹]) • x.toAdd =
      (T m.toAdd : ℤ[T;T⁻¹]) • (T n.toAdd : ℤ[T;T⁻¹]) • x.toAdd
    rw [T_add, mul_smul]

theorem monomialAut_apply (n : Multiplicative ℤ) (x : Multiplicative M) :
    monomialAut M n x = Multiplicative.ofAdd ((T n.toAdd : ℤ[T;T⁻¹]) • x.toAdd) :=
  rfl

end module

end Alexander
