import Canon.Lemmas.Alexander.Module
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Crossed homomorphisms to modules over the Laurent polynomials

Let `A` be a module over the Laurent polynomials `ℤ[T;T⁻¹]`.  The infinite cyclic group acts on
`A` by the powers of `T` (`Alexander.tAut`), and a homomorphism from a group `Γ` to the semidirect
product of `A` with the infinite cyclic group is the same as a homomorphism `ψ` from `Γ` to the
infinite cyclic group together with a *crossed homomorphism* over it: a map `c : Γ → A` with
`c (g * h) = c g + T ^ ψ g • c h` (`Alexander.semiHom`).

For a homomorphism `φ` from a group `G` onto the infinite cyclic group and an element `m` that
`φ` sends to the generator, the class of `g * m ^ (-φ g)` in the Alexander module of `(G, φ)` is
a crossed homomorphism over `φ` (`Alexander.crossClass`, `Alexander.crossClass_mul`); it
restricts to the class map on the kernel of `φ` and vanishes at `m`.

These two constructions turn universal properties of groups (pushouts, HNN extensions) into
universal properties of their Alexander modules.
-/

open LaurentPolynomial

namespace Alexander

section Semidirect

variable (A : Type*) [AddCommGroup A] [_root_.Module ℤ[T;T⁻¹] A]

/-- The infinite cyclic group acts on a module over the Laurent polynomials, written
multiplicatively, by the powers of `T`. -/
noncomputable def tAut : Multiplicative ℤ →* MulAut (Multiplicative A) where
  toFun n :=
    { toFun := fun x => Multiplicative.ofAdd ((T (Multiplicative.toAdd n) : ℤ[T;T⁻¹]) • x.toAdd)
      invFun := fun x =>
        Multiplicative.ofAdd ((T (-(Multiplicative.toAdd n)) : ℤ[T;T⁻¹]) • x.toAdd)
      left_inv := fun x => by
        apply Multiplicative.toAdd.injective
        simp only [toAdd_ofAdd]
        rw [smul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]
      right_inv := fun x => by
        apply Multiplicative.toAdd.injective
        simp only [toAdd_ofAdd]
        rw [smul_smul, ← T_add, add_neg_cancel, T_zero, one_smul]
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        simp only [toAdd_ofAdd, toAdd_mul]
        rw [smul_add] }
  map_one' := by
    ext x
    apply Multiplicative.toAdd.injective
    simp
  map_mul' m n := by
    ext x
    apply Multiplicative.toAdd.injective
    change (T (Multiplicative.toAdd (m * n)) : ℤ[T;T⁻¹]) • x.toAdd =
      (T (Multiplicative.toAdd m) : ℤ[T;T⁻¹]) • (T (Multiplicative.toAdd n) : ℤ[T;T⁻¹]) • x.toAdd
    rw [toAdd_mul, T_add, mul_smul]

/-- The element `n` of the infinite cyclic group acts on the module as the multiplication by
`T ^ n`. -/
theorem tAut_apply (n : Multiplicative ℤ) (x : Multiplicative A) :
    tAut A n x = Multiplicative.ofAdd ((T (Multiplicative.toAdd n) : ℤ[T;T⁻¹]) • x.toAdd) :=
  rfl

variable {A}
variable {Γ : Type*} [Group Γ]

/-- A crossed homomorphism `c` over a homomorphism `ψ` to the infinite cyclic group, as a
homomorphism to the semidirect product. -/
noncomputable def semiHom (ψ : Γ →* Multiplicative ℤ) (c : Γ → A)
    (hc : ∀ g h, c (g * h) = c g + (T (Multiplicative.toAdd (ψ g)) : ℤ[T;T⁻¹]) • c h) :
    Γ →* Multiplicative A ⋊[tAut A] Multiplicative ℤ where
  toFun g := ⟨Multiplicative.ofAdd (c g), ψ g⟩
  map_one' := by
    have h := hc 1 1
    rw [mul_one, map_one, toAdd_one, T_zero, one_smul] at h
    have h0 : c 1 = 0 := by simpa using h
    refine SemidirectProduct.ext ?_ ?_
    · change Multiplicative.ofAdd (c 1) = 1
      rw [h0]
      rfl
    · change ψ 1 = 1
      rw [map_one]
  map_mul' g h := by
    refine SemidirectProduct.ext ?_ ?_
    · change Multiplicative.ofAdd (c (g * h)) =
        Multiplicative.ofAdd (c g) * tAut A (ψ g) (Multiplicative.ofAdd (c h))
      rw [hc, tAut_apply]
      rfl
    · change ψ (g * h) = ψ g * ψ h
      rw [map_mul]

/-- The two components of the homomorphism to the semidirect product defined by a crossed
homomorphism. -/
theorem semiHom_apply (ψ : Γ →* Multiplicative ℤ) (c : Γ → A)
    (hc : ∀ g h, c (g * h) = c g + (T (Multiplicative.toAdd (ψ g)) : ℤ[T;T⁻¹]) • c h) (g : Γ) :
    semiHom ψ c hc g = ⟨Multiplicative.ofAdd (c g), ψ g⟩ :=
  rfl

/-- In the semidirect product, the first component of a conjugate of an element with trivial
second component. -/
theorem semi_conj_left (x y : Multiplicative A ⋊[tAut A] Multiplicative ℤ)
    (hy : y.right = 1) :
    (x * y * x⁻¹).left = tAut A x.right y.left := by
  rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, SemidirectProduct.mul_right, hy,
    mul_one, SemidirectProduct.inv_left, mul_comm x.left, mul_assoc,
    show (tAut A) x.right⁻¹ = ((tAut A) x.right)⁻¹ from map_inv _ _,
    MulAut.apply_inv_self, mul_inv_cancel, mul_one]

end Semidirect

section Cross

variable {G : Type*} [Group G] (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ) (m : G)
  (hm : φ m = Multiplicative.ofAdd 1)

include hm in
/-- If `φ` sends `m` to the generator, then `g * m ^ (-φ g)` lies in the kernel of `φ`. -/
theorem map_mul_zpow_neg_eq_one (g : G) :
    φ (g * m ^ (-(Multiplicative.toAdd (φ g)))) = 1 := by
  rw [map_mul, map_zpow, hm]
  apply Multiplicative.toAdd.injective
  rw [toAdd_mul, Int.toAdd_zpow, toAdd_ofAdd, toAdd_one]
  ring

/-- The class in the Alexander module of `g * m ^ (-φ g)`, where `φ m` is the generator: a
crossed homomorphism in `g`. -/
def crossClass (g : G) : Alexander.Module φ hφ :=
  Module.mk φ hφ ⟨g * m ^ (-(Multiplicative.toAdd (φ g))),
    MonoidHom.mem_ker.2 (map_mul_zpow_neg_eq_one φ m hm g)⟩

/-- The class of `g * m ^ (-φ g)` in the Alexander module is a crossed homomorphism in `g`. -/
theorem crossClass_mul (g h : G) :
    crossClass φ hφ m hm (g * h) = crossClass φ hφ m hm g +
      (T (Multiplicative.toAdd (φ g)) : ℤ[T;T⁻¹]) • crossClass φ hφ m hm h := by
  unfold crossClass
  rw [T_smul_mk φ hφ g, add_comm, ← Module.mk_mul]
  congr 1
  apply Subtype.ext
  change g * h * m ^ (-(Multiplicative.toAdd (φ (g * h)))) =
    g * (h * m ^ (-(Multiplicative.toAdd (φ h)))) * g⁻¹ *
      (g * m ^ (-(Multiplicative.toAdd (φ g))))
  rw [map_mul, toAdd_mul, neg_add_rev, zpow_add]
  group

/-- On the kernel of `φ` the crossed homomorphism `g ↦ [g * m ^ (-φ g)]` is the class in the
Alexander module. -/
theorem crossClass_of_mem_ker (k : φ.ker) :
    crossClass φ hφ m hm k = Module.mk φ hφ k := by
  unfold crossClass
  congr 1
  apply Subtype.ext
  change (k : G) * m ^ (-(Multiplicative.toAdd (φ k))) = k
  rw [MonoidHom.mem_ker.1 k.2, toAdd_one, neg_zero, zpow_zero, mul_one]

/-- The crossed homomorphism `g ↦ [g * m ^ (-φ g)]` vanishes at `m`. -/
theorem crossClass_self : crossClass φ hφ m hm m = 0 := by
  unfold crossClass
  have h : (⟨m * m ^ (-(Multiplicative.toAdd (φ m))),
      MonoidHom.mem_ker.2 (map_mul_zpow_neg_eq_one φ m hm m)⟩ : φ.ker) = 1 := by
    apply Subtype.ext
    change m * m ^ (-(Multiplicative.toAdd (φ m))) = 1
    rw [hm, toAdd_ofAdd, zpow_neg, zpow_one, mul_inv_cancel]
  rw [h]
  rfl

end Cross

end Alexander
