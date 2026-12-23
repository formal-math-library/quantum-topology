import Canon.Lemmas.Alexander.Module

/-!
# Linear maps from an Alexander module to a module with trivial action of the variable

Let `φ : G → ℤ` be a surjective homomorphism whose kernel is the commutator subgroup of `G`, as
for the abelianisation of a knot group.  Then every linear map from the Alexander module of
`(G, φ)` to a module over the Laurent polynomials on which the variable `T` acts as the identity
vanishes (`Alexander.Module.linearMap_eq_zero_of_ker_eq_commutator`): the Alexander module `A`
satisfies `A = (T - 1) A`.

The proof extends the map, seen as a homomorphism from the kernel of `φ` that is invariant under
conjugation in `G`, to a homomorphism from `G` to a commutative group
(`Alexander.Module.trivialLift`); such a homomorphism kills the commutator subgroup.
-/

open LaurentPolynomial

namespace Alexander

variable {G : Type*} [Group G] (n : G →* Multiplicative ℤ) (hn : Function.Surjective n)

/-- For `μ : G` that `n` sends to the generator `1`, the element `g * (μ ^ n g)⁻¹` lies in the
kernel of `n`. -/
theorem mul_zpow_inv_mem_ker {μ : G} (hμ : n μ = Multiplicative.ofAdd 1) (g : G) :
    g * (μ ^ (n g).toAdd)⁻¹ ∈ n.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hμ, ← ofAdd_zsmul, smul_eq_mul, mul_one,
    ofAdd_toAdd, mul_inv_cancel]

variable {M : Type*} [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M]

/-- If the variable `T` acts as the identity on a module over the Laurent polynomials, so do all
its powers. -/
theorem T_smul_eq_self (hM : ∀ m : M, (T 1 : ℤ[T;T⁻¹]) • m = m) (j : ℤ) (m : M) :
    (T j : ℤ[T;T⁻¹]) • m = m := by
  induction j using Int.induction_on with
  | zero => rw [T_zero, one_smul]
  | succ i ih => rw [T_add, mul_smul, hM, ih]
  | pred i ih =>
    have h : (T (-(i : ℤ) - 1) : ℤ[T;T⁻¹]) * T 1 = T (-(i : ℤ)) := by
      rw [← T_add, sub_add_cancel]
    calc (T (-(i : ℤ) - 1) : ℤ[T;T⁻¹]) • m = (T (-(i : ℤ) - 1) * T 1 : ℤ[T;T⁻¹]) • m := by
          rw [mul_smul, hM]
      _ = m := by rw [h, ih]

/-- A linear map from the Alexander module to a module on which `T` acts as the identity takes
the same value on the class of an element of the kernel and on the classes of its conjugates in
`G`. -/
theorem Module.map_mk_conj (hM : ∀ m : M, (T 1 : ℤ[T;T⁻¹]) • m = m)
    (F : Alexander.Module n hn →ₗ[ℤ[T;T⁻¹]] M) (g : G) (k : n.ker) :
    F (Module.mk n hn ⟨g * k * g⁻¹, (MonoidHom.normal_ker n).conj_mem k k.2 g⟩) =
      F (Module.mk n hn k) := by
  rw [← T_smul_mk n hn g k, map_smul, T_smul_eq_self hM]

/-- A linear map `F` from the Alexander module to a module on which `T` acts as the identity
extends to a homomorphism from the whole group: for `μ : G` that `n` sends to the generator `1`,
it sends `g` to the value of `F` at the class of `g * (μ ^ n g)⁻¹`. -/
noncomputable def Module.trivialLift (hM : ∀ m : M, (T 1 : ℤ[T;T⁻¹]) • m = m)
    (F : Alexander.Module n hn →ₗ[ℤ[T;T⁻¹]] M) {μ : G} (hμ : n μ = Multiplicative.ofAdd 1) :
    G →* Multiplicative M where
  toFun g := Multiplicative.ofAdd (F (Module.mk n hn ⟨_, mul_zpow_inv_mem_ker n hμ g⟩))
  map_one' := by
    have h : (⟨_, mul_zpow_inv_mem_ker n hμ 1⟩ : n.ker) = 1 :=
      Subtype.ext (by simp)
    rw [h, Module.mk_one, map_zero, ofAdd_zero]
  map_mul' g h := by
    have e : (⟨_, mul_zpow_inv_mem_ker n hμ (g * h)⟩ : n.ker) =
        ⟨_, mul_zpow_inv_mem_ker n hμ g⟩ *
          ⟨μ ^ (n g).toAdd * (⟨_, mul_zpow_inv_mem_ker n hμ h⟩ : n.ker) * (μ ^ (n g).toAdd)⁻¹,
            (MonoidHom.normal_ker n).conj_mem _ (mul_zpow_inv_mem_ker n hμ h) _⟩ := by
      apply Subtype.ext
      change g * h * (μ ^ (n (g * h)).toAdd)⁻¹ =
        g * (μ ^ (n g).toAdd)⁻¹ * (μ ^ (n g).toAdd * (h * (μ ^ (n h).toAdd)⁻¹) *
          (μ ^ (n g).toAdd)⁻¹)
      rw [map_mul, toAdd_mul, zpow_add]
      group
    rw [e, Module.mk_mul, map_add, ofAdd_add, Module.map_mk_conj n hn hM F]

/-- **Maps to modules with trivial action of the variable vanish.**  Let `n : G → ℤ` be a
surjective homomorphism whose kernel is the commutator subgroup of `G`.  Every linear map from
the Alexander module of `(G, n)` to a module over the Laurent polynomials on which the variable
`T` acts as the identity is zero. -/
theorem Module.linearMap_eq_zero_of_ker_eq_commutator {G : Type*} [Group G]
    (n : G →* Multiplicative ℤ) (hn : Function.Surjective n) (hker : n.ker = commutator G)
    {M : Type*} [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M]
    (hM : ∀ m : M, (T 1 : ℤ[T;T⁻¹]) • m = m) (F : Alexander.Module n hn →ₗ[ℤ[T;T⁻¹]] M) :
    F = 0 := by
  obtain ⟨μ, hμ⟩ := hn (Multiplicative.ofAdd 1)
  refine Module.linearMap_ext n hn fun k => ?_
  have hk : (k : G) ∈ (Module.trivialLift n hn hM F hμ).ker :=
    Abelianization.commutator_subset_ker _ (hker ▸ k.2)
  have e : (⟨_, mul_zpow_inv_mem_ker n hμ (k : G)⟩ : n.ker) = k := by
    apply Subtype.ext
    change (k : G) * (μ ^ (n (k : G)).toAdd)⁻¹ = k
    rw [MonoidHom.mem_ker.1 k.2, toAdd_one, zpow_zero, inv_one, mul_one]
  have h0 : F (Module.mk n hn ⟨_, mul_zpow_inv_mem_ker n hμ (k : G)⟩) = 0 :=
    congrArg Multiplicative.toAdd (MonoidHom.mem_ker.1 hk)
  rw [e] at h0
  rw [h0, LinearMap.zero_apply]

end Alexander
