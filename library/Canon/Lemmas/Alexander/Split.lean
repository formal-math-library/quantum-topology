import Canon.Lemmas.Alexander.SplitExtension
import Canon.Lemmas.Alexander.GroupPolynomial

/-!
# The Alexander module of a split extension by the infinite cyclic group

For a group `N` with an action `θ` of the infinite cyclic group, the Alexander module of the
semidirect product `N ⋊ ℤ`, with its projection onto `ℤ`, is the abelianisation of `N` with `T`
acting through `θ` (`Alexander.Module.ofSplit`). In particular every module `M` over the Laurent
polynomials is the Alexander module of a group, the semidirect product `M ⋊ ℤ` in which `n : ℤ`
acts on `M` as `T ^ n` (`Alexander.Module.ofSplitModule`).
-/

namespace Alexander

open LaurentPolynomial SemidirectProduct

variable {N : Type*} [Group N] (θ : Multiplicative ℤ →* MulAut N)
  {A : Type*} [AddCommGroup A] [_root_.Module ℤ[T;T⁻¹] A]

/-- The linear map from the Alexander module of a split extension `N ⋊ ℤ` to a module `A` over
the Laurent polynomials that is induced by a homomorphism `f` from `N` to `A` turning the action
of `n : ℤ` on `N` into multiplication by `T ^ n`. -/
noncomputable def Module.ofSplitHom (f : N →* Multiplicative A)
    (hθ : ∀ (n : Multiplicative ℤ) (x : N),
      (f (θ n x)).toAdd = (T n.toAdd : ℤ[T;T⁻¹]) • (f x).toAdd) :
    Alexander.Module (rightHom : N ⋊[θ] Multiplicative ℤ →* Multiplicative ℤ)
      rightHom_surjective →ₗ[ℤ[T;T⁻¹]] A :=
  Module.liftLinear _ _ (f.comp (kerLeft θ)) (by
    intro g k
    have h1 : f (g.left * θ g.right (kerLeft θ k) * g.left⁻¹) = f (θ g.right (kerLeft θ k)) := by
      rw [map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left]
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, kerLeft_conj, h1, hθ]
    rfl)

theorem Module.ofSplitHom_mk (f : N →* Multiplicative A)
    (hθ : ∀ (n : Multiplicative ℤ) (x : N),
      (f (θ n x)).toAdd = (T n.toAdd : ℤ[T;T⁻¹]) • (f x).toAdd)
    (k : (rightHom : N ⋊[θ] Multiplicative ℤ →* Multiplicative ℤ).ker) :
    Module.ofSplitHom θ f hθ (Module.mk _ _ k) = (f (kerLeft θ k)).toAdd :=
  rfl

/-- The Alexander module of a split extension `N ⋊ ℤ` is the abelianisation of `N` with `T`
acting through the automorphism of `N`: it is linearly equivalent to every module `A` over the
Laurent polynomials that receives a surjective homomorphism `f` from `N` whose kernel is the
commutator subgroup of `N`, and which turns the action of `n : ℤ` on `N` into multiplication by
`T ^ n`. -/
noncomputable def Module.ofSplit (f : N →* Multiplicative A)
    (hθ : ∀ (n : Multiplicative ℤ) (x : N),
      (f (θ n x)).toAdd = (T n.toAdd : ℤ[T;T⁻¹]) • (f x).toAdd)
    (hsurj : Function.Surjective f) (hker : f.ker = commutator N) :
    Alexander.Module (rightHom : N ⋊[θ] Multiplicative ℤ →* Multiplicative ℤ)
      rightHom_surjective ≃ₗ[ℤ[T;T⁻¹]] A :=
  LinearEquiv.ofBijective (Module.ofSplitHom θ f hθ) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro y hy
      induction y using Module.induction_on with
      | h k =>
        rw [Module.ofSplitHom_mk] at hy
        have h1 : kerLeft θ k ∈ commutator N := by
          rw [← hker, MonoidHom.mem_ker]
          exact hy
        have h2 : k ∈ commutator (rightHom : N ⋊[θ] Multiplicative ℤ →* Multiplicative ℤ).ker := by
          rw [← map_commutator_mulEquiv (kerEquiv θ).symm]
          exact ⟨kerLeft θ k, h1, kerInl_kerLeft θ k⟩
        change Module.mk _ _ k = Module.mk _ _ 1
        rw [Module.mk_eq_mk_iff, mul_one]
        exact inv_mem h2
    · intro a
      obtain ⟨n, hn⟩ := hsurj (Multiplicative.ofAdd a)
      refine ⟨Module.mk _ _ (kerInl θ n), ?_⟩
      rw [Module.ofSplitHom_mk, kerLeft_kerInl, hn]
      rfl)

/-- Every module `M` over the Laurent polynomials is the Alexander module of a group: of the
semidirect product `M ⋊ ℤ` in which `n : ℤ` acts on `M` as multiplication by `T ^ n`, with its
projection onto `ℤ`. -/
noncomputable def Module.ofSplitModule (M : Type*) [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M] :
    Alexander.Module
      (rightHom : Multiplicative M ⋊[monomialAut M] Multiplicative ℤ →* Multiplicative ℤ)
      rightHom_surjective ≃ₗ[ℤ[T;T⁻¹]] M :=
  Module.ofSplit (monomialAut M) (MonoidHom.id (Multiplicative M)) (fun _ _ => rfl)
    Function.surjective_id (by
      rw [commutator_eq_bot]
      exact (MonoidHom.ker_eq_bot_iff _).2 Function.injective_id)

/-- The equivalence `Alexander.Module.ofSplitModule` sends the class of an element of the kernel
to its component in `M`. -/
theorem Module.ofSplitModule_mk (M : Type*) [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M]
    (k : (rightHom : Multiplicative M ⋊[monomialAut M] Multiplicative ℤ →*
      Multiplicative ℤ).ker) :
    Module.ofSplitModule M (Module.mk _ _ k) = (k.1.left).toAdd :=
  rfl

end Alexander
