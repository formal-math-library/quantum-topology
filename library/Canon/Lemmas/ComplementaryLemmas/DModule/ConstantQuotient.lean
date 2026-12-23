/-
The largest constant quotient of a module with a connection.
-/
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The largest constant quotient of a module with a connection

Let `A` be an algebra over a field `k` such that no ideal except `0` and `A` is stable under all
derivations, and such that only the constants are killed by all derivations.  This holds for the
functions on a smooth connected affine variety over an algebraically closed field of characteristic
zero.  Let `M` be an `A`-module on which derivations act, and let `H` be a finite-dimensional space
of horizontal functionals `M → A`.  Then every `k`-linear map `H → A` is the evaluation at an
element of `M`.  So the quotient of `M` by the common kernel of all horizontal functionals is the
dual space of `H` tensored with `A`.

## Main results

All names are in `ComplementaryLemmas.ConstantQuotient`.

* `surjective_pi`: horizontal functionals that are independent over the constants take every family
  of values.
* `exists_eval_eq`: every linear map from `H` to `A` is an evaluation.
* `eq_bot_or_eq_top_of_stable`, `mem_range_of_derivation_eq_zero`: the functions on the affine line
  have the two properties that are asked of `A`.
-/

namespace ComplementaryLemmas.ConstantQuotient

variable {k A M : Type*} [Field k] [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M]

/-- **Horizontal functionals that are linearly independent over the constants take every family of
values.** -/
theorem surjective_pi
    (hA : ∀ I : Ideal A, (∀ θ : Derivation k A A, ∀ a ∈ I, θ a ∈ I) → I = ⊥ ∨ I = ⊤)
    (hk : ∀ a : A, (∀ θ : Derivation k A A, θ a = 0) → a ∈ Set.range (algebraMap k A))
    (nabla : Derivation k A A → M → M) {n : ℕ} (φ : Fin n → M →ₗ[A] A)
    (hφ : ∀ i θ m, φ i (nabla θ m) = θ (φ i m)) (hli : LinearIndependent k φ) :
    Function.Surjective (LinearMap.pi φ) := by
  induction n with
  | zero => exact fun v => ⟨0, Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨htail, h0⟩ := linearIndependent_finSucc.1 hli
    have hs := ih (Fin.tail φ) (fun i => hφ i.succ) htail
    have mem_ker (m : M) :
        m ∈ LinearMap.ker (LinearMap.pi (Fin.tail φ)) ↔ ∀ i, φ (Fin.succ i) m = 0 := funext_iff
    rcases hA ((LinearMap.ker (LinearMap.pi (Fin.tail φ))).map (φ 0)) (by
      rintro θ _ ⟨m, hm, rfl⟩
      refine ⟨nabla θ m, (mem_ker _).2 fun i => ?_, hφ 0 θ m⟩
      rw [hφ, (mem_ker m).1 hm, map_zero]) with h | h
    · refine absurd ?_ h0
      choose e he using fun i => hs (Pi.single i (1 : A))
      have hei (i j : Fin n) : φ j.succ (e i) = (Pi.single i (1 : A) : Fin n → A) j :=
        congrFun (he i) j
      have hsum (m : M) : φ 0 m = ∑ i, φ i.succ m * φ 0 (e i) := by
        have hm : φ 0 (m - ∑ i, φ i.succ m • e i) = 0 := by
          rw [← Submodule.mem_bot A, ← h]
          refine Submodule.mem_map_of_mem ((mem_ker _).2 fun j => ?_)
          simp only [map_sub, map_sum, map_smul, hei, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
            mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, sub_self]
        rwa [map_sub, sub_eq_zero, map_sum, Finset.sum_congr rfl fun i _ => map_smul (φ 0) _ _] at hm
      choose c hc using fun i => hk (φ 0 (e i)) fun θ => by
        rw [← hφ, hsum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hφ, hei, Pi.single_apply]
        split_ifs
        · rw [Derivation.map_one_eq_zero, zero_mul]
        · rw [map_zero, zero_mul]
      have h1 : φ 0 = ∑ i, c i • Fin.tail φ i := LinearMap.ext fun m => by
        rw [hsum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [LinearMap.smul_apply, Algebra.smul_def, hc, mul_comm]
        rfl
      rw [h1]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    · intro v
      obtain ⟨m, hm⟩ := hs (Fin.tail v)
      obtain ⟨x, hx, hx'⟩ : v 0 - φ 0 m ∈
          (LinearMap.ker (LinearMap.pi (Fin.tail φ))).map (φ 0) := h ▸ Submodule.mem_top
      refine ⟨m + x, funext fun i => ?_⟩
      rw [LinearMap.pi_apply, map_add]
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [hx', add_sub_cancel]
      · rw [(mem_ker x).1 hx, add_zero]
        exact congrFun hm i

/-- **Every linear map from a finite-dimensional space of horizontal functionals to the functions is
the evaluation at an element of the module.**  The space is given as a vector space `H` with an
injective map `φ` to the functionals. -/
theorem exists_eval_eq
    (hA : ∀ I : Ideal A, (∀ θ : Derivation k A A, ∀ a ∈ I, θ a ∈ I) → I = ⊥ ∨ I = ⊤)
    (hk : ∀ a : A, (∀ θ : Derivation k A A, θ a = 0) → a ∈ Set.range (algebraMap k A))
    (nabla : Derivation k A A → M → M) {H : Type*} [AddCommGroup H] [Module k H]
    [FiniteDimensional k H] (φ : H →ₗ[k] M →ₗ[A] A) (hφ : Function.Injective φ)
    (hH : ∀ h θ m, φ h (nabla θ m) = θ (φ h m)) (f : H →ₗ[k] A) :
    ∃ m : M, ∀ h : H, f h = φ h m := by
  let b := Module.finBasis k H
  obtain ⟨m, hm⟩ := surjective_pi hA hk nabla (fun i => φ (b i)) (fun i => hH (b i))
    (b.linearIndependent.map' φ (LinearMap.ker_eq_bot.2 hφ)) fun i => f (b i)
  let ev : H →ₗ[k] A :=
    { toFun := fun h => φ h m
      map_add' := fun h h' => by rw [map_add, LinearMap.add_apply]
      map_smul' := fun c h => by rw [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  exact ⟨m, DFunLike.congr_fun (b.ext fun i => (congrFun hm i).symm : f = ev)⟩

/-- `exists_eval_eq` for a subspace of the functionals. -/
theorem exists_eval_eq_of_submodule
    (hA : ∀ I : Ideal A, (∀ θ : Derivation k A A, ∀ a ∈ I, θ a ∈ I) → I = ⊥ ∨ I = ⊤)
    (hk : ∀ a : A, (∀ θ : Derivation k A A, θ a = 0) → a ∈ Set.range (algebraMap k A))
    (nabla : Derivation k A A → M → M) (H : Submodule k (M →ₗ[A] A)) [Module.Finite k H]
    (hH : ∀ φ ∈ H, ∀ θ m, φ (nabla θ m) = θ (φ m)) (f : H →ₗ[k] A) :
    ∃ m : M, ∀ φ : H, f φ = (φ : M →ₗ[A] A) m :=
  exists_eval_eq (H := H) hA hk nabla H.subtype H.subtype_injective (fun φ => hH φ.1 φ.2) f

section Line

open Polynomial

variable [CharZero k]

/-- On the affine line only the zero ideal and the whole ring are stable under derivations. -/
theorem eq_bot_or_eq_top_of_stable (I : Ideal k[X])
    (hI : ∀ θ : Derivation k k[X] k[X], ∀ a ∈ I, θ a ∈ I) : I = ⊥ ∨ I = ⊤ := by
  refine or_iff_not_imp_left.2 fun h => ?_
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    rcases eq_or_ne (derivative p) 0 with hd | hd
    · obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 (derivative_eq_zero.1 hd)
      exact Ideal.eq_top_of_isUnit_mem I hp
        (isUnit_C.2 (isUnit_iff_ne_zero.2 fun hc => hp0 (by rw [hc, C_0])))
    · have hlt : (derivative p).natDegree < n := hn ▸ natDegree_derivative_lt fun h0 => hd <| by
        rw [eq_C_of_natDegree_eq_zero h0, derivative_C]
      exact ih _ hlt _ (hI derivative' p hp) hd rfl

/-- On the affine line only the constants are killed by all derivations. -/
theorem mem_range_of_derivation_eq_zero (a : k[X])
    (ha : ∀ θ : Derivation k k[X] k[X], θ a = 0) : a ∈ Set.range (algebraMap k k[X]) :=
  natDegree_eq_zero.1 (derivative_eq_zero.1 (ha derivative'))

end Line

end ComplementaryLemmas.ConstantQuotient
