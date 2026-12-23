/-
Multiplicative invariants of trivial representations.
-/
import Canon.Lemmas.Comodule.Abelian
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Bialgebra.Basic

/-!
# Multiplicative invariants of trivial representations

An invariant of representations with values in a group that is multiplicative in short exact
sequences takes on a trivial representation of dimension `n` the `n`-th power of its value on
the trivial line.

## Main definitions

* `FDComod.trivialRep`: a vector space with the trivial coaction.

## Main results

* `FDComod.eq_pow_finrank_of_trivial`.
-/

noncomputable section

open CategoryTheory TensorProduct

universe u v

namespace FDComod

variable {k : Type u} [Field k] (A : Type v) [CommRing A] [Bialgebra k A]

/-- A finite-dimensional vector space as a trivial representation. -/
def trivialRep (W : Type u) [AddCommGroup W] [Module k W] [Module.Finite k W] : FDComod k A where
  carrier := W
  coact := (TensorProduct.mk k W A).flip 1
  coassoc := LinearMap.ext fun x ↦ by simp [Algebra.TensorProduct.one_def]
  counit := LinearMap.ext fun x ↦ by simp

variable {A}

/-- A multiplicative invariant is trivial on a zero representation. -/
theorem eq_one_of_subsingleton {G : Type*} [Group G] (D : FDComod k A → G)
    (hD : ∀ S : ShortComplex (FDComod k A), S.ShortExact → D S.X₂ = D S.X₁ * D S.X₃)
    (V : FDComod k A) [Subsingleton V] : D V = 1 := by
  have h : (ShortComplex.mk (0 : V ⟶ V) (0 : V ⟶ V) Limits.zero_comp).ShortExact :=
    shortExact_of_range_eq_ker _ _ _ (fun a b _ ↦ Subsingleton.elim a b)
      (fun a ↦ ⟨a, Subsingleton.elim _ _⟩) (Subsingleton.elim _ _)
  exact mul_eq_left.1 (hD _ h).symm

/-- A multiplicative invariant of a trivial representation is a power of that of the line. -/
theorem eq_pow_finrank_of_trivial {G : Type*} [Group G] (D : FDComod k A → G)
    (hD : ∀ S : ShortComplex (FDComod k A), S.ShortExact → D S.X₂ = D S.X₁ * D S.X₃)
    (V : FDComod k A) (hV : ∀ x : V, V.coact x = x ⊗ₜ[k] 1) :
    D V = D (trivialRep (k := k) A k) ^ Module.finrank k V := by
  induction h : Module.finrank k V generalizing V with
  | zero =>
    have : Subsingleton V := Module.finrank_zero_iff.1 h
    rw [pow_zero, eq_one_of_subsingleton D hD V]
  | succ n ih =>
    have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    let i : trivialRep (k := k) A k ⟶ V := ofHom (M := trivialRep (k := k) A k) (N := V)
      (LinearMap.toSpanSingleton k V v) (LinearMap.ext fun (c : k) ↦ by
        show V.coact (c • v) = (LinearMap.toSpanSingleton k V v).rTensor A (c ⊗ₜ[k] 1)
        rw [hV]
        simp)
    have hi : Function.Injective (Hom.toLinearMap i) := smul_left_injective k hv
    have hS := shortExact_cokernelπ i hi
    have hdim : Module.finrank k V =
        Module.finrank k (trivialRep (k := k) A k) + Module.finrank k (cokernel i) :=
      finrank_of_shortExact hS
    have h1 : Module.finrank k (trivialRep (k := k) A k) = 1 := Module.finrank_self k
    have hc : ∀ x : cokernel i, (cokernel i).coact x = x ⊗ₜ[k] 1 := fun x ↦ by
      obtain ⟨m, rfl⟩ := cokernelπ_surjective i x
      rw [Hom.comm_apply, hV, LinearMap.rTensor_tmul]
    rw [hD _ hS, ih (cokernel i) hc (by omega), pow_succ']

end FDComod
