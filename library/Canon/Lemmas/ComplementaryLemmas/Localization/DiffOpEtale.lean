import Canon.Lemmas.ComplementaryLemmas.Localization.DiffOpLocalization
import Mathlib.RingTheory.RingHom.Etale

/-!
# Differential operators along étale homomorphisms

Let `φ : A → B` be a homomorphism of commutative rings over `k`.  If `φ` is étale, every
differential operator on `A` extends to exactly one on `B`.  If `B` is the localization of `A` at an
element `f`, and `A` is noetherian of finite type over `k`, every differential operator on `B` comes
from `A` up to a power of `f`.

The rings are algebras over `k` through homomorphisms that are part of the data, so that the results
apply to the functions on the open subsets of a scheme.

## Main results

* `ComplementaryLemmas.Localization.IsDiffOp.exists_extension`: extension along étale homomorphisms.
* `ComplementaryLemmas.Localization.IsDiffOp.ext_of_formallyEtale`: uniqueness of the extension.
* `ComplementaryLemmas.Localization.IsDiffOp.exists_lift`: lifts from a localization.
-/

open Algebra

noncomputable section

namespace ComplementaryLemmas.Localization

section Algebra

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B]

/-- Every differential operator has an order. -/
theorem exists_order {P : Module.End k A} (hP : P ∈ diffOp k A) :
    ∃ n, P ∈ diffOpOrderLT (AlgHom.id k A) n := by
  refine (Submodule.mem_iSup_of_directed _ (Monotone.directed_le ?_)).1 hP
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n with
  | zero => exact bot_le
  | succ n ih => exact fun P hP b ↦ ih (hP b)

/-- A differential operator on `A` followed by the map to `B`. -/
theorem algebraMap_comp_mem (n : ℕ) (P : Module.End k A)
    (hP : P ∈ diffOpOrderLT (AlgHom.id k A) n) :
    (IsScalarTower.toAlgHom k A B).toLinearMap ∘ₗ P ∈
      diffOpOrderLT (IsScalarTower.toAlgHom k A B) n := by
  induction n generalizing P with
  | zero => exact (Submodule.mem_bot _).2 (by rw [(Submodule.mem_bot _).1 hP, LinearMap.comp_zero])
  | succ n ih =>
    intro b
    convert ih _ (hP b) using 1
    ext a
    simp [diffOpCommutator]

/-- The map from `A` to `B` followed by a differential operator on `B`. -/
theorem comp_algebraMap_mem (n : ℕ) (Q : Module.End k B)
    (hQ : Q ∈ diffOpOrderLT (AlgHom.id k B) n) :
    Q ∘ₗ (IsScalarTower.toAlgHom k A B).toLinearMap ∈
      diffOpOrderLT (IsScalarTower.toAlgHom k A B) n := by
  induction n generalizing Q with
  | zero => exact (Submodule.mem_bot _).2 (by rw [(Submodule.mem_bot _).1 hQ, LinearMap.zero_comp])
  | succ n ih =>
    intro b
    convert ih _ (hQ (algebraMap A B b)) using 1
    ext a
    simp [diffOpCommutator]

end Algebra

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]

/-- An additive map of a ring into itself is a differential operator for a map from `k`. -/
def IsDiffOp (ι : k →+* A) (P : AddMonoid.End A) : Prop :=
  letI := ι.toAlgebra
  ∃ Q : Module.End k A, Q ∈ diffOp k A ∧ ∀ a, Q a = P a

variable {φ : A →+* B} {ι : k →+* A} {ι' : k →+* B} (h : φ.comp ι = ι')
include h

/-- A differential operator extends along an étale homomorphism. -/
theorem IsDiffOp.exists_extension (hφ : φ.FormallyEtale) {P : AddMonoid.End A}
    (hP : IsDiffOp ι P) : ∃ Q, IsDiffOp ι' Q ∧ ∀ a, Q (φ a) = φ (P a) := by
  subst h
  let := ι.toAlgebra
  let := φ.toAlgebra
  let := (φ.comp ι).toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun _ ↦ rfl
  have : FormallyEtale A B := hφ
  obtain ⟨P', hP', h⟩ := hP
  obtain ⟨n, hn⟩ := exists_order hP'
  obtain ⟨Q, hQ, hQP⟩ := exists_diffOp_extension n _ (algebraMap_comp_mem (B := B) n P' hn)
  refine ⟨Q.toAddMonoidHom, ⟨Q, Submodule.mem_iSup_of_mem n hQ, fun _ ↦ rfl⟩, fun a ↦ ?_⟩
  exact (hQP a).trans (congrArg φ (h a))

/-- Differential operators that agree on the image of an étale homomorphism are equal. -/
theorem IsDiffOp.ext_of_formallyEtale (hφ : φ.FormallyEtale) {Q Q' : AddMonoid.End B}
    (hQ : IsDiffOp ι' Q) (hQ' : IsDiffOp ι' Q') (hQQ' : ∀ a, Q (φ a) = Q' (φ a)) : Q = Q' := by
  subst h
  let := ι.toAlgebra
  let := φ.toAlgebra
  let := (φ.comp ι).toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun _ ↦ rfl
  have : FormallyEtale A B := hφ
  obtain ⟨P, hP, h⟩ := hQ
  obtain ⟨P', hP', h'⟩ := hQ'
  obtain ⟨n, hn⟩ := exists_order (sub_mem hP hP')
  have := diffOp_eq_zero n _ hn fun a ↦ by
    change P (φ a) - P' (φ a) = 0
    rw [h, h', hQQ', sub_self]
  ext b
  rw [← h, ← h']
  exact sub_eq_zero.1 (LinearMap.congr_fun this b)

/-- Up to a power of `f`, a differential operator on the localization at `f` comes from the ring. -/
theorem IsDiffOp.exists_lift (f : A) (hf : letI := φ.toAlgebra; IsLocalization.Away f B)
    (hι : ι.FiniteType) [IsNoetherianRing A] {Q : AddMonoid.End B} (hQ : IsDiffOp ι' Q) :
    ∃ m, ∃ P, IsDiffOp ι P ∧ ∀ a, φ (P a) = φ f ^ m * Q (φ a) := by
  subst h
  let := ι.toAlgebra
  let := φ.toAlgebra
  let := (φ.comp ι).toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun _ ↦ rfl
  have : FiniteType k A := hι
  have : IsLocalization.Away f B := hf
  obtain ⟨Q', hQ', h⟩ := hQ
  obtain ⟨n, hn⟩ := exists_order hQ'
  obtain ⟨m, P, hP, hPQ⟩ := exists_diffOp_lift f (comp_algebraMap_mem (A := A) n Q' hn)
  refine ⟨m, P.toAddMonoidHom, ⟨P, Submodule.mem_iSup_of_mem n hP, fun _ ↦ rfl⟩, fun a ↦ ?_⟩
  exact (hPQ a).trans (congrArg (φ f ^ m * ·) (h (φ a)))

omit h in
/-- A differential operator that becomes zero in the localization at `f` is killed by a power of
`f`. -/
theorem IsDiffOp.exists_pow_mul_eq_zero (f : A)
    (hf : letI := φ.toAlgebra; IsLocalization.Away f B) (hι : ι.FiniteType)
    {P : AddMonoid.End A} (hP : IsDiffOp ι P) (h : ∀ a, φ (P a) = 0) :
    ∃ m, ∀ a, f ^ m * P a = 0 := by
  let := ι.toAlgebra
  let := φ.toAlgebra
  have : FiniteType k A := hι
  have : IsLocalization.Away f B := hf
  obtain ⟨P', hP', h'⟩ := hP
  obtain ⟨n, hn⟩ := exists_order hP'
  obtain ⟨m, hm⟩ := exists_pow_smul_eq_zero f hn fun a ↦ by
    obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers f) B (P' a)).1 (h' a ▸ h a)
    exact ⟨m, hm⟩
  exact ⟨m, fun a ↦ h' a ▸ LinearMap.congr_fun hm a⟩

end ComplementaryLemmas.Localization
