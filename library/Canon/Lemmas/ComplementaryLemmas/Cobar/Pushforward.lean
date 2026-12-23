import Canon.RingTheory.Frobenius.Trace
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Adjoints for Frobenius algebras

A linear functional `θ` that makes `A` a Frobenius algebra identifies `A` with its dual.  So every
linear map from `A` to an algebra with a linear functional has exactly one adjoint.
-/

open Module

namespace ComplementaryLemmas.Pushforward

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A] {θ : A →ₗ[K] K}

/-- An element is zero if all its products with another element on the left have value zero. -/
theorem eq_zero_of_mul_left (h : θ.IsFrobeniusTrace) {a : A} (ha : ∀ b, θ (b * a) = 0) : a = 0 :=
  Ideal.span_singleton_eq_bot.1 (h _ fun _ hx =>
    let ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hx
    hb ▸ ha b)

/-- The functionals `a ↦ θ (a * b)` are all linear functionals. -/
theorem exists_eq (h : θ.IsFrobeniusTrace) (φ : Dual K A) : ∃ b, ∀ a, φ a = θ (a * b) := by
  have h1 : Function.Injective ((LinearMap.mul K A).flip.compr₂ θ) := by
    refine (injective_iff_map_eq_zero _).2 fun b hb => eq_zero_of_mul_left h fun a => ?_
    exact congrArg (fun f : Dual K A => f a) hb
  obtain ⟨b, hb⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := K) (V := A)).symm).1 h1 φ
  exact ⟨b, fun a => congrArg (fun f : Dual K A => f a) hb.symm⟩

/-- An element is zero if all its products with another element on the right have value zero. -/
theorem eq_zero_of_mul_right (h : θ.IsFrobeniusTrace) {a : A} (ha : ∀ b, θ (a * b) = 0) : a = 0 :=
  (Module.forall_dual_apply_eq_zero_iff K a).1 fun φ =>
    let ⟨b, hb⟩ := exists_eq h φ
    (hb a).trans (ha b)

/-- Every linear map from `A` to an algebra with a linear functional has exactly one adjoint. -/
theorem existsUnique_adjoint (h : θ.IsFrobeniusTrace) {B : Type*} [Ring B] [Algebra K B]
    (τ : B →ₗ[K] K) (f : A →ₗ[K] B) :
    ∃! p : B →ₗ[K] A, ∀ b a, θ (p b * a) = τ (b * f a) := by
  have h1 : Function.Injective ((LinearMap.mul K A).compr₂ θ) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => eq_zero_of_mul_right h fun b => ?_
    exact congrArg (fun f : Dual K A => f b) ha
  let e := LinearEquiv.ofBijective _ ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := K) (V := A)).symm).1 h1⟩
  let q := ((LinearMap.mul K B).compr₂ τ).compl₂ f
  have hq : ∀ b a, e (e.symm (q b)) a = q b a := fun b a =>
    congrArg (fun f : Dual K A => f a) (e.apply_symm_apply _)
  exact ⟨e.symm.toLinearMap ∘ₗ q, hq, fun p hp =>
    LinearMap.ext fun b => e.injective (LinearMap.ext fun a => (hp b a).trans (hq b a).symm)⟩

end ComplementaryLemmas.Pushforward
