/-
Euler vector fields along an ideal.
-/
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Operations

/-!
# Euler vector fields

A derivation `θ` of `A` with values in the ideal `I` that acts on `I / I ^ 2` as the identity acts
on `I ^ n / I ^ (n + 1)` as multiplication by `n`.

## Main results

* `ComplementaryLemmas.euler_sub_nsmul_mem`: `θ a - n a ∈ I ^ (n + 1)` for `a ∈ I ^ n`.
* `ComplementaryLemmas.euler_mem`: if no element outside `I` annihilates `I / I ^ 2`, then a derivation
  that acts on `I / I ^ 2` as the identity has values in `I`.
-/

namespace ComplementaryLemmas

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {I : Ideal A} {θ : Derivation k A A}

/-- **An Euler field acts on `I ^ n / I ^ (n + 1)` as multiplication by `n`.** -/
theorem euler_sub_nsmul_mem (h0 : ∀ a, θ a ∈ I) (h1 : ∀ a ∈ I, θ a - a ∈ I ^ 2) (n : ℕ) (a : A)
    (ha : a ∈ I ^ n) : θ a - n • a ∈ I ^ (n + 1) := by
  induction n generalizing a with
  | zero => simpa using h0 a
  | succ n ih =>
    rw [pow_succ] at ha
    induction ha using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy =>
      have h : θ (x * y) - (n + 1) • (x * y) = x * (θ y - y) + (θ x - n • x) * y := by
        rw [Derivation.leibniz]
        simp only [smul_eq_mul, nsmul_eq_mul]
        push_cast
        ring
      rw [h]
      refine add_mem ?_ ?_
      · have := Ideal.mul_mem_mul hx (h1 y hy)
        rwa [← pow_add] at this
      · have := Ideal.mul_mem_mul (ih x hx) hy
        rwa [← pow_succ] at this
    | add x _ y _ hx hy =>
      rw [map_add, smul_add, add_sub_add_comm]
      exact add_mem hx hy

/-- An Euler field preserves the powers of the ideal. -/
theorem euler_mem_pow (h0 : ∀ a, θ a ∈ I) (h1 : ∀ a ∈ I, θ a - a ∈ I ^ 2) (n : ℕ) (a : A)
    (ha : a ∈ I ^ n) : θ a ∈ I ^ n := by
  have h := add_mem (Ideal.pow_le_pow_right n.le_succ (euler_sub_nsmul_mem h0 h1 n a ha))
    (Submodule.smul_of_tower_mem (I ^ n) n ha)
  rwa [sub_add_cancel] at h

/-- If `I / I ^ 2` is a faithful module over `A / I`, then a derivation that acts on it as the
identity has values in `I`. -/
theorem euler_mem (hI : ∀ a, (∀ x ∈ I, a * x ∈ I ^ 2) → a ∈ I) (h1 : ∀ a ∈ I, θ a - a ∈ I ^ 2)
    (a : A) : θ a ∈ I := by
  refine hI _ fun x hx => ?_
  have h := sub_mem (h1 (a * x) (I.mul_mem_left a hx)) ((I ^ 2).mul_mem_left a (h1 x hx))
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
  convert h using 1
  ring

end ComplementaryLemmas
