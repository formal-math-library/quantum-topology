/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Invertible functions on open subsets of a factorial scheme

An invertible function on an open subset of an affine scheme with a factorial ring of functions is
a quotient of global functions without zeros on this subset.

## Main results

* `AlgebraicGeometry.exists_mul_eq_of_isUnit`
-/

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

variable {X : Scheme.{u}} {W : X.Opens}

theorem presheaf_map_map {U V : X.Opens} (h : V ≤ U) (h' : W ≤ V) (a : Γ(X, U)) :
    X.presheaf.map (homOfLE h').op (X.presheaf.map (homOfLE h).op a) =
      X.presheaf.map (homOfLE (h'.trans h)).op a :=
  (ConcreteCategory.congr_hom (X.presheaf.map_comp (homOfLE h).op (homOfLE h').op) a).symm

variable [IsAffine X]

/-- Near every point a function is the quotient of a global function by a power of another one. -/
theorem exists_mul_pow_eq (u : Γ(X, W)) {x : X} (hx : x ∈ W) :
    ∃ (f : Γ(X, ⊤)) (h : X.basicOpen f ≤ W) (n : ℕ) (t : Γ(X, ⊤)), x ∈ X.basicOpen f ∧
      X.presheaf.map (homOfLE h).op u * X.presheaf.map (homOfLE le_top).op (f ^ n) =
        X.presheaf.map (homOfLE le_top).op t := by
  obtain ⟨f, hf, hxf⟩ := (isAffineOpen_top X).exists_basicOpen_le ⟨x, hx⟩ trivial
  obtain ⟨n, t, h⟩ := IsLocalization.Away.surj f (X.presheaf.map (homOfLE hf).op u)
  exact ⟨f, hf, n, t, hxf, by
    rw [map_pow]
    exact h⟩

variable [IsIntegral X]

/-- If a function is the quotient of coprime global functions, then the denominator has no zeros. -/
theorem le_basicOpen_of_isRelPrime {u : Γ(X, W)} {p q : Γ(X, ⊤)} [DecompositionMonoid Γ(X, ⊤)]
    (hqp : IsRelPrime q p)
    (h : X.presheaf.map (homOfLE le_top).op q * u = X.presheaf.map (homOfLE le_top).op p) :
    W ≤ X.basicOpen q := fun x hx => by
  obtain ⟨f, hf, n, t, hxf, ht⟩ := exists_mul_pow_eq u hx
  have : Nonempty (X.basicOpen f) := ⟨⟨x, hxf⟩⟩
  have h1 : q * t = p * f ^ n :=
    map_injective_of_isIntegral X (homOfLE (le_top : X.basicOpen f ≤ ⊤)) <| by
      have h2 := congrArg (X.presheaf.map (homOfLE hf).op) h
      rw [map_mul, presheaf_map_map, presheaf_map_map] at h2
      rw [map_mul, map_mul, ← ht, ← mul_assoc, h2]
  obtain ⟨r, hr⟩ := hqp.dvd_of_dvd_mul_left ⟨t, h1.symm⟩
  have h3 : x ∈ X.basicOpen (f ^ n) := by
    rw [X.mem_basicOpen_top] at hxf ⊢
    rw [map_pow]
    exact hxf.pow n
  rw [hr, X.basicOpen_mul] at h3
  exact h3.1

/-- **An invertible function** on an open subset of an affine scheme with a factorial ring of
functions is a quotient of functions without zeros there. -/
theorem exists_mul_eq_of_isUnit [UniqueFactorizationMonoid Γ(X, ⊤)] {u : Γ(X, W)}
    (hu : IsUnit u) : ∃ p q : Γ(X, ⊤), W ≤ X.basicOpen p ∧ W ≤ X.basicOpen q ∧
      X.presheaf.map (homOfLE le_top).op q * u = X.presheaf.map (homOfLE le_top).op p := by
  by_cases hW : (W : Set X).Nonempty
  swap
  · obtain rfl := (Opens.not_nonempty_iff_eq_bot W).1 hW
    exact ⟨1, 1, bot_le, bot_le, Subsingleton.elim _ _⟩
  obtain ⟨x, hx⟩ := hW
  obtain ⟨f, hf, n, t, hxf, ht⟩ := exists_mul_pow_eq u hx
  have : Nonempty (X.basicOpen f) := ⟨⟨x, hxf⟩⟩
  have hf0 : f ^ n ≠ 0 := pow_ne_zero _ fun h => by
    rw [h, X.basicOpen_zero] at hxf
    exact hxf
  obtain ⟨q, p, c, hqp, hq, hp⟩ := UniqueFactorizationMonoid.exists_reduced_factors _ hf0 t
  have h : X.presheaf.map (homOfLE le_top).op q * u = X.presheaf.map (homOfLE le_top).op p := by
    refine map_injective_of_isIntegral X (homOfLE hf) ?_
    have hc : X.presheaf.map (homOfLE (le_top : X.basicOpen f ≤ ⊤)).op c ≠ 0 :=
      (map_ne_zero_iff _ (map_injective_of_isIntegral X _)).2 (left_ne_zero_of_mul (hq ▸ hf0))
    refine mul_left_cancel₀ hc ?_
    rw [map_mul, presheaf_map_map, presheaf_map_map, ← map_mul, hp, ← ht, ← hq, map_mul]
    ring
  refine ⟨p, q, le_basicOpen_of_isRelPrime (u := ↑hu.unit⁻¹) hqp.symm ?_,
    le_basicOpen_of_isRelPrime hqp h, h⟩
  rw [← h, mul_assoc, hu.mul_val_inv, mul_one]

end AlgebraicGeometry
