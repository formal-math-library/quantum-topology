import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Good and complete filtrations

This file defines filtrations of a module over a polynomial ring whose variables have integral
degrees, such that the graded module is finitely generated.

## Main definitions

* `Koszul.IsGood`: such filtrations.
* `Koszul.IsComplete`: those which are also separated and complete.
-/

open MvPolynomial

namespace Koszul

/-- A filtration of a module over a polynomial ring whose variables have the degrees `β i`, with a
finitely generated graded module. -/
structure IsGood (A : Type*) [CommRing A] {n : ℕ} {M : Type*} [AddCommGroup M]
    [Module (MvPolynomial (Fin n) A) M] (β : Fin n → ℤ) (K : ℤ → AddSubgroup M) : Prop where
  monotone : Monotone K
  exists_mem (x : M) : ∃ m, x ∈ K m
  C_smul_mem {m : ℤ} {x : M} (a : A) : x ∈ K m → (C a : MvPolynomial (Fin n) A) • x ∈ K m
  X_smul_mem {m : ℤ} {x : M} (i : Fin n) :
    x ∈ K m → (X i : MvPolynomial (Fin n) A) • x ∈ K (m + β i)
  exists_generators : ∃ (r : ℕ) (e : Fin r → M) (d : Fin r → ℤ), (∀ l, e l ∈ K (d l)) ∧
    ∀ m, ∀ x ∈ K m, ∃ P : Fin r → MvPolynomial (Fin n) A,
      (∀ l, IsWeightedHomogeneous β (P l) (m - d l)) ∧ x - ∑ l, P l • e l ∈ K (m - 1)

/-- Such a filtration that is also separated and complete. -/
structure IsComplete (A : Type*) [CommRing A] {n : ℕ} {M : Type*} [AddCommGroup M]
    [Module (MvPolynomial (Fin n) A) M] (β : Fin n → ℤ) (K : ℤ → AddSubgroup M) : Prop
    extends IsGood A β K where
  eq_zero {x : M} : (∀ m, x ∈ K m) → x = 0
  exists_sum {m : ℤ} {x : ℕ → M} : (∀ r : ℕ, x r ∈ K (m - r)) →
    ∃ y, ∀ r : ℕ, y - ∑ i ∈ Finset.range r, x i ∈ K (m - r)

end Koszul
