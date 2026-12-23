/-
Exponentials of an sl₂-triple of nilpotent elements.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.Nilpotent.Exp

/-!
# Exponentials of an sl₂-triple

In an algebra over `ℚ` the product `w = exp E · exp (-F) · exp E` of the exponentials of nilpotent
members of an `sl₂`-triple conjugates `E` to `-F`.  Over a field of characteristic zero the
members `E`, `F` of a triple in a finite-dimensional algebra are nilpotent.

## Main results

* `IsNilpotent.exp_mul_mul_exp_neg`: conjugation by an exponential when `(ad X)³ Y = 0`.
* `IsNilpotent.exp_triple_mul`: `w E = -F w`.
* `isNilpotent_of_lie_eq_smul`: nilpotency of eigenvectors of `ad H` in finite dimension.
-/

namespace IsNilpotent

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- Conjugation by an exponential, when the third iterated commutator vanishes. -/
theorem exp_mul_mul_exp_neg {X Y D D' : A} (hX : IsNilpotent X) (hD : X * Y - Y * X = D)
    (hD' : X * D - D * X = D') (h0 : X * D' - D' * X = 0) :
    exp X * Y * exp (-X) = Y + D + (2 : ℚ)⁻¹ • D' := by
  let L : Module.End ℚ A := LinearMap.mulLeft ℚ X
  let R : Module.End ℚ A := LinearMap.mulRight ℚ (-X)
  obtain ⟨n, hn⟩ := hX
  have hn' : (-X) ^ n = 0 := by rw [neg_pow, hn, mul_zero]
  have hL : L ^ n = 0 := by simp [L, LinearMap.pow_mulLeft, hn]
  have hR : R ^ n = 0 := by simp [R, LinearMap.pow_mulRight, hn']
  have hc : Commute L R := LinearMap.commute_mulLeft_right X (-X)
  have hsum : exp (L + R) Y = exp X * Y * exp (-X) := by
    rw [exp_add_of_commute hc ⟨n, hL⟩ ⟨n, hR⟩, Module.End.mul_apply, exp_eq_sum hL,
      exp_eq_sum hR, exp_eq_sum hn, exp_eq_sum hn']
    simp [L, R, LinearMap.pow_mulLeft, LinearMap.pow_mulRight, Finset.mul_sum, Finset.sum_mul,
      Finset.smul_sum, mul_assoc]
  have h1 : (L + R) Y = D := by simp [L, R, ← hD, sub_eq_add_neg]
  have h2 : (L + R) D = D' := by simp [L, R, ← hD', sub_eq_add_neg]
  have h3 : (L + R) D' = 0 := by simpa [L, R, sub_eq_add_neg] using h0
  have h4 : exp (L + R) Y = exp (L + R) • Y := rfl
  have p2 : ((L + R) ^ 2) Y = D' := by rw [pow_two, Module.End.mul_apply, h1, h2]
  have p3 : ((L + R) ^ 3) Y = 0 := by rw [pow_succ', Module.End.mul_apply, p2, h3]
  rw [← hsum, h4, exp_smul_eq_sum (k := 3) p3
    (hc.isNilpotent_add ⟨n, hL⟩ ⟨n, hR⟩)]
  simp [Finset.sum_range_succ, h1, p2]

/-- A factor that intertwines two nilpotent elements intertwines their exponentials. -/
theorem exp_mul_eq_mul_exp {X X' w : A} (hX : IsNilpotent X) (hX' : IsNilpotent X')
    (h : w * X = X' * w) : w * exp X = exp X' * w := by
  obtain ⟨n, hn⟩ := hX
  obtain ⟨m, hm⟩ := hX'
  rw [exp_eq_sum (pow_eq_zero_of_le (le_max_left n m) hn),
    exp_eq_sum (pow_eq_zero_of_le (le_max_right n m) hm), Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc]
  exact congrArg _ ((show SemiconjBy w X X' from h).pow_right i).eq

variable {E F H : A}

/-- The product `exp E · exp (-F) · exp E` of an `sl₂`-triple carries `E` to `-F`. -/
theorem exp_triple_mul (hE : IsNilpotent E) (hF : IsNilpotent F) (hEF : E * F - F * E = H)
    (hHE : H * E - E * H = (2 : ℚ) • E) (hHF : H * F - F * H = -((2 : ℚ) • F)) :
    exp E * exp (-F) * exp E * E = -F * (exp E * exp (-F) * exp E) := by
  have h1 : exp E * E = E * exp E := exp_mul_eq_mul_exp hE hE rfl |>.symm
  have h2 : exp (-F) * E * exp F = E + H - F := by
    have h := exp_mul_mul_exp_neg (X := -F) (Y := E) (D := H) (D' := -((2 : ℚ) • F))
      hF.neg (by rw [← hEF]; noncomm_ring) (by rw [← hHF]; noncomm_ring)
      (by simp [sub_self])
    rw [neg_neg] at h
    rw [h]
    module
  have h3 : exp E * F * exp (-E) = F + H - E := by
    rw [exp_mul_mul_exp_neg hE hEF (D' := -((2 : ℚ) • E)) (by rw [← hHE]; noncomm_ring)
      (by simp [sub_self])]
    module
  have h4 : exp E * H * exp (-E) = H - (2 : ℚ) • E := by
    rw [exp_mul_mul_exp_neg hE (D := -((2 : ℚ) • E)) (D' := 0) (by rw [← hHE]; noncomm_ring)
      (by simp [sub_self]) (by simp)]
    module
  have h5 : exp E * (E + H - F) * exp (-E) = -F := by
    rw [mul_sub, sub_mul, mul_add, add_mul, h3, h4, h1, mul_assoc, exp_mul_exp_neg_self hE,
      mul_one]
    module
  calc exp E * exp (-F) * exp E * E
      = exp E * exp (-F) * (E * exp E) := by rw [mul_assoc, h1]
    _ = exp E * (exp (-F) * E * (exp F * exp (-F))) * exp E := by
        rw [exp_mul_exp_neg_self hF, mul_one]; simp only [mul_assoc]
    _ = exp E * (E + H - F) * (exp (-E) * exp E) * (exp (-F) * exp E) := by
        rw [exp_neg_mul_exp_self hE, mul_one, ← h2]; simp only [mul_assoc]
    _ = exp E * (E + H - F) * exp (-E) * (exp E * exp (-F) * exp E) := by simp only [mul_assoc]
    _ = -F * (exp E * exp (-F) * exp E) := by rw [h5]

end IsNilpotent

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In a finite-dimensional algebra in characteristic zero a nonzero multiple of itself under
`ad H` is nilpotent. -/
theorem isNilpotent_of_lie_eq_smul {k A : Type*} [Field k] [CharZero k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] {H E : A} {c : k} (hc : c ≠ 0) (h : H * E - E * H = c • E) :
    IsNilpotent E := by
  let D : Module.End k A := LinearMap.mulLeft k H - LinearMap.mulRight k H
  have hpow : ∀ n : ℕ, D (E ^ n) = ((n : k) * c) • E ^ n := by
    intro n
    induction n with
    | zero => simp [D]
    | succ n ih =>
      simp only [D, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at ih ⊢
      calc H * E ^ (n + 1) - E ^ (n + 1) * H
          = (H * E ^ n - E ^ n * H) * E + E ^ n * (H * E - E * H) := by
            rw [pow_succ]; noncomm_ring
        _ = (((n + 1 : ℕ) : k) * c) • E ^ (n + 1) := by
            rw [ih, h, smul_mul_assoc, mul_smul_comm, ← pow_succ, ← add_smul]
            congr 1
            push_cast
            ring
  by_contra hnil
  simp only [IsNilpotent, not_exists] at hnil
  have hev : ∀ n : ℕ, D.HasEigenvalue ((n : k) * c) := fun n ↦
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 (hpow n), hnil n⟩
  exact Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (n : k) * c)
    (s := {μ : k | D.HasEigenvalue μ}) (fun a b hab ↦ Nat.cast_injective (mul_right_cancel₀ hc hab))
    hev (Module.End.finite_hasEigenvalue D)
