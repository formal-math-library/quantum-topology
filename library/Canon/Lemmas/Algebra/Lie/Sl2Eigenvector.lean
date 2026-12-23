/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Algebra/Lie/Sl2.lean
  Copyright (c) 2024 Oliver Nash. Authors: Oliver Nash
-/
/-
Eigenvectors of the Cartan element of an `sl₂`-triple in a finite-dimensional representation.
-/
import Mathlib.Algebra.Lie.Sl2

/-!
# Eigenvectors of `h` in a finite-dimensional representation of an `sl₂`-triple

Mathlib's theory of `IsSl2Triple` treats primitive vectors.  Here are the consequences for an
arbitrary eigenvector `m` of `h` in a finite-dimensional representation in characteristic zero.

## Main statements

* `IsSl2Triple.lie_e_pow_succ_toEnd_f_of_lie_h`: the commutation of `e` with the powers of `f` on
  an eigenvector of `h`.
* `IsSl2Triple.exists_hasPrimitiveVectorWith_of_lie_h`: some power of `e` carries the eigenvector
  to a primitive vector.
* `IsSl2Triple.exists_int_of_lie_h`: the eigenvalue is an integer.
* `IsSl2Triple.pow_toEnd_f_ne_zero_of_pow_toEnd_e_eq_zero`: the next statement for an eigenvector
  killed by a power of `e`, in any representation.
* `IsSl2Triple.pow_toEnd_f_ne_zero_of_lie_h`, `IsSl2Triple.pow_toEnd_e_ne_zero_of_lie_h`: for an
  eigenvalue `b ≥ 0` the power `f ^ b` does not kill the eigenvector, and for an eigenvalue `-b`
  the power `e ^ b` does not.
-/

open LieModule

namespace IsSl2Triple

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M] {h e f : L} {m : M} {μ : R}

/-- On an eigenvector of `h` the powers of `f` shift the eigenvalue down by two. -/
theorem lie_h_pow_toEnd_f_of_lie_h (t : IsSl2Triple h e f) (hm : ⁅h, m⁆ = μ • m) (n : ℕ) :
    ⁅h, (toEnd R L M f ^ n) m⁆ = (μ - 2 * n) • (toEnd R L M f ^ n) m := by
  have h1 := lie_h_pow_toEnd_e (R := R) t.symm (m := m) (μ := -μ) (by rw [neg_lie, hm, neg_smul]) n
  rw [neg_lie, neg_eq_iff_eq_neg, ← neg_smul] at h1
  rw [h1]
  congr 1
  ring

/-- The commutation of `e` with the powers of `f` on an eigenvector of `h`. -/
theorem lie_e_pow_succ_toEnd_f_of_lie_h (t : IsSl2Triple h e f) (hm : ⁅h, m⁆ = μ • m) (n : ℕ) :
    ⁅e, (toEnd R L M f ^ (n + 1)) m⁆ =
      (toEnd R L M f ^ (n + 1)) ⁅e, m⁆ + ((n + 1) * (μ - n)) • (toEnd R L M f ^ n) m := by
  induction n with
  | zero =>
    simp only [zero_add, pow_one, toEnd_apply_apply, Nat.cast_zero, sub_zero, one_mul, pow_zero,
      Module.End.one_apply, leibniz_lie e, t.lie_e_f, hm]
    rw [add_comm]
  | succ n ih =>
    rw [pow_succ' _ (n + 1), Module.End.mul_apply, toEnd_apply_apply, leibniz_lie e, t.lie_e_f,
      t.lie_h_pow_toEnd_f_of_lie_h hm, ih, lie_add, lie_smul, ← toEnd_apply_apply R L M f,
      ← toEnd_apply_apply R L M f ((toEnd R L M f ^ n) m), ← Module.End.mul_apply,
      ← Module.End.mul_apply, ← pow_succ', ← pow_succ', add_comm, add_assoc, ← add_smul,
      Nat.cast_add, Nat.cast_one]
    congr 2
    ring

variable [IsDomain R] [Module.IsTorsionFree R M] [CharZero R]

/-- The power `f ^ b` does not kill a non-zero eigenvector of `h` with eigenvalue the natural
number `b` that some power of `e` kills; the representation may be infinite dimensional. -/
theorem pow_toEnd_f_ne_zero_of_pow_toEnd_e_eq_zero (t : IsSl2Triple h e f) {b : ℕ}
    (hp : ∃ p : ℕ, (toEnd R L M e ^ p) m = 0) (hm0 : m ≠ 0) (hm : ⁅h, m⁆ = (b : R) • m) :
    (toEnd R L M f ^ b) m ≠ 0 := by
  obtain ⟨p, hp⟩ := hp
  induction p generalizing m b with
  | zero => exact absurd (by simpa using hp) hm0
  | succ p ih =>
    by_cases he : ⁅e, m⁆ = 0
    · exact (⟨hm0, hm, he⟩ : t.HasPrimitiveVectorWith m (b : R)).pow_toEnd_f_ne_zero_of_eq_nat
        rfl le_rfl
    · intro hb
      have hm' : ⁅h, ⁅e, m⁆⁆ = ((b + 2 : ℕ) : R) • ⁅e, m⁆ := by
        rw [leibniz_lie, t.lie_h_e_smul R, smul_lie, hm, lie_smul, ← add_smul, Nat.cast_add,
          Nat.cast_ofNat, add_comm]
      refine ih he hm' ?_ ?_
      · rw [← toEnd_apply_apply R L M e, ← Module.End.mul_apply, ← pow_succ]
        exact hp
      · have h1 : (toEnd R L M f ^ (b + 1)) m = 0 := by
          rw [pow_succ', Module.End.mul_apply, hb, map_zero]
        have h2 : (toEnd R L M f ^ (b + 1 + 1)) m = 0 := by
          rw [pow_succ', Module.End.mul_apply, h1, map_zero]
        have h3 := t.lie_e_pow_succ_toEnd_f_of_lie_h hm (b + 1)
        rwa [h2, h1, lie_zero, smul_zero, add_zero, eq_comm] at h3

variable [IsNoetherian R M]

/-- In a finite-dimensional representation some power of `e` kills a given eigenvector of
`h`. -/
theorem exists_pow_toEnd_e_eq_zero (t : IsSl2Triple h e f) (hm : ⁅h, m⁆ = μ • m) :
    ∃ n : ℕ, (toEnd R L M e ^ n) m = 0 := by
  have hs : (Set.range fun n : ℕ => μ + 2 * n).Infinite := by
    rw [Set.infinite_range_iff fun n m => by simp]
    infer_instance
  by_contra! contra
  exact hs ((toEnd R L M h).eigenvectors_linearIndependent
    {x | ∃ n : ℕ, μ + 2 * n = x}
    (fun ⟨s, hs⟩ => (toEnd R L M e ^ Classical.choose hs) m)
    (fun ⟨r, hr⟩ => by simp [lie_h_pow_toEnd_e t hm, Classical.choose_spec hr, contra,
      Module.End.hasEigenvector_iff])).finite

/-- In a finite-dimensional representation some power of `e` carries a given eigenvector of `h`
to a primitive vector. -/
theorem exists_hasPrimitiveVectorWith_of_lie_h (t : IsSl2Triple h e f) (hm0 : m ≠ 0)
    (hm : ⁅h, m⁆ = μ • m) :
    ∃ p : ℕ, t.HasPrimitiveVectorWith ((toEnd R L M e ^ p) m) (μ + 2 * p) := by
  obtain ⟨p, hp0, hp1⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun n => (toEnd R L M e ^ n) m = 0) (by simpa using hm0) (t.exists_pow_toEnd_e_eq_zero hm)
  exact ⟨p, hp0, lie_h_pow_toEnd_e t hm p, (lie_e_pow_toEnd_e p).trans hp1⟩

/-- In a finite-dimensional representation the eigenvalues of `h` are integers. -/
theorem exists_int_of_lie_h (t : IsSl2Triple h e f) (hm0 : m ≠ 0) (hm : ⁅h, m⁆ = μ • m) :
    ∃ n : ℤ, μ = n := by
  obtain ⟨p, hp⟩ := t.exists_hasPrimitiveVectorWith_of_lie_h hm0 hm
  obtain ⟨n, hn⟩ := hp.exists_nat
  refine ⟨n - 2 * p, ?_⟩
  rw [Int.cast_sub, Int.cast_natCast, ← hn]
  simp

/-- In a finite-dimensional representation the power `f ^ b` does not kill a non-zero
eigenvector of `h` with eigenvalue the natural number `b`. -/
theorem pow_toEnd_f_ne_zero_of_lie_h (t : IsSl2Triple h e f) (hm0 : m ≠ 0) {b : ℕ}
    (hm : ⁅h, m⁆ = (b : R) • m) : (toEnd R L M f ^ b) m ≠ 0 :=
  t.pow_toEnd_f_ne_zero_of_pow_toEnd_e_eq_zero (t.exists_pow_toEnd_e_eq_zero hm) hm0 hm

/-- In a finite-dimensional representation the power `e ^ b` does not kill a non-zero
eigenvector of `h` with eigenvalue `-b`, for a natural number `b`. -/
theorem pow_toEnd_e_ne_zero_of_lie_h (t : IsSl2Triple h e f) (hm0 : m ≠ 0) {b : ℕ}
    (hm : ⁅h, m⁆ = (-(b : R)) • m) : (toEnd R L M e ^ b) m ≠ 0 :=
  t.symm.pow_toEnd_f_ne_zero_of_lie_h hm0 (by rw [neg_lie, hm, neg_smul, neg_neg])

end IsSl2Triple
