import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-!
# A chart of the ring of an overlap

The ring `P` of the overlap of two charts of a family of curves has, over the base `R`, a basis of
monomials in the coordinate `u` times finitely many elements, the first chart being spanned by
those of non-negative degree. This gives a linear projection to the chart, says that only `0` is
divisible by every power of `u` in the chart, and allows division by a monic polynomial in `u`.

## Main statements

* `DetCohomology.Weil.Chart.exists_pow_mul_mem`, `DetCohomology.Weil.Chart.eq_zero_of_forall`.
* `DetCohomology.Weil.Chart.exists_retraction_mul`: a linear left inverse of multiplication by a
  monic polynomial in the coordinate.
-/

open Polynomial Module

universe u

namespace DetCohomology.Weil

variable {R P : Type u} [CommRing R] [CommRing P] [Algebra R P]

/-- A chart with coordinate `u`: a subalgebra spanned by the monomials of non-negative degree in a
basis of `P` by monomials in `u`. -/
structure Chart (R : Type u) {P : Type u} [CommRing R] [CommRing P] [Algebra R P] (u : Pˣ) where
  /-- The functions on the chart. -/
  ring : Subalgebra R P
  /-- The number of generators over the polynomials in `u`. -/
  rank : ℕ
  /-- The basis of monomials. -/
  basis : Basis (Fin rank × ℤ) R P
  basis_apply : ∀ i k, basis (i, k) = ↑(u ^ k) * basis (i, 0)
  mem_iff : ∀ p, p ∈ ring ↔ ∀ i k, k < 0 → basis.repr p (i, k) = 0

namespace Chart

variable {u : Pˣ} (C : Chart R u)

theorem basis_mem {k : ℤ} (hk : 0 ≤ k) (i : Fin C.rank) : C.basis (i, k) ∈ C.ring := by
  refine (C.mem_iff _).2 fun j l hl ↦ ?_
  rw [Basis.repr_self, Finsupp.single_eq_of_ne]
  exact fun h ↦ absurd (congrArg Prod.snd h) (by omega)

/-- Multiplication by a power of the coordinate shifts the monomials. -/
theorem repr_zpow_mul (m : ℤ) (p : P) (i : Fin C.rank) (k : ℤ) :
    C.basis.repr (↑(u ^ m) * p) (i, k + m) = C.basis.repr p (i, k) := by
  suffices h : (Finsupp.lapply (i, k + m)).comp (C.basis.repr.toLinearMap.comp
      (LinearMap.mulLeft R (↑(u ^ m) : P))) =
      (Finsupp.lapply (i, k)).comp C.basis.repr.toLinearMap from LinearMap.congr_fun h p
  refine C.basis.ext fun x ↦ ?_
  obtain ⟨j, l⟩ := x
  have h : (↑(u ^ m) : P) * C.basis (j, l) = C.basis (j, l + m) := by
    rw [C.basis_apply j l, C.basis_apply j (l + m), ← mul_assoc, ← Units.val_mul, ← zpow_add,
      add_comm]
  simp [h, Finsupp.single_apply]

theorem coe_mem : (u : P) ∈ C.ring := by
  refine (C.mem_iff _).2 fun i k hk ↦ ?_
  have h := C.repr_zpow_mul 1 1 i (k - 1)
  rw [mul_one, zpow_one, sub_add_cancel] at h
  rw [h]
  exact (C.mem_iff 1).1 (one_mem _) i (k - 1) (by omega)

theorem pow_mem (n : ℕ) : (u : P) ^ n ∈ C.ring :=
  Subalgebra.pow_mem _ C.coe_mem n

theorem exists_pow_mul_mem (p : P) : ∃ n : ℕ, (u : P) ^ n * p ∈ C.ring := by
  classical
  obtain ⟨b, hb⟩ := ((C.basis.repr p).support.image Prod.snd).bddBelow
  refine ⟨b.natAbs, (C.mem_iff _).2 fun i k hk ↦ ?_⟩
  have h := C.repr_zpow_mul (b.natAbs : ℤ) p i (k - b.natAbs)
  rw [zpow_natCast, Units.val_pow_eq_pow_val, sub_add_cancel] at h
  rw [h]
  by_contra hne
  have := hb (Finset.mem_coe.2 (Finset.mem_image_of_mem Prod.snd (Finsupp.mem_support_iff.2 hne)))
  dsimp only at this
  omega

/-- Only `0` is, in the chart, divisible by every power of the coordinate. -/
theorem eq_zero_of_forall {p : P} (h : ∀ n : ℕ, ∃ y ∈ C.ring, p = (u : P) ^ n * y) : p = 0 := by
  refine C.basis.repr.map_eq_zero_iff.1 (Finsupp.ext fun ⟨i, k⟩ ↦ ?_)
  obtain ⟨y, hy, rfl⟩ := h (k.toNat + 1)
  have e := C.repr_zpow_mul ((k.toNat + 1 : ℕ) : ℤ) y i (k - (k.toNat + 1 : ℕ))
  rw [zpow_natCast, Units.val_pow_eq_pow_val, sub_add_cancel] at e
  rw [e]
  exact (C.mem_iff y).1 hy _ _ (by omega)

/-- A linear projection to the chart. -/
theorem exists_projection : ∃ r : P →ₗ[R] P, (∀ p, r p ∈ C.ring) ∧ ∀ p ∈ C.ring, r p = p := by
  classical
  refine ⟨C.basis.constr ℕ fun x ↦ if 0 ≤ x.2 then C.basis x else 0, fun p ↦ ?_, fun p hp ↦ ?_⟩
  · rw [Basis.constr_apply]
    refine Subalgebra.sum_mem _ fun x _ ↦ Subalgebra.smul_mem _ ?_ _
    split_ifs with h
    exacts [C.basis_mem h x.1, zero_mem _]
  · conv_rhs => rw [← C.basis.linearCombination_repr p]
    rw [Basis.constr_apply, Finsupp.linearCombination_apply]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    dsimp only
    rw [if_pos]
    by_contra hlt
    exact Finsupp.mem_support_iff.1 hx ((C.mem_iff p).1 hp x.1 x.2 (not_le.1 hlt))

/-- Division by a monic polynomial in the coordinate. -/
theorem exists_retraction_mul {q : R[X]} (hq : q.Monic) :
    ∃ D : P →ₗ[R] P, (∀ p, D p ∈ C.ring) ∧ ∀ p ∈ C.ring, D (aeval (u : P) q * p) = p := by
  classical
  let δ : ℕ → P := fun m ↦ aeval (u : P) ((X : R[X]) ^ m /ₘ q)
  let D : P →ₗ[R] P :=
    C.basis.constr ℕ fun x ↦ if 0 ≤ x.2 then δ x.2.toNat * C.basis (x.1, 0) else 0
  have hmem : ∀ f : R[X], aeval (u : P) f ∈ C.ring := fun f ↦
    Algebra.adjoin_le (Set.singleton_subset_iff.2 C.coe_mem) (Polynomial.aeval_mem_adjoin_singleton R _)
  refine ⟨D, fun p ↦ ?_, fun p hp ↦ ?_⟩
  · simp only [D, Basis.constr_apply]
    refine Subalgebra.sum_mem _ fun x _ ↦ Subalgebra.smul_mem _ ?_ _
    split_ifs
    exacts [mul_mem (hmem _) (C.basis_mem le_rfl _), zero_mem _]
  let Φ : Fin C.rank → R[X] →ₗ[R] P := fun i ↦
    (LinearMap.mulRight R (C.basis (i, 0))).comp (aeval (R := R) (u : P)).toLinearMap
  let Ψ : Fin C.rank → R[X] →ₗ[R] P := fun i ↦
    { toFun := fun f ↦ Φ i (f /ₘ q)
      map_add' := fun f g ↦ by
        rcases subsingleton_or_nontrivial R with h | h
        · simp [Subsingleton.elim _ (0 : R[X])]
        rw [← map_add, (div_modByMonic_unique (f /ₘ q + g /ₘ q) (f %ₘ q + g %ₘ q) hq ⟨?_,
          (degree_add_le _ _).trans_lt (max_lt (degree_modByMonic_lt f hq)
            (degree_modByMonic_lt g hq))⟩).1]
        rw [mul_add, add_add_add_comm, modByMonic_add_div, modByMonic_add_div]
      map_smul' := fun c f ↦ by
        rcases subsingleton_or_nontrivial R with h | h
        · simp [Subsingleton.elim _ (0 : R[X])]
        rw [RingHom.id_apply, ← map_smul, (div_modByMonic_unique (c • (f /ₘ q)) (c • (f %ₘ q)) hq
          ⟨?_, (degree_smul_le _ _).trans_lt (degree_modByMonic_lt f hq)⟩).1]
        rw [mul_smul_comm, ← smul_add, modByMonic_add_div] }
  have hD : ∀ i, D.comp (Φ i) = Ψ i := fun i ↦ by
    refine (Polynomial.basisMonomials R).ext fun m ↦ ?_
    have h : Φ i (X ^ m) = C.basis (i, (m : ℤ)) := by
      simp [Φ, C.basis_apply i m, zpow_natCast]
    simp only [Polynomial.coe_basisMonomials, ← X_pow_eq_monomial, LinearMap.comp_apply, h]
    simp [D, Ψ, Φ, δ, Basis.constr_basis]
  have key : ∀ i (f : R[X]), D (aeval (u : P) q * Φ i f) = Φ i f := fun i f ↦ by
    have h := LinearMap.congr_fun (hD i) (q * f)
    simp only [LinearMap.comp_apply, Ψ, LinearMap.coe_mk, AddHom.coe_mk,
      mul_divByMonic_cancel_left f hq] at h
    simpa [Φ, mul_assoc] using h
  rw [← C.basis.linearCombination_repr p, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx0 : 0 ≤ x.2 := by
    by_contra hlt
    exact Finsupp.mem_support_iff.1 hx ((C.mem_iff p).1 hp x.1 x.2 (not_le.1 hlt))
  lift x.2 to ℕ using hx0 with m hm
  have hΦ : Φ x.1 (X ^ m) = C.basis x := by
    show aeval (u : P) ((X : R[X]) ^ m) * C.basis (x.1, 0) = _
    rw [map_pow, aeval_X, ← Units.val_pow_eq_pow_val, ← zpow_natCast, hm, ← C.basis_apply]
  rw [mul_smul_comm, map_smul, ← hΦ, key]

end Chart

end DetCohomology.Weil
