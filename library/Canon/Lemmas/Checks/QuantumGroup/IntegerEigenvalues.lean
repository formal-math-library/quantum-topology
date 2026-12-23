/-
Operators whose binomial polynomials satisfy a linear recurrence have integer eigenvalues.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Diagonalisable operators with integer eigenvalues

Let `H` be an operator on a finite-dimensional vector space over a field of characteristic zero,
and write `B m` for its binomial polynomial `H (H - 1) ⋯ (H - m + 1) / m!`.  When the `B m`
satisfy a linear recurrence `B (m + n) + ∑ i, S i * B (m + c i) = 0` with `c i < n` for all large
`m`, the coefficients `S i` being operators, then `H` is diagonalisable with integer eigenvalues.
After division by falling factorials the recurrence is a polynomial identity in `m`, and at
`m = -n` only its first term is left.

* `Checks.IntegerEigenvalues.iSup_eigenspace_intCast_eq_top`: the statement just described.
* `Checks.IntegerEigenvalues.exists_forall_ge_eq_zero`: operators that move the eigenvalues of
  `H` by `2 m` vanish for large `m`.
* `Checks.IntegerEigenvalues.iSup_iInf_eigenspace_eq_top`: commuting diagonalisable operators are
  simultaneously diagonalisable.
-/

open Polynomial

namespace Checks.IntegerEigenvalues

/-- A polynomial with coefficients in an algebra over a field of characteristic zero that
vanishes at all large natural numbers vanishes at all scalars. -/
theorem eval₂_algebraMap_eq_zero {k A : Type*} [Field k] [CharZero k] [Ring A] [Algebra k A]
    (p : A[X]) (M : ℕ)
    (h : ∀ m : ℕ, M ≤ m → p.eval₂ (RingHom.id A) (algebraMap k A (m : k)) = 0) (x : k) :
    p.eval₂ (RingHom.id A) (algebraMap k A x) = 0 := by
  have key : ∀ (φ : Module.Dual k A) (y : k), φ (p.eval₂ (RingHom.id A) (algebraMap k A y)) =
      (∑ i ∈ Finset.range (p.natDegree + 1), C (φ (p.coeff i)) * X ^ i : k[X]).eval y := by
    intro φ y
    rw [eval₂_eq_sum_range, eval_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, ← map_pow, ← Algebra.commutes, ← Algebra.smul_def,
      map_smul, smul_eq_mul, mul_comm, RingHom.id_apply]
  rw [← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  rw [key]
  have h0 : (∑ i ∈ Finset.range (p.natDegree + 1), C (φ (p.coeff i)) * X ^ i : k[X]) = 0 := by
    refine eq_zero_of_infinite_isRoot _ (Set.Infinite.mono ?_
      ((Set.Ici_infinite M).image (Nat.cast_injective (R := k)).injOn))
    rintro _ ⟨m, hm, rfl⟩
    change IsRoot _ _
    rw [IsRoot.def, ← key, h m hm, map_zero]
  rw [h0, eval_zero]

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- A linear recurrence between the binomial polynomials of an operator `H` gives an equation for
`H` whose roots are distinct integers. -/
theorem exists_aeval_eq_zero [CharZero k] [FiniteDimensional k V] (H : Module.End k V)
    (B : ℕ → Module.End k V) (hB0 : B 0 = 1)
    (hB : ∀ m : ℕ, ((m : k) + 1) • B (m + 1) = B m * (H - algebraMap k _ (m : k)))
    (n M : ℕ) (s : Finset ℕ) (c : ℕ → ℕ) (hc : ∀ i ∈ s, c i < n) (S : ℕ → Module.End k V)
    (h : ∀ m, M ≤ m → B (m + n) + ∑ i ∈ s, S i * B (m + c i) = 0) :
    ∃ J : ℕ, aeval H ((descPochhammer k n).comp (X + (n : k[X])) * descPochhammer k J) = 0 := by
  set D : ℕ → Module.End k V := fun m => aeval H (descPochhammer k m) with hD
  have hsucc (m : ℕ) : D (m + 1) = D m * (H - algebraMap k _ (m : k)) := by
    simp only [hD]
    rw [descPochhammer_succ_right, map_mul, map_sub, aeval_X, map_natCast, map_natCast]
  have hBD (m : ℕ) : (m.factorial : k) • B m = D m := by
    induction m with
    | zero => simp [hD, hB0]
    | succ m ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, mul_comm, mul_smul, Nat.cast_add, Nat.cast_one, hB,
        ← smul_mul_assoc, ih, hsucc]
  have hadd (m c : ℕ) : D (m + c) =
      aeval (H - algebraMap k _ (m : k)) (descPochhammer k c) * D m := by
    simp only [hD]
    rw [← descPochhammer_mul, mul_comm, map_mul, aeval_comp, map_sub, aeval_X, map_natCast,
      map_natCast]
  let ev (x : k) : (Module.End k V)[X] →ₐ[k] Module.End k V :=
    eval₂AlgHom (AlgHom.id k _) (algebraMap k _ x) fun a => (Algebra.commutes x a).symm
  have hev (x : k) (p : (Module.End k V)[X]) :
      ev x p = p.eval₂ (RingHom.id _) (algebraMap k _ x) := rfl
  let T : (Module.End k V)[X] := C H - X
  let Q : (Module.End k V)[X] := aeval T (descPochhammer k n) +
    ∑ i ∈ s, C (S i) * (aeval (X + (n : (Module.End k V)[X])) (descPochhammer k (n - c i)) *
      aeval T (descPochhammer k (c i)))
  have hC (x : k) (a : Module.End k V) : ev x (C a) = a := by rw [hev, eval₂_C, RingHom.id_apply]
  have hX (x : k) : ev x X = algebraMap k _ x := by rw [hev, eval₂_X]
  have hQ (x : k) : ev x Q = aeval (H - algebraMap k _ x) (descPochhammer k n) +
      ∑ i ∈ s, S i * (algebraMap k _ ((descPochhammer k (n - c i)).eval (x + n)) *
        aeval (H - algebraMap k _ x) (descPochhammer k (c i))) := by
    have hT (p : k[X]) : ev x (aeval T p) = aeval (H - algebraMap k _ x) p := by
      rw [← aeval_algHom_apply, map_sub, hC, hX]
    have hn (p : k[X]) : ev x (aeval (X + (n : (Module.End k V)[X])) p) =
        algebraMap k _ (p.eval (x + n)) := by
      rw [← aeval_algHom_apply, map_add, hX, map_natCast, ← map_natCast (algebraMap k _),
        ← map_add, aeval_algebraMap_apply, coe_aeval_eq_eval]
    simp only [Q, map_add, map_sum, map_mul, hT, hn, hC]
  have hQD (m : ℕ) (hm : M ≤ m) : ev (m : k) Q * D m = 0 := by
    have h1 := congrArg (fun a => ((m + n).factorial : k) • a) (h m hm)
    simp only [smul_zero, smul_add, Finset.smul_sum] at h1
    rw [hQ, add_mul, ← hadd, ← hBD, ← h1, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := hc i hi
    have h3 := Nat.factorial_mul_descFactorial (n := m + n) (k := n - c i) (by omega)
    rw [show m + n - (n - c i) = m + c i by omega] at h3
    rw [mul_assoc, mul_assoc, ← hadd, ← hBD, ← Algebra.smul_def, smul_smul, ← Nat.cast_add,
      descPochhammer_eval_eq_descFactorial, ← Nat.cast_mul, mul_comm _ (Nat.factorial _), h3,
      mul_smul_comm]
  obtain ⟨J, hJ⟩ := IsArtinian.monotone_stabilizes (R := k) (M := V)
    ⟨fun m => OrderDual.toDual (LinearMap.range (D m)), monotone_nat_of_le_succ fun m => by
      change LinearMap.range (D (m + 1)) ≤ LinearMap.range (D m)
      rintro _ ⟨v, rfl⟩
      exact ⟨(H - algebraMap k _ (m : k)) v, by rw [hsucc, Module.End.mul_apply]⟩⟩
  refine ⟨J, ?_⟩
  have h0 (m : ℕ) (hm : max M J ≤ m) : ev (m : k) (Q * C (D J)) = 0 := by
    rw [map_mul, hC]
    refine LinearMap.ext fun v => ?_
    obtain ⟨w, hw⟩ : D J v ∈ LinearMap.range (D m) := by
      rw [← show LinearMap.range (D J) = LinearMap.range (D m) from
        hJ m (le_trans (le_max_right _ _) hm)]
      exact ⟨v, rfl⟩
    rw [Module.End.mul_apply, ← hw, ← Module.End.mul_apply, hQD m (le_trans (le_max_left _ _) hm),
      LinearMap.zero_apply, LinearMap.zero_apply]
  have h5 : ev (-(n : k)) (Q * C (D J)) = 0 :=
    eval₂_algebraMap_eq_zero (Q * C (D J)) (max M J) h0 (-(n : k))
  rw [map_mul, hC, hQ, Finset.sum_eq_zero, add_zero] at h5
  · rw [map_mul, aeval_comp, map_add, aeval_X, map_natCast]
    rwa [map_neg, sub_neg_eq_add, map_natCast] at h5
  · intro i hi
    rw [neg_add_cancel, descPochhammer_ne_zero_eval_zero _ (by have := hc i hi; omega), map_zero,
      zero_mul, mul_zero]

/-- Where a product of distinct linear factors of an operator vanishes, the eigenspaces of their
roots span. -/
theorem ker_aeval_prod_le_iSup_eigenspace {ι : Type*} (f : Module.End k V) (s : Finset ι)
    (a : ι → k) (ha : Set.InjOn a s) :
    LinearMap.ker (aeval f (∏ i ∈ s, (X - C (a i)))) ≤ ⨆ i ∈ s, f.eigenspace (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro v hv
    rw [Finset.prod_empty, map_one, LinearMap.mem_ker, Module.End.one_apply] at hv
    rw [hv]
    exact zero_mem _
  | insert i s hi ih =>
    have hcop : IsCoprime (X - C (a i)) (∏ j ∈ s, (X - C (a j))) := by
      refine IsCoprime.prod_right fun j hj => isCoprime_X_sub_C_of_isUnit_sub ?_
      refine (sub_ne_zero.2 fun h => hi ?_).isUnit
      rw [ha (Finset.mem_coe.2 (Finset.mem_insert_self i s))
        (Finset.mem_coe.2 (Finset.mem_insert_of_mem hj)) h]
      exact hj
    rw [Finset.prod_insert hi, ← sup_ker_aeval_eq_ker_aeval_mul_of_coprime f hcop,
      Finset.iSup_insert]
    refine sup_le_sup (fun v hv => ?_)
      (ih (ha.mono (Finset.coe_subset.2 (Finset.subset_insert i s))))
    rw [Module.End.mem_eigenspace_iff]
    simpa [sub_eq_zero] using hv

/-- An operator whose binomial polynomials satisfy a linear recurrence with operator coefficients
is diagonalisable with integer eigenvalues. -/
theorem iSup_eigenspace_intCast_eq_top [CharZero k] [FiniteDimensional k V] (H : Module.End k V)
    (B : ℕ → Module.End k V) (hB0 : B 0 = 1)
    (hB : ∀ m : ℕ, ((m : k) + 1) • B (m + 1) = B m * (H - algebraMap k _ (m : k)))
    (n M : ℕ) (s : Finset ℕ) (c : ℕ → ℕ) (hc : ∀ i ∈ s, c i < n) (S : ℕ → Module.End k V)
    (h : ∀ m, M ≤ m → B (m + n) + ∑ i ∈ s, S i * B (m + c i) = 0) :
    ⨆ m : ℤ, H.eigenspace (m : k) = ⊤ := by
  obtain ⟨J, h⟩ := exists_aeval_eq_zero H B hB0 hB n M s c hc S h
  have hprod (r : ℕ) : descPochhammer k r = ∏ i ∈ Finset.range r, (X - C (i : k)) := by
    induction r with
    | zero => rw [descPochhammer_zero, Finset.prod_range_zero]
    | succ r ih => rw [descPochhammer_succ_right, ih, Finset.prod_range_succ, map_natCast]
  have h1 : (descPochhammer k n).comp (X + (n : k[X])) * descPochhammer k J =
      ∏ i ∈ Finset.range (n + J), (X - C (((i : ℤ) - n : ℤ) : k)) := by
    have h2 : descPochhammer k J = ((descPochhammer k J).comp (X - (n : k[X]))).comp
        (X + (n : k[X])) := by
      rw [comp_assoc, sub_comp, X_comp, natCast_comp, add_sub_cancel_right, comp_X]
    rw [h2, ← mul_comp, descPochhammer_mul, hprod, prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [sub_comp, X_comp, C_comp, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, map_sub,
      map_natCast, map_natCast]
    ring
  rw [h1] at h
  have h3 := ker_aeval_prod_le_iSup_eigenspace H (Finset.range (n + J))
    (fun i => (((i : ℤ) - n : ℤ) : k)) fun i _ j _ hij => by
      have := Int.cast_injective (α := k) hij
      omega
  rw [h, LinearMap.ker_zero] at h3
  exact top_le_iff.1 (h3.trans (iSup₂_le fun i _ =>
    le_iSup (fun m : ℤ => H.eigenspace (m : k)) ((i : ℤ) - n)))

/-- Operators `e m` that move the eigenvalues of an operator `H` by `2 m` vanish for large `m`. -/
theorem exists_forall_ge_eq_zero [CharZero k] [FiniteDimensional k V] (H : Module.End k V)
    (e : ℕ → Module.End k V)
    (he : ∀ m : ℕ, H * e m = e m * (H + algebraMap k _ (2 * (m : k)))) :
    ∃ N : ℕ, ∀ m, N ≤ m → e m = 0 := by
  let L : Module.End k (Module.End k V) := LinearMap.mulLeft k H - LinearMap.mulRight k H
  have hL (m : ℕ) : L (e m) = (2 * (m : k)) • e m := by
    change H * e m - e m * H = _
    rw [he, mul_add, add_sub_cancel_left, ← Algebra.commutes, ← Algebra.smul_def]
  have hinj : Function.Injective fun m : ℕ => 2 * (m : k) := fun a b h =>
    Nat.cast_injective (R := k) (mul_left_cancel₀ two_ne_zero h)
  obtain ⟨N, hN⟩ := (L.finite_hasEigenvalue.preimage hinj.injOn).bddAbove
  refine ⟨N + 1, fun m hm => by_contra fun h0 => ?_⟩
  have := hN (show m ∈ _ from Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 (hL m), h0⟩))
  omega

/-- A commuting family of diagonalisable operators is simultaneously diagonalisable. -/
theorem iSup_iInf_eigenspace_eq_top [FiniteDimensional k V] {ι : Type*} (f : ι → Module.End k V)
    (h : Pairwise fun i j => Commute (f i) (f j)) (h' : ∀ i, ⨆ μ, (f i).eigenspace μ = ⊤) :
    ⨆ χ : ι → k, ⨅ i, (f i).eigenspace (χ i) = ⊤ := by
  have heq (i : ι) (μ : k) : (f i).eigenspace μ = (f i).maxGenEigenspace μ := congrFun
    (((f i).independent_maxGenEigenspace.le_iff_eq_of_iSup_eq_top (h' i)).1 fun μ =>
      (f i).genEigenspace_le_maximal μ 1) μ
  simp_rw [heq] at h' ⊢
  exact Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    f h h'

end Checks.IntegerEigenvalues
