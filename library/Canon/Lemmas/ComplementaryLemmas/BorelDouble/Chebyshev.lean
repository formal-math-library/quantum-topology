import Canon.Lemmas.Skein.Chebyshev
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# The Chebyshev polynomial of the Casimir element at a root of unity

Let `p` be a primitive `N`-th root of unity in a field `k`, and let `E`, `F` and a unit `u` be
elements of a `k`-algebra with `E u = p u E`, `F u = p⁻¹ u F` and
`E F - F E = (p - 1) u⁻¹ - (1 - p⁻¹) u`, as in the quantum enveloping algebra of `sl₂`.  Then
`E F + u + u⁻¹` is a Casimir element and

`T_N (E F + u + u⁻¹) = E ^ N F ^ N + u ^ N + u ^ (-N)`

for the Chebyshev polynomial `T_N` with `T_N (z + z⁻¹) = z ^ N + z ^ (-N)`
(`Polynomial.Chebyshev.C`).

## Main results

* `ComplementaryLemmas.BorelDouble.prod_range_sub_add`: in a commutative algebra
  `∏ (x - (p ^ j u + p ^ (-j) u⁻¹)) = T_N x - (u ^ N + u ^ (-N))`, the product being over
  `0 ≤ j < N`.
* `ComplementaryLemmas.BorelDouble.aeval_chebyshev_casimir`: the formula above.
* `ComplementaryLemmas.BorelDouble.commute_pow_of_isPrimitiveRoot`: `E` commutes with `F ^ N`.
-/

open Polynomial

namespace ComplementaryLemmas.BorelDouble

variable {k : Type*} [Field k] {p : k} {N : ℕ}

/-- The powers of a primitive `N`-th root of unity are the roots of `X ^ N - 1`. -/
theorem prod_range_X_sub_C_pow (hp : IsPrimitiveRoot p N) (hN : 0 < N) :
    ∏ j ∈ Finset.range N, (X - C (p ^ j)) = X ^ N - 1 := by
  rw [X_pow_sub_one_eq_prod hN hp]
  refine Finset.prod_bij (fun j _ => p ^ j) (fun j _ => ?_) (fun i hi j hj h => ?_)
    (fun ζ hζ => ?_) fun _ _ => rfl
  · rw [mem_nthRootsFinset hN, ← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow]
  · exact hp.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h
  · have : NeZero N := ⟨hN.ne'⟩
    obtain ⟨i, hi, rfl⟩ := hp.eq_pow_of_pow_eq_one ((mem_nthRootsFinset hN _).1 hζ)
    exact ⟨i, Finset.mem_range.2 hi, rfl⟩

section Commutative

variable {R : Type*} [CommRing R] [Algebra k R]

/-- `∏ (t - p ^ j u) = t ^ N - u ^ N` for a unit `u` and a primitive `N`-th root of unity `p`. -/
theorem prod_range_sub_pow_smul (hp : IsPrimitiveRoot p N) (hN : 0 < N) (t : R) {u u' : R}
    (hu : u * u' = 1) : ∏ j ∈ Finset.range N, (t - p ^ j • u) = t ^ N - u ^ N := by
  have h := congrArg (aeval (t * u')) (prod_range_X_sub_C_pow hp hN)
  rw [map_prod, map_sub, map_pow, aeval_X, map_one] at h
  have h2 (j : ℕ) : t - p ^ j • u = u * aeval (t * u') (X - C (p ^ j)) := by
    rw [map_sub, aeval_X, aeval_C, mul_sub, mul_left_comm, hu, mul_one, Algebra.smul_def,
      mul_comm u]
  simp_rw [h2]
  rw [Finset.prod_mul_distrib, h, Finset.prod_const, Finset.card_range, mul_sub, mul_one,
    ← mul_pow, mul_left_comm, hu, mul_one]

/-- `∏ (x - (p ^ j u + p ^ (-j) u⁻¹)) = T_N x - (u ^ N + u ^ (-N))` for a unit `u` and a primitive
`N`-th root of unity `p`. -/
theorem prod_range_sub_add (hp : IsPrimitiveRoot p N) (hN : 0 < N) (x : R) {u u' : R}
    (hu : u * u' = 1) :
    ∏ j ∈ Finset.range N, (x - (p ^ j • u + p⁻¹ ^ j • u')) =
      aeval x (Chebyshev.C k N) - (u ^ N + u' ^ N) := by
  nontriviality R
  -- Adjoin a root `t` of `X ^ 2 - x X + 1`, so that `x = t + t⁻¹`.
  let f : R[X] := X ^ 2 - C x * X + 1
  have hf : f.Monic := by
    have : f = X ^ 2 + (C (-x) * X + C 1) := by simp only [f, map_neg, map_one]; ring
    rw [this]
    refine monic_X_pow_add ?_
    exact lt_of_le_of_lt degree_linear_le (by norm_num)
  have hinj : Function.Injective (algebraMap R (AdjoinRoot f)) := by
    have hb := (AdjoinRoot.powerBasis' hf).basis
    have : Module.Free R (AdjoinRoot f) := .of_basis hb
    have hd : (AdjoinRoot.powerBasis' hf).dim = 2 := by
      rw [AdjoinRoot.powerBasis'_dim]
      simp only [f]
      compute_degree!
    have : Nontrivial (AdjoinRoot f) := ⟨_, 0, hb.ne_zero ⟨0, by omega⟩⟩
    exact FaithfulSMul.algebraMap_injective R (AdjoinRoot f)
  apply hinj
  let t := AdjoinRoot.root f
  have ht : t * (algebraMap R _ x - t) = 1 := by
    have := AdjoinRoot.eval₂_root f
    simp only [f, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_one] at this
    rw [AdjoinRoot.algebraMap_eq]
    linear_combination -this
  set t' := algebraMap R (AdjoinRoot f) x - t with ht'
  have hx : algebraMap R (AdjoinRoot f) x = t + t' := by rw [ht']; ring
  have hv : algebraMap R (AdjoinRoot f) u * algebraMap R (AdjoinRoot f) u' = 1 := by
    rw [← map_mul, hu, map_one]
  have key (j : ℕ) : algebraMap R (AdjoinRoot f) (x - (p ^ j • u + p⁻¹ ^ j • u')) =
      t' * ((t - p ^ j • algebraMap R (AdjoinRoot f) u) *
        (t - p⁻¹ ^ j • algebraMap R (AdjoinRoot f) u')) := by
    have hc : algebraMap k (AdjoinRoot f) (p ^ j) * algebraMap k (AdjoinRoot f) (p⁻¹ ^ j) = 1 := by
      rw [← map_mul, ← mul_pow, mul_inv_cancel₀ (hp.ne_zero hN.ne'), one_pow, map_one]
    have hs (c : k) (v : R) : algebraMap R (AdjoinRoot f) (c • v) =
        algebraMap k (AdjoinRoot f) c * algebraMap R (AdjoinRoot f) v := by
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    rw [map_sub, map_add, hs, hs, hx, Algebra.smul_def, Algebra.smul_def]
    generalize algebraMap k (AdjoinRoot f) (p ^ j) = c at *
    generalize algebraMap k (AdjoinRoot f) (p⁻¹ ^ j) = c' at *
    generalize algebraMap R (AdjoinRoot f) u = v at *
    generalize algebraMap R (AdjoinRoot f) u' = v' at *
    linear_combination (c * v + c' * v' - t) * ht - t' * (c * c') * hv - t' * hc
  rw [map_prod, Finset.prod_congr rfl fun j _ => key j, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    prod_range_sub_pow_smul hp hN t hv,
    prod_range_sub_pow_smul hp.inv hN t ((mul_comm _ _).trans hv), map_sub, map_add, map_pow,
    map_pow, ← aeval_algebraMap_apply, hx, Chebyshev.aeval_C_add_of_mul_eq_one ht
      ((mul_comm _ _).trans ht)]
  have h1 : t ^ N * t' ^ N = 1 := by rw [← mul_pow, ht, one_pow]
  have h2 : algebraMap R (AdjoinRoot f) u ^ N * algebraMap R (AdjoinRoot f) u' ^ N = 1 := by
    rw [← mul_pow, hv, one_pow]
  linear_combination (t ^ N - algebraMap R (AdjoinRoot f) u ^ N -
    algebraMap R (AdjoinRoot f) u' ^ N) * h1 + t' ^ N * h2

end Commutative

variable {B : Type*} [Ring B] [Algebra k B]

/-- If `E u = p u E` for a unit `u`, then `E u⁻¹ = p⁻¹ u⁻¹ E`. -/
theorem mul_inv_eq_smul (hp : p ≠ 0) {E u u' : B} (hu : u * u' = 1) (hu' : u' * u = 1)
    (hE : E * u = p • (u * E)) : E * u' = p⁻¹ • (u' * E) := by
  have h : u' * (E * u) * u' = u' * E := by rw [mul_assoc, mul_assoc, hu, mul_one]
  rw [← h, hE, mul_smul_comm, smul_mul_assoc, smul_smul, inv_mul_cancel₀ hp, one_smul,
    ← mul_assoc, hu', one_mul]

open scoped IsMulCommutative in
/-- If `E F = x - (u + u⁻¹)` with `E u = p u E` and `x` commutes with `u` and `E`, then
`E ^ N F ^ N = T_N x - (u ^ N + u ^ (-N))` for a primitive `N`-th root of unity `p`. -/
theorem pow_mul_pow_eq_aeval_chebyshev (hp : IsPrimitiveRoot p N) (hN : 0 < N) {E F x u u' : B}
    (hu : u * u' = 1) (hu' : u' * u = 1) (hxu : Commute x u) (hxE : Commute x E)
    (hE : E * u = p • (u * E)) (hEF : E * F = x - (u + u')) :
    E ^ N * F ^ N = aeval x (Chebyshev.C k N) - (u ^ N + u' ^ N) := by
  have hE' := mul_inv_eq_smul (hp.ne_zero hN.ne') hu hu' hE
  have hxu' : Commute x u' := by
    have : x * u' = u' * (x * u) * u' := by rw [hxu.eq, ← mul_assoc, hu', one_mul]
    rw [Commute, SemiconjBy, this, mul_assoc, mul_assoc, hu, mul_one]
  have hcomm : ∀ a ∈ ({x, u, u'} : Set B), ∀ b ∈ ({x, u, u'} : Set B), a * b = b * a := by
    rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl)
    exacts [rfl, hxu, hxu', hxu.symm, rfl, hu.trans hu'.symm, hxu'.symm, hu'.trans hu.symm, rfl]
  have := Algebra.isMulCommutative_adjoin k hcomm
  let x₀ : Algebra.adjoin k ({x, u, u'} : Set B) := ⟨x, Algebra.subset_adjoin (by simp)⟩
  let u₀ : Algebra.adjoin k ({x, u, u'} : Set B) := ⟨u, Algebra.subset_adjoin (by simp)⟩
  let u₀' : Algebra.adjoin k ({x, u, u'} : Set B) := ⟨u', Algebra.subset_adjoin (by simp)⟩
  let G (j : ℕ) : Algebra.adjoin k ({x, u, u'} : Set B) := x₀ - (p ^ j • u₀ + p⁻¹ ^ j • u₀')
  have hG (j : ℕ) : (G j : B) = x - (p ^ j • u + p⁻¹ ^ j • u') := rfl
  have h1 (j : ℕ) : E * (G j : B) = G (j + 1) * E := by
    rw [hG, hG, mul_sub, mul_add, mul_smul_comm, mul_smul_comm, hE, hE', smul_smul, smul_smul,
      ← pow_succ, ← pow_succ, sub_mul, add_mul, smul_mul_assoc, smul_mul_assoc, hxE.eq]
  have h2 (m : ℕ) : E * ((∏ j ∈ Finset.range m, G j :) : B) =
      (∏ j ∈ Finset.range m, G (j + 1) :) * E := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, MulMemClass.coe_mul,
        MulMemClass.coe_mul, ← mul_assoc, ih, mul_assoc, h1, mul_assoc]
  have h3 (m : ℕ) : E ^ m * F ^ m = ((∏ j ∈ Finset.range m, G j :) : B) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ, mul_assoc, ← mul_assoc (E ^ m), ih, ← mul_assoc, h2, mul_assoc,
        hEF, Finset.prod_range_succ', MulMemClass.coe_mul, hG]
      simp
  rw [h3, prod_range_sub_add hp hN x₀ (u := u₀) (u' := u₀') (Subtype.ext hu)]
  change ((aeval x₀ (Chebyshev.C k N) : Algebra.adjoin k ({x, u, u'} : Set B)) : B) - _ = _
  rw [← Subalgebra.coe_val, ← aeval_algHom_apply]
  rfl

/-- **The Chebyshev polynomial of the Casimir element.**  If `E u = p u E`, `F u = p⁻¹ u F` and
`E F - F E = (p - 1) u⁻¹ - (1 - p⁻¹) u` for a unit `u` and a primitive `N`-th root of unity `p`,
then `T_N (E F + u + u⁻¹) = E ^ N F ^ N + u ^ N + u ^ (-N)`. -/
theorem aeval_chebyshev_casimir (hp : IsPrimitiveRoot p N) (hN : 0 < N) {E F u u' : B}
    (hu : u * u' = 1) (hu' : u' * u = 1) (hE : E * u = p • (u * E)) (hF : F * u = p⁻¹ • (u * F))
    (hEF : E * F - F * E = (p - 1) • u' - (1 - p⁻¹) • u) :
    aeval (E * F + (u + u')) (Chebyshev.C k N) = E ^ N * F ^ N + (u ^ N + u' ^ N) := by
  have hp0 := hp.ne_zero hN.ne'
  have hE' := mul_inv_eq_smul hp0 hu hu' hE
  rw [pow_mul_pow_eq_aeval_chebyshev hp hN hu hu' (x := E * F + (u + u')) ?_ ?_ hE (by abel)]
  · abel
  · refine Commute.add_left ?_ (Commute.add_left (Commute.refl u) (hu'.trans hu.symm))
    rw [Commute, SemiconjBy, mul_assoc, hF, mul_smul_comm, ← mul_assoc, hE, smul_mul_assoc,
      smul_smul, inv_mul_cancel₀ hp0, one_smul, mul_assoc]
  · have h : F * E = E * F - ((p - 1) • u' - (1 - p⁻¹) • u) := by rw [← hEF]; abel
    rw [Commute, SemiconjBy, add_mul, mul_add, mul_assoc, h, mul_sub, add_mul, mul_add, mul_sub,
      mul_smul_comm, mul_smul_comm, hE, hE', smul_smul, smul_smul, sub_mul, sub_mul,
      mul_inv_cancel₀ hp0, inv_mul_cancel₀ hp0]
    module

/-- If `δ (E F - F E) = K - L` with `K F = r F K` and `L F = s F L`, then
`δ (E F ^ (n+1) - F ^ (n+1) E) = F ^ n ((1 + r + ⋯ + r ^ n) K - (1 + s + ⋯ + s ^ n) L)`. -/
theorem smul_mul_pow_sub_pow_mul {δ r s : k} {E F K L : B} (hEF : δ • (E * F - F * E) = K - L)
    (hK : K * F = r • (F * K)) (hL : L * F = s • (F * L)) (n : ℕ) :
    δ • (E * F ^ (n + 1) - F ^ (n + 1) * E) =
      F ^ n * ((∑ j ∈ Finset.range (n + 1), r ^ j) • K -
        (∑ j ∈ Finset.range (n + 1), s ^ j) • L) := by
  induction n with
  | zero => simpa using hEF
  | succ n ih =>
    have h : E * F ^ (n + 1 + 1) - F ^ (n + 1 + 1) * E =
        (E * F ^ (n + 1) - F ^ (n + 1) * E) * F + F ^ (n + 1) * (E * F - F * E) := by
      rw [pow_succ F (n + 1)]
      noncomm_ring
    rw [h, smul_add, ← smul_mul_assoc, ih, ← mul_smul_comm, hEF, mul_assoc, sub_mul, smul_mul_assoc,
      smul_mul_assoc, hK, hL, smul_smul, smul_smul, ← mul_smul_comm, ← mul_smul_comm, ← mul_sub,
      ← mul_assoc, ← pow_succ, ← mul_add, geom_sum_succ (x := r) (n := n + 1),
      geom_sum_succ (x := s) (n := n + 1)]
    congr 1
    rw [mul_comm r, mul_comm s]
    module

/-- If `δ (E F - F E) = K - L` with `δ ≠ 0`, `K F = r⁻¹ F K` and `L F = r F L` for a primitive
`N`-th root of unity `r`, `N > 1`, then `E` commutes with `F ^ N`. -/
theorem commute_pow_of_isPrimitiveRoot {δ r : k} (hr : IsPrimitiveRoot r N) (hN : 1 < N)
    (hδ : δ ≠ 0) {E F K L : B} (hEF : δ • (E * F - F * E) = K - L) (hK : K * F = r⁻¹ • (F * K))
    (hL : L * F = r • (F * L)) : Commute E (F ^ N) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have h := smul_mul_pow_sub_pow_mul hEF hK hL n
  rw [hr.geom_sum_eq_zero hN, hr.inv.geom_sum_eq_zero hN, zero_smul, zero_smul, sub_zero, mul_zero,
    smul_eq_zero_iff_right hδ] at h
  exact sub_eq_zero.1 h

/-- If `E u = c u E`, then `E u ^ n = c ^ n u ^ n E`. -/
theorem mul_pow_eq_smul {c : k} {x u : B} (h : x * u = c • (u * x)) (n : ℕ) :
    x * u ^ n = c ^ n • (u ^ n * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
      ← pow_succ, mul_assoc]

/-- If `E u = c u E` with `c ^ N = 1`, then `E` commutes with `u ^ N` and `u` with `E ^ N`. -/
theorem commute_pow_of_smul {c : kˣ} (hc : c ^ N = 1) {x u : B} (h : x * u = (c : k) • (u * x)) :
    Commute x (u ^ N) ∧ Commute u (x ^ N) := by
  have h' : u * x = ((c⁻¹ : kˣ) : k) • (x * u) := by rw [h, smul_smul, Units.inv_mul, one_smul]
  constructor
  · rw [Commute, SemiconjBy, mul_pow_eq_smul h, ← Units.val_pow_eq_pow_val, hc, Units.val_one,
      one_smul]
  · rw [Commute, SemiconjBy, mul_pow_eq_smul h', ← Units.val_pow_eq_pow_val, inv_pow, hc, inv_one,
      Units.val_one, one_smul]

/-- If `Z` commutes with `E`, then `E (c F Z) - (c F Z) E = c (E F - F E) Z`. -/
theorem mul_smul_sub_smul_mul (c : k) {E F Z : B} (h : Commute E Z) :
    E * (c • (F * Z)) - (c • (F * Z)) * E = c • ((E * F - F * E) * Z) := by
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, sub_mul, mul_assoc F Z, ← h.eq, ← mul_assoc,
    ← mul_assoc]

/-- If `E u = c u E` and `F u = c⁻¹ u F`, then `u` commutes with `E F`. -/
theorem commute_mul_of_smul {c : kˣ} {E F u : B} (hE : E * u = (c : k) • (u * E))
    (hF : F * u = ((c⁻¹ : kˣ) : k) • (u * F)) : Commute u (E * F) := by
  rw [Commute, SemiconjBy, mul_assoc, hF, mul_smul_comm, ← mul_assoc E, hE, smul_mul_assoc,
    smul_smul, Units.inv_mul, one_smul, mul_assoc]

/-- The Casimir element of a quantum `sl₂`-triple commutes with `E` and `F`. -/
theorem commute_casimir {q : kˣ} (hδ : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0) {E F K L : B}
    (hEF : ((q : k) - ((q⁻¹ : kˣ) : k)) • (E * F - F * E) = K - L)
    (hEK : E * K = ((q⁻¹ : kˣ) : k) ^ 2 • (K * E)) (hEL : E * L = (q : k) ^ 2 • (L * E))
    (hFK : F * K = (q : k) ^ 2 • (K * F)) (hFL : F * L = ((q⁻¹ : kˣ) : k) ^ 2 • (L * F)) :
    Commute E (E * F + (((q : k) - ((q⁻¹ : kˣ) : k)) ^ 2)⁻¹ •
        ((q : k) • L + ((q⁻¹ : kˣ) : k) • K)) ∧
      Commute F (E * F + (((q : k) - ((q⁻¹ : kˣ) : k)) ^ 2)⁻¹ •
        ((q : k) • L + ((q⁻¹ : kˣ) : k) • K)) := by
  set δ := (q : k) - ((q⁻¹ : kˣ) : k) with hδ'
  have h1 : δ⁻¹ = (δ ^ 2)⁻¹ * δ := by field_simp
  have h : F * E = E * F - ((δ ^ 2)⁻¹ * δ) • (K - L) := by
    rw [← hEF, smul_smul, ← h1, inv_mul_cancel₀ hδ, one_smul, sub_sub_cancel]
  have hq := q.mul_inv
  generalize (δ ^ 2)⁻¹ = d at *
  rw [hδ'] at h
  clear_value δ
  generalize ((q⁻¹ : kˣ) : k) = r at *
  generalize (q : k) = s at *
  constructor
  · rw [Commute, SemiconjBy, mul_add, add_mul, mul_assoc E F E, h, mul_sub E, mul_smul_comm,
      mul_smul_comm, smul_mul_assoc, mul_sub E K, mul_add, mul_smul_comm, mul_smul_comm, hEK, hEL,
      add_mul, smul_mul_assoc, smul_mul_assoc]
    linear_combination (norm := module)
      hq • (d • (s • (L * E) + r • (K * E)))
  · rw [Commute, SemiconjBy, mul_add, add_mul, ← mul_assoc F E F, h, sub_mul _ _ F, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc, sub_mul K L F, mul_add, mul_smul_comm, mul_smul_comm, hFK,
      hFL, add_mul, smul_mul_assoc, smul_mul_assoc]
    linear_combination (norm := module)
      hq • (d • (r • (L * F) + s • (K * F)))

end ComplementaryLemmas.BorelDouble
