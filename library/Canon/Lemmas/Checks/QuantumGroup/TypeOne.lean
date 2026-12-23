/-
Representations of type 1 of the restricted quantum group at a root of unity of odd order.
-/
import Canon.Lemmas.Checks.QuantumGroup.IntegerEigenvalues
import Canon.Lemmas.QuantumGroup.FrobeniusDividedPowers
import Canon.Lemmas.QuantumGroup.RestrictedCrossRelations
import Canon.Lemmas.QuantumGroup.SquareSwitch
import Canon.Lemmas.Tilting.Ribbon.WeylLattice

/-!
# Type 1 at a root of unity

`QuantumGroup.RestrictedUq.IsTypeOne` asks that a representation of the restricted quantum group
is the sum of its weight spaces.  Lusztig calls a finite-dimensional representation at a root of
unity `ζ` of type 1 when the central elements `K_i ^ ℓ_i` act as the identity, `ℓ_i` the order of
`ζ_i = ζ ^ d i`.  Over a field of characteristic zero and for odd orders both say the same.

Suppose that `K_i ^ ℓ` acts as the identity.  The divided powers `E_i^(n)` act by zero for large
`n`, so the relation between `E_i^(n)` and `F_i^(n)` becomes a linear recurrence for the binomial
polynomials of `H = [K_i; 0 choose ℓ]`, and `H` is diagonalisable with integer eigenvalues.  A
common eigenvector of the `K_i` and the `[K_i; 0 choose ℓ_i]`, with eigenvalues `ζ_i ^ a` and `n`,
is a vector of weight `ℓ_i n + a`.

* `Checks.TypeOne.isTypeOne_iff_forall_pow_eq_one`: the two conditions agree.
* `Checks.TypeOne.iSup_eigenspace_kBinomial_eq_top`: the eigenvalues of `[K_i; 0 choose ℓ]`.
* `Checks.TypeOne.kBinomial_apply`: the elements `K_i` and `[K_i; 0 choose ℓ]` determine how all
  the binomial elements act.
-/

open QuantumGroup QuantumGroup.RestrictedUq Checks.IntegerEigenvalues

namespace Checks.TypeOne

section Binomial

variable {k : Type*} [Field k] {z : kˣ} {ℓ : ℕ} (hv : IsPrimitiveRoot z ℓ) (hl : 1 < ℓ)
  (hodd : Odd ℓ)

include hv

/-- The powers of a root of unity of order `ℓ` have period `ℓ`. -/
theorem zpow_mul_order (a : ℤ) : z ^ ((ℓ : ℤ) * a) = 1 := by
  rw [zpow_mul, zpow_natCast, hv.pow_eq_one, one_zpow]

include hl hodd

/-- The Gaussian binomial coefficients `[x choose t]` with `t < ℓ` have period `ℓ`. -/
theorem qBinomialInt_add_mul_order_of_lt (x m : ℤ) {t : ℕ} (ht : t < ℓ) :
    qBinomialInt z (x + ℓ * m) t = qBinomialInt z x t := by
  have hstep (b : ℤ) : qBinomialInt z (x + ℓ * (b + 1)) t = qBinomialInt z (x + ℓ * b) t := by
    rw [mul_add, mul_one, ← add_assoc, qBinomialInt_add_order hv hl hodd, if_neg (by omega),
      add_zero]
  induction m using Int.induction_on with
  | zero => rw [mul_zero, add_zero]
  | succ b ih => rw [hstep, ih]
  | pred b ih => rw [← hstep, sub_add_cancel, ih]

/-- `[x + ℓ m choose ℓ] = [x choose ℓ] + m`. -/
theorem qBinomialInt_add_mul_order_self (x m : ℤ) :
    qBinomialInt z (x + ℓ * m) ℓ = qBinomialInt z x ℓ + m := by
  have hstep (b : ℤ) : qBinomialInt z (x + ℓ * (b + 1)) ℓ = qBinomialInt z (x + ℓ * b) ℓ + 1 := by
    rw [mul_add, mul_one, ← add_assoc, qBinomialInt_add_order hv hl hodd, if_pos le_rfl,
      Nat.sub_self, qBinomialInt_zero_right]
  induction m using Int.induction_on with
  | zero => rw [mul_zero, add_zero, Int.cast_zero, add_zero]
  | succ b ih => rw [hstep, ih, add_assoc, Int.cast_add, Int.cast_one]
  | pred b ih =>
    have h := hstep (-(b : ℤ) - 1)
    rw [sub_add_cancel, ih] at h
    rw [eq_sub_iff_add_eq.2 h.symm, add_sub_assoc, Int.cast_sub, Int.cast_one]

/-- `[ℓ m + r choose ℓ m] = 1` for `r < ℓ`. -/
theorem qBinomial_mul_order_add_left (m : ℕ) {r : ℕ} (hr : r < ℓ) :
    qBinomial z (ℓ * m + r) (ℓ * m) = 1 := by
  have h := qBinomial_symm z (n := ℓ * m + r) (k := r) (Nat.le_add_left r _)
  rw [Nat.add_sub_cancel] at h
  rw [h, qBinomial_mul_order_add_self hv hl hodd m hr]

/-- `[ℓ m + ℓ choose ℓ m] = m + 1`. -/
theorem qBinomial_mul_order_add_order (m : ℕ) :
    qBinomial z (ℓ * m + ℓ) (ℓ * m) = (m : k) + 1 := by
  have h := qBinomial_symm z (n := ℓ * m + ℓ) (k := ℓ) (Nat.le_add_left ℓ _)
  rw [Nat.add_sub_cancel] at h
  rw [h, ← Nat.cast_succ, ← qBinomial_mul_order_add hv hl hodd (m + 1) (r := 0) (by omega),
    add_zero, Nat.mul_succ]

end Binomial

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The binomial elements commute with each other. -/
theorem commute_kBinomial_kBinomial (B : Type*) [CommRing B] (ζ : Bˣ) (i j : I) (c c' : ℤ)
    (t t' : ℕ) : Commute (kBinomial R B ζ i c t) (kBinomial R B ζ j c' t') := by
  have hK (l : I) (d : ℤ) (s : ℕ) (μ : Λ) : kBinom (genericParameter ℚ ^ C.d l)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root l))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root l)) d s *
        Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ =
      Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ *
        kBinom (genericParameter ℚ ^ C.d l)
          (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root l))
          (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root l)) d s := by
    have h1 := KBinomial.kBinom_mul_of_mul_eq_smul (v := genericParameter ℚ ^ C.d l)
      (K := Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root l))
      (K' := Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root l))
      (x := Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ) 0
      (by rw [zpow_zero, one_smul, Uq.K_mul_K, Uq.K_mul_K, add_comm])
      (by rw [neg_zero, zpow_zero, one_smul, Uq.K_mul_K, Uq.K_mul_K, add_comm]) d s
    rwa [add_zero] at h1
  have h1 := KBinomial.kBinom_mul_of_mul_eq_smul (v := genericParameter ℚ ^ C.d i)
    (K := Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
    (K' := Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i))
    (x := kBinom (genericParameter ℚ ^ C.d j)
      (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root j))
      (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root j)) c' t') 0
    (by rw [zpow_zero, one_smul, hK])
    (by rw [neg_zero, zpow_zero, one_smul, hK]) c t
  rw [add_zero] at h1
  exact ((map_mul (ofLusztigForm R B ζ) _ _).symm.trans
    (congrArg (ofLusztigForm R B ζ) (Subtype.ext h1))).trans (map_mul (ofLusztigForm R B ζ) _ _)

variable {k : Type*} [Field k] {ζ : kˣ} {i : I} {ℓ : ℕ} (hv : IsPrimitiveRoot (ζ ^ C.d i) ℓ)
  (hl : 1 < ℓ) (hodd : Odd ℓ)

section Restricted

include hv hl hodd

/-- `[K_i; ℓ a choose t] = [K_i; 0 choose t]` for `t < ℓ`. -/
theorem kBinomial_mul_order_of_lt (a : ℤ) {t : ℕ} (ht : t < ℓ) :
    kBinomial R k ζ i ((ℓ : ℤ) * a) t = kBinomial R k ζ i 0 t := by
  rw [kBinomial_eq_sum, Finset.sum_range_succ', Finset.sum_eq_zero, zero_add, zpow_mul_order hv]
  · rw [qBinomialInt_zero_right, inv_one, Units.val_one, one_pow, mul_one, one_smul, pow_zero,
      one_mul, Nat.sub_zero]
  · intro j hj
    have := Finset.mem_range.1 hj
    rw [qBinomialInt_mul_order hv hl hodd a j.succ_pos (by omega), mul_zero, zero_smul]

/-- `[K_i; ℓ a choose ℓ] = [K_i; 0 choose ℓ] + a K_i ^ ℓ`. -/
theorem kBinomial_mul_order_self (a : ℤ) :
    kBinomial R k ζ i ((ℓ : ℤ) * a) ℓ =
      kBinomial R k ζ i 0 ℓ + (a : k) • K R k ζ (R.root i) ^ ℓ := by
  obtain ⟨r, rfl⟩ : ∃ r, ℓ = r + 1 := ⟨ℓ - 1, by omega⟩
  rw [kBinomial_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_eq_zero,
    zero_add, zpow_mul_order hv]
  · rw [qBinomialInt_mul_order_self hv hl hodd, qBinomialInt_zero_right, inv_one, Units.val_one,
      one_pow, one_pow, mul_one, one_mul, one_smul, pow_zero, one_mul, Nat.sub_zero, Nat.sub_self,
      kBinomial_zero, mul_one]
  · intro j hj
    have := Finset.mem_range.1 hj
    rw [qBinomialInt_mul_order hv hl hodd a j.succ_pos (by omega), mul_zero, zero_smul]

/-- `(m + 1) [K_i; 0 choose ℓ (m + 1)] = [K_i; 0 choose ℓ m] ([K_i; 0 choose ℓ] - m K_i ^ ℓ)`. -/
theorem smul_kBinomial_mul_order (m : ℕ) :
    ((m : k) + 1) • kBinomial R k ζ i 0 (ℓ * (m + 1)) = kBinomial R k ζ i 0 (ℓ * m) *
      (kBinomial R k ζ i 0 ℓ + ((-m : ℤ) : k) • K R k ζ (R.root i) ^ ℓ) := by
  have h := kBinomial_mul_kBinomial R k ζ i 0 (ℓ * m) ℓ
  have h1 : (0 : ℤ) - ((ℓ * m : ℕ) : ℤ) = (ℓ : ℤ) * (-m : ℤ) := by push_cast; ring
  rw [h1, kBinomial_mul_order_self R hv hl hodd, qBinomial_mul_order_add_order hv hl hodd] at h
  rw [Nat.mul_succ, ← h]

/-- `[K_i; 0 choose ℓ m + r] = [K_i; 0 choose ℓ m] [K_i; 0 choose r]` for `r < ℓ`. -/
theorem kBinomial_mul_order_add (m : ℕ) {r : ℕ} (hr : r < ℓ) :
    kBinomial R k ζ i 0 (ℓ * m + r) =
      kBinomial R k ζ i 0 (ℓ * m) * kBinomial R k ζ i 0 r := by
  have h := kBinomial_mul_kBinomial R k ζ i 0 (ℓ * m) r
  have h1 : (0 : ℤ) - ((ℓ * m : ℕ) : ℤ) = (ℓ : ℤ) * (-m : ℤ) := by push_cast; ring
  rw [h1, kBinomial_mul_order_of_lt R hv hl hodd _ hr, qBinomial_mul_order_add_left hv hl hodd m hr,
    one_smul] at h
  exact h.symm

end Restricted

variable {V : Type*} [AddCommGroup V] [Module k V] (ρ : RestrictedUq R k ζ →ₐ[k] Module.End k V)

/-- Where `E_i^(n)` acts by zero for `N ≤ n`, the relation between `E_i^(n)` and `F_i^(n)` reads
`∑ j < N, F_i^(j) E_i^(j) [K_i; 0 choose n - j] = 0`. -/
theorem sum_map_F_mul_map_E_mul {n N : ℕ} (hn : N ≤ n)
    (hE : ∀ n, N ≤ n → ρ (E R k ζ i n) = 0) :
    ∑ j ∈ Finset.range N, ρ (F R k ζ i j) * ρ (E R k ζ i j) * ρ (kBinomial R k ζ i 0 (n - j)) =
      0 := by
  have h := congrArg ρ (E_mul_F R k ζ i n n)
  rw [map_mul, hE n hn, zero_mul, min_self, map_sum, ← Finset.sum_range_reflect] at h
  rw [Finset.sum_subset (Finset.range_subset_range.2 (by omega : N ≤ n + 1)), h]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := by have := Finset.mem_range.1 hj; omega
    have e1 : n + 1 - 1 - j = n - j := by omega
    have e2 : n - (n - j) = j := by omega
    have e3 : 2 * ((n - j : ℕ) : ℤ) - n - n + C.cartan i i * (j : ℤ) = 0 := by
      rw [C.cartan_diag, Nat.cast_sub hj']; ring
    rw [e1, e2, mul_assoc (F R k ζ i j), kBinomial_mul_E_of, e3, map_mul, map_mul, mul_assoc]
  · intro j _ hj
    rw [hE j (by simpa using hj), mul_zero, zero_mul]

include hv hl

/-- `K_i` acts diagonalisably when `K_i ^ ℓ` acts as the identity. -/
theorem iSup_eigenspace_K_eq_top (hK : ρ (K R k ζ (R.root i)) ^ ℓ = 1) :
    ⨆ μ : k, (ρ (K R k ζ (R.root i))).eigenspace μ = ⊤ := by
  have h := Polynomial.X_pow_sub_one_eq_prod (by omega : 0 < ℓ) (IsPrimitiveRoot.coe_units_iff.2 hv)
  have h1 := ker_aeval_prod_le_iSup_eigenspace (ρ (K R k ζ (R.root i)))
    (Polynomial.nthRootsFinset ℓ (1 : k)) id (Set.injOn_id _)
  rw [show (∏ j ∈ Polynomial.nthRootsFinset ℓ (1 : k), (Polynomial.X - Polynomial.C (id j))) =
    Polynomial.X ^ ℓ - 1 from h.symm, map_sub, map_pow, Polynomial.aeval_X, map_one, hK, sub_self,
    LinearMap.ker_zero] at h1
  exact top_le_iff.1 (h1.trans (iSup₂_le fun μ _ => le_iSup _ μ))

include hodd

/-- The divided powers `E_i^(n)` act by zero for large `n`. -/
theorem exists_forall_ge_map_E_eq_zero [CharZero k] [FiniteDimensional k V]
    (hK : ρ (K R k ζ (R.root i)) ^ ℓ = 1) : ∃ N : ℕ, ∀ n, N ≤ n → ρ (E R k ζ i n) = 0 := by
  obtain ⟨N, hN⟩ := exists_forall_ge_eq_zero (ρ (kBinomial R k ζ i 0 ℓ))
    (fun m => ρ (E R k ζ i (ℓ * m))) fun m => by
      have h1 : (0 : ℤ) + C.cartan i i * ((ℓ * m : ℕ) : ℤ) = (ℓ : ℤ) * ((2 * m : ℕ) : ℤ) := by
        rw [C.cartan_diag]; push_cast; ring
      rw [← map_mul, kBinomial_mul_E_of, h1, kBinomial_mul_order_self R hv hl hodd, map_mul,
        map_add, map_smul, map_pow, hK, ← Algebra.algebraMap_eq_smul_one, Int.cast_natCast,
        Nat.cast_mul, Nat.cast_two]
  refine ⟨ℓ * N, fun n hn => ?_⟩
  have h2 := E_mul_E R k ζ i (ℓ * (n / ℓ)) (n % ℓ)
  rw [qBinomial_mul_order_add_left hv hl hodd _ (Nat.mod_lt _ (by omega)), one_smul,
    Nat.div_add_mod] at h2
  rw [← h2, map_mul, hN _ ((Nat.le_div_iff_mul_le (by omega)).2 (by rwa [mul_comm])), zero_mul]

/-- The binomial element `[K_i; 0 choose ℓ]` acts diagonalisably with integer eigenvalues when
`K_i ^ ℓ` acts as the identity. -/
theorem iSup_eigenspace_kBinomial_eq_top [CharZero k] [FiniteDimensional k V]
    (hK : ρ (K R k ζ (R.root i)) ^ ℓ = 1) :
    ⨆ m : ℤ, (ρ (kBinomial R k ζ i 0 ℓ)).eigenspace (m : k) = ⊤ := by
  obtain ⟨N, hN⟩ := exists_forall_ge_map_E_eq_zero R hv hl hodd ρ hK
  refine iSup_eigenspace_intCast_eq_top (ρ (kBinomial R k ζ i 0 ℓ))
    (fun m => ρ (kBinomial R k ζ i 0 (ℓ * m))) (by rw [mul_zero, kBinomial_zero, map_one])
    (fun m => ?_) (N + 1) 0 (Finset.range N) (fun j => (ℓ * (N + 1) - (j + 1)) / ℓ)
    (fun j _ => Nat.div_lt_of_lt_mul ?_)
    (fun j => ρ (F R k ζ i (j + 1)) * ρ (E R k ζ i (j + 1)) *
      ρ (kBinomial R k ζ i 0 ((ℓ * (N + 1) - (j + 1)) % ℓ))) fun m _ => ?_
  · rw [← map_smul, smul_kBinomial_mul_order R hv hl hodd, map_mul, map_add, map_smul, map_pow,
      hK, ← Algebra.algebraMap_eq_smul_one, Int.cast_neg, Int.cast_natCast, map_neg,
      sub_eq_add_neg]
  · have : 0 < ℓ * (N + 1) := by positivity
    omega
  · have h := sum_map_F_mul_map_E_mul R ρ
      (by nlinarith : N + 1 ≤ ℓ * (m + (N + 1))) fun n hn => hN n (by omega)
    rw [Finset.sum_range_succ', F_zero, E_zero, map_one, one_mul, one_mul, Nat.sub_zero,
      add_comm] at h
    rw [← h]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    have h2 : ℓ * (m + (N + 1)) - (j + 1) = ℓ * (m + (ℓ * (N + 1) - (j + 1)) / ℓ) +
        (ℓ * (N + 1) - (j + 1)) % ℓ := by
      have h3 := Nat.div_add_mod (ℓ * (N + 1) - (j + 1)) ℓ
      have h4 : j + 1 ≤ ℓ * (N + 1) := by nlinarith
      rw [mul_add ℓ m (N + 1), mul_add ℓ m (_ / ℓ), add_assoc, h3]
      omega
    rw [h2, kBinomial_mul_order_add R hv hl hodd _ (Nat.mod_lt _ (by omega)),
      (commute_kBinomial_kBinomial R k ζ i i 0 0 _ _).eq, map_mul, ← mul_assoc]

section Vector

variable {x : ℤ} {v : V} (hx : ρ (K R k ζ (R.root i)) v = (((ζ ^ C.d i) ^ x : kˣ) : k) • v)

include hx

/-- The binomial elements of order below `ℓ` act on an eigenvector of `K_i` through its
eigenvalue. -/
theorem kBinomial_apply_of_lt (c : ℤ) {t : ℕ} (ht : t < ℓ) :
    ρ (kBinomial R k ζ i c t) v = qBinomialInt (ζ ^ C.d i) (x + c) t • v := by
  set p := ζ ^ C.d i with hp
  have hx' : ρ (K R k ζ (-R.root i)) v = ((p ^ (-x) : kˣ) : k) • v := by
    have h := congrArg (fun a => ρ a v) (K_mul_K R k ζ (-R.root i) (R.root i))
    simp only [neg_add_cancel, K_zero, map_mul, map_one, Module.End.mul_apply, hx, map_smul,
      Module.End.one_apply] at h
    conv_rhs => rw [← h]
    rw [smul_smul, ← Units.val_mul, zpow_neg, inv_mul_cancel, Units.val_one, one_smul]
  have h1 (c : ℤ) : ρ (kBinomial R k ζ i c 1) v = qInt p (x + c) • v := by
    have h := congrArg (fun a => ρ a v) (sub_inv_smul_kBinomial_one R k ζ i c)
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hx, hx',
      smul_smul, ← sub_smul, ← Units.val_mul, ← hp, ← zpow_add] at h
    refine smul_right_injective V (val_sub_val_inv_ne_zero_of_isPrimitiveRoot p hl hodd hv)
      (h.trans ?_)
    dsimp only
    rw [smul_smul, sub_inv_mul_qInt, neg_add, add_comm x c, add_comm (-x)]
  have h2 (t : ℕ) : qBinomial p (t + 1) t = qInt p ((t : ℤ) + 1) := by
    have h := qInt_mul_qBinomial_succ p (t + 1) t
    rw [qBinomial_self, mul_one, Nat.cast_succ, add_sub_cancel_left, qInt_one, one_mul] at h
    exact h.symm
  induction t generalizing c with
  | zero => rw [kBinomial_zero, map_one, qBinomialInt_zero_right, one_smul, Module.End.one_apply]
  | succ t ih =>
    have h := congrArg (fun a => ρ a v) (kBinomial_mul_kBinomial R k ζ i c t 1)
    simp only [map_mul, Module.End.mul_apply, h1, map_smul, ih c (by omega), LinearMap.smul_apply,
      ← hp, h2, smul_smul, ← add_sub_assoc, ← qInt_mul_qBinomialInt_succ] at h
    rw [← smul_smul] at h
    have h3 := qInt_ne_zero_of_isPrimitiveRoot p hodd hv t.succ_pos ht
    rw [Nat.cast_succ] at h3
    exact (smul_right_injective V h3 h).symm

omit hl hodd in
/-- `K_i ^ ℓ` fixes the eigenvectors of `K_i` whose eigenvalue is a power of `ζ_i`. -/
theorem K_pow_order_apply : (ρ (K R k ζ (R.root i)) ^ ℓ) v = v := by
  have h (r : ℕ) : (ρ (K R k ζ (R.root i)) ^ r) v = ((((ζ ^ C.d i) ^ x) ^ r : kˣ) : k) • v := by
    induction r with
    | zero => rw [pow_zero, pow_zero, Module.End.one_apply, Units.val_one, one_smul]
    | succ r ih =>
      rw [pow_succ, Module.End.mul_apply, hx, map_smul, ih, smul_smul, pow_succ', Units.val_mul]
  rw [h, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul_order hv, Units.val_one, one_smul]

/-- The binomial elements act on a common eigenvector of `K_i` and `[K_i; 0 choose ℓ]` through
the weight. -/
theorem kBinomial_apply [CharZero k]
    (hH : ρ (kBinomial R k ζ i 0 ℓ) v = qBinomialInt (ζ ^ C.d i) x ℓ • v) (t : ℕ) :
    ρ (kBinomial R k ζ i 0 t) v = qBinomialInt (ζ ^ C.d i) x t • v := by
  have hpow := K_pow_order_apply R hv ρ hx
  have hmul (m : ℕ) : ρ (kBinomial R k ζ i 0 (ℓ * m)) v =
      qBinomialInt (ζ ^ C.d i) x (ℓ * m) • v := by
    induction m with
    | zero => rw [mul_zero, kBinomial_zero, map_one, qBinomialInt_zero_right, one_smul,
        Module.End.one_apply]
    | succ m ih =>
      have h1 := congrArg (fun a => ρ a v) (smul_kBinomial_mul_order R hv hl hodd m)
      have h2 := qBinomial_mul_qBinomialInt (ζ ^ C.d i) x (ℓ * m) ℓ
      have e : x - ((ℓ * m : ℕ) : ℤ) = x + ℓ * (-m : ℤ) := by push_cast; ring
      rw [qBinomial_mul_order_add_order hv hl hodd, e,
        qBinomialInt_add_mul_order_self hv hl hodd] at h2
      simp only [map_mul, map_add, map_smul, map_pow, Module.End.mul_apply, LinearMap.add_apply,
        LinearMap.smul_apply, hH, hpow, ih, smul_smul, ← add_smul] at h1
      refine smul_right_injective V (Nat.cast_add_one_ne_zero m) (h1.trans ?_)
      dsimp only
      rw [smul_smul, Nat.mul_succ, h2, mul_comm]
  have hr : t % ℓ < ℓ := Nat.mod_lt _ (by omega)
  have h4 := qBinomial_mul_qBinomialInt (ζ ^ C.d i) x (ℓ * (t / ℓ)) (t % ℓ)
  have e : x - ((ℓ * (t / ℓ) : ℕ) : ℤ) = x + ℓ * (-((t / ℓ : ℕ) : ℤ)) := by push_cast; ring
  rw [qBinomial_mul_order_add_left hv hl hodd _ hr, one_mul, e,
    qBinomialInt_add_mul_order_of_lt hv hl hodd _ _ hr] at h4
  have h5 := kBinomial_apply_of_lt R hv hl hodd ρ hx 0 hr
  rw [add_zero] at h5
  rw [← Nat.div_add_mod t ℓ, kBinomial_mul_order_add R hv hl hodd _ hr, h4, map_mul,
    Module.End.mul_apply, h5, map_smul, hmul, smul_smul, mul_comm]

end Vector

omit hv hl hodd in
/-- A finite-dimensional representation of the restricted quantum group at a root of unity of odd
order is of type 1 exactly when every `K_i ^ ℓ_i` acts as the identity, `ℓ_i` the order of
`ζ_i`. -/
theorem isTypeOne_iff_forall_pow_eq_one [CharZero k] [FiniteDimensional k V]
    (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V) (ℓ : I → ℕ)
    (hv : ∀ i, IsPrimitiveRoot (ζ ^ C.d i) (ℓ i)) (hl : ∀ i, 1 < ℓ i) (hodd : ∀ i, Odd (ℓ i)) :
    RestrictedUq.IsTypeOne ρ ↔ ∀ i, ρ (K (RootDatum.rootLattice C) k ζ
      ((RootDatum.rootLattice C).root i)) ^ ℓ i = 1 := by
  constructor
  · intro h i
    refine LinearMap.ext fun v => ?_
    have hle : (⨆ x : I → ℤ, weightSpace ρ x) ≤ LinearMap.eqLocus
        (ρ (K (RootDatum.rootLattice C) k ζ ((RootDatum.rootLattice C).root i)) ^ ℓ i) 1 :=
      iSup_le fun x w hw => K_pow_order_apply _ (hv i) ρ (hw i).1
    exact hle (h.ge trivial)
  · intro h
    let f : I ⊕ I → Module.End k V := Sum.elim
      (fun i => ρ (K (RootDatum.rootLattice C) k ζ ((RootDatum.rootLattice C).root i)))
      (fun i => ρ (kBinomial (RootDatum.rootLattice C) k ζ i 0 (ℓ i)))
    have hK (i : I) : f (Sum.inl i) ^ ℓ i = 1 := h i
    have hcomm : Pairwise fun i j => Commute (f i) (f j) := by
      rintro (i | i) (j | j) -
      · exact (show Commute (K (RootDatum.rootLattice C) k ζ _) (K _ k ζ _) by
          rw [Commute, SemiconjBy, K_mul_K, K_mul_K, add_comm]).map ρ
      · exact (commute_kBinomial_K _ k ζ j 0 (ℓ j) _).symm.map ρ
      · exact (commute_kBinomial_K _ k ζ i 0 (ℓ i) _).map ρ
      · exact (commute_kBinomial_kBinomial _ k ζ i j 0 0 _ _).map ρ
    have hH (i : I) : ⨆ m : ℤ, (f (Sum.inr i)).eigenspace (m : k) = ⊤ :=
      iSup_eigenspace_kBinomial_eq_top _ (hv i) (hl i) (hodd i) ρ (h i)
    have hdiag : ∀ i, ⨆ μ, (f i).eigenspace μ = ⊤ := by
      rintro (i | i)
      · exact iSup_eigenspace_K_eq_top _ (hv i) (hl i) ρ (h i)
      · exact top_le_iff.1 ((hH i).ge.trans (iSup_le fun m => le_iSup _ (m : k)))
    rw [RestrictedUq.IsTypeOne, eq_top_iff, ← iSup_iInf_eigenspace_eq_top f hcomm hdiag]
    refine iSup_le fun χ => ?_
    by_cases hbot : ⨅ j, (f j).eigenspace (χ j) = ⊥
    · rw [hbot]
      exact bot_le
    obtain ⟨v, hv0, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hroot (i : I) : ∃ a : ℕ, a < ℓ i ∧ χ (Sum.inl i) = (((ζ ^ C.d i) ^ a : kˣ) : k) := by
      have h1 := (Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hv0 (Sum.inl i)))
      have h2 (r : ℕ) : (f (Sum.inl i) ^ r) v = χ (Sum.inl i) ^ r • v := by
        induction r with
        | zero => rw [pow_zero, pow_zero, Module.End.one_apply, one_smul]
        | succ r ih => rw [pow_succ, Module.End.mul_apply, h1, map_smul, ih, smul_smul, pow_succ']
      have h3 : χ (Sum.inl i) ^ ℓ i = 1 := smul_left_injective k hvne (by
        dsimp only
        rw [← h2, hK, Module.End.one_apply, one_smul])
      have : NeZero (ℓ i) := ⟨by have := hl i; omega⟩
      obtain ⟨a, ha, haχ⟩ := (IsPrimitiveRoot.coe_units_iff.2 (hv i)).eq_pow_of_pow_eq_one h3
      exact ⟨a, ha, haχ.symm.trans (Units.val_pow_eq_pow_val _ _).symm⟩
    have hint (i : I) : ∃ n : ℤ, χ (Sum.inr i) = n := by
      by_contra hn
      have h3 : (⊤ : Submodule k V) ≤ ⨆ μ, ⨆ (_ : μ ≠ χ (Sum.inr i)),
          (f (Sum.inr i)).eigenspace μ := by
        rw [← hH i]
        exact iSup_le fun m => le_iSup₂_of_le (m : k) (fun hm => hn ⟨m, hm.symm⟩) le_rfl
      exact hvne ((Submodule.disjoint_def.1 ((f (Sum.inr i)).eigenspaces_iSupIndep _)) v
        ((Submodule.mem_iInf _).1 hv0 (Sum.inr i)) (h3 trivial))
    choose a ha haχ using hroot
    choose n hn using hint
    refine le_trans (b := weightSpace ρ fun i => (a i : ℤ) + ℓ i * n i) (fun w hw i => ?_)
      (le_iSup (weightSpace ρ) _)
    have hwj (j : I ⊕ I) : f j w = χ j • w :=
      Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hw j)
    have h2 : ρ (K (RootDatum.rootLattice C) k ζ ((RootDatum.rootLattice C).root i)) w =
        (((ζ ^ C.d i) ^ ((a i : ℤ) + ℓ i * n i) : kˣ) : k) • w := by
      rw [zpow_add, zpow_mul_order (hv i), mul_one, zpow_natCast, ← haχ]
      exact hwj (Sum.inl i)
    refine ⟨h2, kBinomial_apply _ (hv i) (hl i) (hodd i) ρ h2 ?_⟩
    rw [qBinomialInt_add_mul_order_self (hv i) (hl i) (hodd i), qBinomialInt,
      if_pos (Int.natCast_nonneg _), Int.toNat_natCast, qBinomial_eq_zero_of_lt _ (ha i), zero_add,
      ← hn]
    exact hwj (Sum.inr i)

end Checks.TypeOne
