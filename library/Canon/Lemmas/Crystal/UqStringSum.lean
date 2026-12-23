/-
Kashiwara's operators of an integrable module on sums along strings of weight vectors.
-/
import Canon.Lemmas.Crystal.UqString

/-!
# Kashiwara's operators on sums of strings of weight vectors

For an integrable module `V` of `U_q(𝔤)` the values of `f̃_i` and `ẽ_i` are known on the vectors
`F_i^(m) u`, `u` killed by `E_i` with `K_i u = q_i ^ l • u`, `m ≤ l`.  This file restates them for
finite sums `∑ n, F_i^(n) u_n` in which `u_n` is a weight vector killed by `E_i` whose weight
`μ_n` satisfies `n ≤ ⟨h_i, μ_n⟩`, with the divided powers written out, and shows that the two
operators are determined by their values on the strings.

## Main results

* `QuantumGroup.Uq.dividedF_natCast_apply`: `F_i^(n) u = ([n]_(q_i)!)⁻¹ • F_i ^ n • u`.
* `QuantumGroup.Uq.exists_K_root_smul_of_mem_weightSpace`: a weight vector `u ≠ 0` of weight `μ`
  with `d_i * n ≤ μ (root i)` has `K_i u = q_i ^ l • u` for some `l ≥ n`.
* `QuantumGroup.Uq.kashiwaraF_sum_weight_strings`, `QuantumGroup.Uq.kashiwaraE_sum_weight_strings`:
  the values of `f̃_i` and `ẽ_i` on a sum of strings of weight vectors.
* `QuantumGroup.Uq.eq_kashiwaraF_of_strings`, `QuantumGroup.Uq.eq_kashiwaraE_of_strings`: the
  operators are determined by their values on the strings.
-/

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}
variable {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

/-- The divided power `F_i^(n)` of a module at a natural exponent:
`F_i^(n) u = ([n]_(q_i)!)⁻¹ • F_i ^ n • u`. -/
theorem dividedF_natCast_apply (i : I) (n : ℕ) (u : V) :
    dividedF q R V i (n : ℤ) u = (qFactorial (q ^ C.d i) n)⁻¹ • F k q R i ^ n • u := by
  rw [dividedF_eq, Crystal.dividedPowerInt_natCast, LinearMap.smul_apply, toEnd_pow_apply]

/-- The divided power `F_i^(-1)` of a module is zero. -/
theorem dividedF_neg_one (i : I) : dividedF q R V i (-1) = 0 := by
  rw [dividedF_eq, Crystal.dividedPowerInt_of_neg _ _ (by norm_num)]

/-- On a module on which `E_i` and `F_i` are locally nilpotent, `q` not a root of unity, a
non-zero vector of weight `μ` with `d_i * n ≤ μ (root i)` is multiplied by `K_i` by `q_i ^ l`
for some natural number `l ≥ n`; that is, `n ≤ ⟨h_i, μ⟩`. -/
theorem exists_K_root_smul_of_mem_weightSpace (hq : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1) (i : I)
    (hnE : ∀ v : V, ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, F k q R i ^ N • v = 0)
    {wt : Λ →+ ℤ} {u : V} (hu : u ∈ weightSpace q R V wt) (hu0 : u ≠ 0) {n : ℕ}
    (hn : (C.d i : ℤ) * n ≤ wt (R.root i)) :
    ∃ l : ℕ, n ≤ l ∧ K k q R (R.root i) • u = ((q ^ C.d i : kˣ) : k) ^ l • u := by
  obtain ⟨c, hc⟩ := dvd_weight_root hq i hnE hnF hu hu0
  have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  have hnc : (n : ℤ) ≤ c := by
    rw [hc] at hn
    exact le_of_mul_le_mul_left hn hd
  obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (Int.natCast_nonneg n) hnc)
  refine ⟨l, by exact_mod_cast hnc, ?_⟩
  rw [hu (R.root i), hc, zpow_mul, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val]

/-- **The values of `f̃_i` on sums of strings of weight vectors.**  Let `V` be an integrable
module, `q` not a root of unity, and let `u_n`, `n` in a finite set, be vectors of weight
`λ + n α_i` killed by `E_i` with `n ≤ ⟨h_i, λ + n α_i⟩`.  Then
`f̃_i (∑ n, F_i^(n) u_n) = ∑ n, F_i^(n+1) u_n`. -/
theorem kashiwaraF_sum_weight_strings (hq : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1) (i : I)
    (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, F k q R i ^ N • v = 0)
    (wt : Λ →+ ℤ) (s : Finset ℕ) (u : ℕ → V)
    (hu : ∀ n ∈ s, u n ∈ weightSpace q R V (wt + n • R.pairing i))
    (hE : ∀ n ∈ s, E k q R i • u n = 0)
    (hn : ∀ n ∈ s, (C.d i : ℤ) * n ≤ (wt + n • R.pairing i) (R.root i)) :
    kashiwaraF q R V i (∑ n ∈ s, (qFactorial (q ^ C.d i) n)⁻¹ • F k q R i ^ n • u n) =
      ∑ n ∈ s, (qFactorial (q ^ C.d i) (n + 1))⁻¹ • F k q R i ^ (n + 1) • u n := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun n hns => ?_
  by_cases h0 : u n = 0
  · rw [h0, smul_zero, smul_zero, map_zero, smul_zero, smul_zero]
  · obtain ⟨l, hnl, hK⟩ := exists_K_root_smul_of_mem_weightSpace hq i hnE hnF (hu n hns) h0
      (hn n hns)
    have h := kashiwaraF_dividedF i (zpow_ne_one_of_not_root hq i) hV hnE hnF hnl (hE n hns) hK
    have h2 : dividedF q R V i ((n : ℤ) + 1) (u n) =
        (qFactorial (q ^ C.d i) (n + 1))⁻¹ • F k q R i ^ (n + 1) • u n := by
      have h3 := dividedF_natCast_apply (q := q) (R := R) i (n + 1) (u n)
      rwa [Nat.cast_add, Nat.cast_one] at h3
    rw [dividedF_natCast_apply] at h
    rw [h, h2]

/-- **The values of `ẽ_i` on sums of strings of weight vectors.**  Let `V` be an integrable
module, `q` not a root of unity, and let `u_n`, `n` in a finite set, be vectors of weight
`λ + n α_i` killed by `E_i` with `n ≤ ⟨h_i, λ + n α_i⟩`.  Then
`ẽ_i (∑ n, F_i^(n) u_n) = ∑ n ≥ 1, F_i^(n-1) u_n`. -/
theorem kashiwaraE_sum_weight_strings (hq : ∀ m : ℤ, m ≠ 0 → q ^ m ≠ 1) (i : I)
    (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, F k q R i ^ N • v = 0)
    (wt : Λ →+ ℤ) (s : Finset ℕ) (u : ℕ → V)
    (hu : ∀ n ∈ s, u n ∈ weightSpace q R V (wt + n • R.pairing i))
    (hE : ∀ n ∈ s, E k q R i • u n = 0)
    (hn : ∀ n ∈ s, (C.d i : ℤ) * n ≤ (wt + n • R.pairing i) (R.root i)) :
    kashiwaraE q R V i (∑ n ∈ s, (qFactorial (q ^ C.d i) n)⁻¹ • F k q R i ^ n • u n) =
      ∑ n ∈ s.erase 0, (qFactorial (q ^ C.d i) (n - 1))⁻¹ • F k q R i ^ (n - 1) • u n := by
  have key : ∀ n ∈ s, kashiwaraE q R V i ((qFactorial (q ^ C.d i) n)⁻¹ • F k q R i ^ n • u n) =
      if n = 0 then 0 else (qFactorial (q ^ C.d i) (n - 1))⁻¹ • F k q R i ^ (n - 1) • u n := by
    intro n hns
    by_cases h0 : u n = 0
    · rw [h0, smul_zero, smul_zero, map_zero, smul_zero, smul_zero, ite_self]
    · obtain ⟨l, hnl, hK⟩ := exists_K_root_smul_of_mem_weightSpace hq i hnE hnF (hu n hns) h0
        (hn n hns)
      have h := kashiwaraE_dividedF i (zpow_ne_one_of_not_root hq i) hV hnE hnF hnl (hE n hns) hK
      rw [dividedF_natCast_apply] at h
      rw [h]
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rw [if_pos rfl, Nat.cast_zero, zero_sub, dividedF_neg_one, LinearMap.zero_apply]
      · rw [if_neg hpos.ne']
        have e : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
        rw [e, dividedF_natCast_apply]
  rw [map_sum, Finset.sum_congr rfl key, Finset.sum_ite, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext n
  simp [Finset.mem_erase, and_comm]

/-- A linear operator sends `F_i^(m) u` to `F_i^(m+d) u` for all heads `u` of strings of length
at least `m` as soon as it does so for the vectors `u` killed by `E_i` with `K_i u = q_i ^ l • u`,
`l ≥ m`. -/
theorem apply_dividedF_of_mem_stringHead (i : I) (d : ℤ) (T : Module.End k V) (m : ℕ)
    (hT : ∀ (l : ℕ) (u : V), m ≤ l → E k q R i • u = 0 →
      K k q R (R.root i) • u = ((q ^ C.d i : kˣ) : k) ^ l • u →
      T (dividedF q R V i m u) = dividedF q R V i (m + d) u)
    {u : V} (hu : u ∈ stringHead q R V i m) :
    T (dividedF q R V i m u) = dividedF q R V i (m + d) u := by
  have hle : stringHead q R V i m ≤
      LinearMap.eqLocus (T ∘ₗ dividedF q R V i m) (dividedF q R V i (m + d)) := by
    refine iSup_le fun l => iSup_le fun hml x hx => ?_
    exact hT l x hml hx.1 (Module.End.mem_eigenspace_iff.mp hx.2)
  exact hle hu

/-- **`f̃_i` is determined by its values on the strings.**  On an integrable module, a linear
operator `T` with `T (F_i^(n) u) = F_i^(n+1) u` whenever `E_i u = 0`, `K_i u = q_i ^ l • u` and
`n ≤ l` is the operator `f̃_i`. -/
theorem eq_kashiwaraF_of_strings (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, F k q R i ^ N • v = 0) (T : Module.End k V)
    (hT : ∀ (n l : ℕ) (u : V), n ≤ l → E k q R i • u = 0 →
      K k q R (R.root i) • u = ((q ^ C.d i : kˣ) : k) ^ l • u →
      T ((qFactorial (q ^ C.d i) n)⁻¹ • F k q R i ^ n • u) =
        (qFactorial (q ^ C.d i) (n + 1))⁻¹ • F k q R i ^ (n + 1) • u) :
    T = kashiwaraF q R V i := by
  refine eq_stringShift i hq hV hnE hnF 1 T fun m u hu => ?_
  refine apply_dividedF_of_mem_stringHead i 1 T m (fun l x hml hEx hKx => ?_) hu
  have h2 : dividedF q R V i ((m : ℤ) + 1) x =
      (qFactorial (q ^ C.d i) (m + 1))⁻¹ • F k q R i ^ (m + 1) • x := by
    have h3 := dividedF_natCast_apply (q := q) (R := R) i (m + 1) x
    rwa [Nat.cast_add, Nat.cast_one] at h3
  rw [dividedF_natCast_apply, hT m l x hml hEx hKx, h2]

/-- **`ẽ_i` is determined by its values on the strings.**  On an integrable module, a linear
operator `T` which kills the vectors `u` with `E_i u = 0` and `K_i u = q_i ^ l • u`, and with
`T (F_i^(n+1) u) = F_i^(n) u` for these `u` whenever `n + 1 ≤ l`, is the operator `ẽ_i`. -/
theorem eq_kashiwaraE_of_strings (i : I) (hq : ∀ m : ℤ, m ≠ 0 → (q ^ C.d i) ^ m ≠ 1)
    (hV : IsTypeOne q R V)
    (hnE : ∀ v : V, ∃ N : ℕ, E k q R i ^ N • v = 0)
    (hnF : ∀ v : V, ∃ N : ℕ, F k q R i ^ N • v = 0) (T : Module.End k V)
    (hT0 : ∀ (l : ℕ) (u : V), E k q R i • u = 0 →
      K k q R (R.root i) • u = ((q ^ C.d i : kˣ) : k) ^ l • u → T u = 0)
    (hT : ∀ (n l : ℕ) (u : V), n + 1 ≤ l → E k q R i • u = 0 →
      K k q R (R.root i) • u = ((q ^ C.d i : kˣ) : k) ^ l • u →
      T ((qFactorial (q ^ C.d i) (n + 1))⁻¹ • F k q R i ^ (n + 1) • u) =
        (qFactorial (q ^ C.d i) n)⁻¹ • F k q R i ^ n • u) :
    T = kashiwaraE q R V i := by
  refine eq_stringShift i hq hV hnE hnF (-1) T fun m u hu => ?_
  refine apply_dividedF_of_mem_stringHead i (-1) T m (fun l x hml hEx hKx => ?_) hu
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · rw [Nat.cast_zero, zero_add, dividedF_neg_one, LinearMap.zero_apply, dividedF_eq,
      Crystal.dividedPowerInt_zero, Module.End.one_apply]
    exact hT0 l x hEx hKx
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have e : (((n + 1 : ℕ) : ℤ) + -1) = (n : ℤ) := by push_cast; ring
    rw [dividedF_natCast_apply, hT n l x hml hEx hKx, e, dividedF_natCast_apply]

end Uq

end QuantumGroup
