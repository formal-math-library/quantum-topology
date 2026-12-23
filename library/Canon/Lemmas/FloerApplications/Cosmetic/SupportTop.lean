/-
The top degree when the degrees lie on blocks whose height is a multiple of the numerator.
-/
import Canon.Lemmas.FloerApplications.Cosmetic.WeightCase
import Mathlib.Data.Finset.Max

/-!
# Support in the multiples of `P`

Let `R s` be empty unless `P ∣ s`, and not empty for every `s`.  The greatest degree of the second
side of the degree equation is attained only on the block zero, so it occurs in every class that
meets this block.  On the first side it is attained only at an end of a block `j P`, along which
the shift is affine of slope `2 j`.  The ends lie in the classes of `0` and of `q - 1`, so
`P ≤ 1` when `P ≤ q` and `q ≤ 2` when `q < P`.

## Main results

* `FarFloer.Cosmetic.shift_add_mul`: the shift is affine along such a block.
* `FarFloer.Cosmetic.top_degree_bound`: the bound.
-/

open Finset

namespace FarFloer.Cosmetic

variable {P q : ℕ} {σ : ℤ → ℤ}
  (hσ₀ : ∀ N : ℤ, 0 ≤ N → N < P → σ N = 0) (hσ : ∀ N : ℤ, σ (N + P) = σ N + 2 * (N / q))
  (hP : 0 < P) (hq : 0 < q) (hco : Nat.Coprime P q)

include hσ₀ hσ hP hq hco

omit hσ₀ hP in
/-- **The shift at `N + j q P`** is the shift at `N` plus `2 j N` and a constant. -/
theorem shift_add_mul (j : ℤ) : ∃ C : ℤ, ∀ N : ℤ, σ (N + j * q * P) = σ N + 2 * j * N + C := by
  let f : ℤ → ℤ := fun N => ∑ k ∈ range q, (N + k * P) / q - N
  have hfP : Function.Periodic f (P : ℤ) := by
    intro N
    have h := (sum_range_succ (fun k : ℕ => (N + k * P) / (q : ℤ)) q).symm.trans
      (sum_range_succ' (fun k : ℕ => (N + k * P) / (q : ℤ)) q)
    rw [Nat.cast_zero, zero_mul, add_zero, show N + (q : ℤ) * P = N + (P : ℤ) * q by ring,
      Int.add_mul_ediv_right _ _ (show (q : ℤ) ≠ 0 by omega)] at h
    have e : ∑ k ∈ range q, (N + P + k * P) / (q : ℤ) =
        ∑ k ∈ range q, (N + ((k + 1 : ℕ) : ℤ) * P) / (q : ℤ) :=
      sum_congr rfl fun k _ => by push_cast; ring_nf
    simp only [f, e]
    linarith
  have hfq : Function.Periodic f (q : ℤ) := by
    intro N
    have e : ∀ k ∈ range q, (N + q + k * P) / (q : ℤ) = (N + k * P) / (q : ℤ) + 1 := fun k _ => by
      rw [show N + (q : ℤ) + k * P = N + k * P + 1 * q by ring,
        Int.add_mul_ediv_right _ _ (by omega)]
    simp only [f, sum_congr rfl e, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
    ring
  have hf : ∀ N, f N = f 0 := fun N => by
    obtain ⟨a, b, hab⟩ : IsCoprime (P : ℤ) (q : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.2 (by simpa [Int.gcd] using hco)
    have h := ((hfP.int_mul (N * a)).add_period (hfq.int_mul (N * b))) 0
    simp only [Int.cast_id, zero_add] at h
    rwa [show N * a * P + N * b * q = N by linear_combination N * hab] at h
  have hstep : ∀ N : ℤ, ∀ n : ℕ,
      σ (N + n * P) = σ N + 2 * ∑ k ∈ range n, (N + k * P) / (q : ℤ) := by
    intro N n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, show N + ((n + 1 : ℕ) : ℤ) * P = N + n * P + P by push_cast; ring, hσ, ih]
      ring
  have hone : ∀ N : ℤ, σ (N + (q : ℤ) * P) = σ N + 2 * N + 2 * f 0 := fun N => by
    rw [hstep, ← hf N]
    simp only [f]
    ring
  induction j using Int.induction_on with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨C + 2 * f 0 + 2 * i * q * P, fun N => ?_⟩
    rw [show N + (i + 1) * q * P = N + i * q * P + q * P by ring, hone, hC]
    ring
  | pred i ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨C - 2 * f 0 + 2 * (i + 1) * q * P, fun N => ?_⟩
    have h := hone (N + (-i - 1) * q * P)
    rw [show N + (-(i : ℤ) - 1) * q * P + q * P = N + -i * q * P by ring, hC] at h
    linarith

variable {R : ℤ → Multiset ℤ} {W : Finset ℤ} {π : Equiv.Perm (Fin P)}
  (hW : ∀ N : ℤ, R (N / q) ≠ 0 → N ∈ W)
  (hE : ∀ x : Fin P,
    ∑ N ∈ W.filter (fun N => N % (P : ℤ) = (x : ℤ)), (R (N / q)).map (· + σ N) =
      ∑ N ∈ W.filter (fun N => N % (P : ℤ) = ((π x : Fin P) : ℤ)),
        (R (N / q)).map (· + (1 - 2 * (N / q) - σ N)))
  (hdvd : ∀ s, R s ≠ 0 → (P : ℤ) ∣ s)

include hW hE hdvd

/-- **The bound from the top degree.** -/
theorem top_degree_bound {s : ℤ} (hR : R s ≠ 0) :
    (P ≤ q → P ≤ 1) ∧ (q < P → q ≤ 2) := by
  classical
  -- the labels with a degree, and the degrees of the second side
  let Plus : ℤ → Multiset ℤ := fun N => (R (N / q)).map (· + σ N)
  let Minus : ℤ → Multiset ℤ := fun N => (R (N / q)).map (· + (1 - 2 * (N / q) - σ N))
  have hmem : ∀ {f : ℤ → Multiset ℤ} {A : ℤ → Prop} [DecidablePred A] {e : ℤ},
      e ∈ ∑ N ∈ W.filter A, f N ↔ ∃ N ∈ W, A N ∧ e ∈ f N := fun {f A _ e} => by
    simp [Multiset.mem_sum, and_assoc]
  let T : Finset ℤ := W.biUnion fun N => (Minus N).toFinset
  have hs' : s * q / (q : ℤ) = s := Int.mul_ediv_cancel _ (show (q : ℤ) ≠ 0 by omega)
  obtain ⟨d₀, hd₀⟩ := Multiset.exists_mem_of_ne_zero hR
  have hsW : s * q ∈ W := hW _ (by rwa [hs'])
  have hTne : T.Nonempty := ⟨d₀ + (1 - 2 * s - σ (s * q)),
    mem_biUnion.2 ⟨s * q, hsW, Multiset.mem_toFinset.2 (Multiset.mem_map.2
      ⟨d₀, by rw [hs']; exact hd₀, by rw [hs']⟩)⟩⟩
  let M := T.max' hTne
  have hminus : ∀ N ∈ W, ∀ e ∈ Minus N, e ≤ M := fun N hN e he =>
    T.le_max' e (mem_biUnion.2 ⟨N, hN, Multiset.mem_toFinset.2 he⟩)
  let ι : ℤ → Fin P := fun N =>
    ⟨(N % P).toNat, by
      have := Int.emod_lt_of_pos N (show (0 : ℤ) < P by omega)
      have := Int.emod_nonneg N (show (P : ℤ) ≠ 0 by omega)
      omega⟩
  have hι : ∀ N, N % (P : ℤ) = ((ι N : Fin P) : ℤ) := fun N => by
    have := Int.emod_nonneg N (show (P : ℤ) ≠ 0 by omega)
    simp only [ι]
    omega
  -- a degree of the first side is at most `M`
  have hplus : ∀ N ∈ W, ∀ e ∈ Plus N, e ≤ M := fun N hN e he => by
    have h : e ∈ ∑ K ∈ W.filter (fun K => K % (P : ℤ) = (ι N : ℤ)), Plus K :=
      hmem.2 ⟨N, hN, hι N, he⟩
    rw [hE] at h
    obtain ⟨K, hK, -, hKe⟩ := hmem.1 h
    exact hminus K hK e hKe
  -- the top of the second side is on the block zero
  obtain ⟨N₀, hN₀, hM₀⟩ : ∃ N ∈ W, M ∈ Minus N := by
    obtain ⟨N, hN, h⟩ := mem_biUnion.1 (T.max'_mem hTne)
    exact ⟨N, hN, Multiset.mem_toFinset.1 h⟩
  obtain ⟨d, hd, hdM⟩ := Multiset.mem_map.1 hM₀
  have hzero : N₀ / (q : ℤ) = 0 := by
    by_contra h
    have := shift_difference_pos hσ₀ hσ hP hq h
    have := hplus N₀ hN₀ (d + σ N₀) (Multiset.mem_map_of_mem _ hd)
    omega
  have hσblock : ∀ N : ℤ, 0 ≤ N → N < q → σ N = 0 := fun N h₀ h₁ => by
    obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le h₀
    exact (shift_natCast hσ₀ hσ hP l).2.2 (by exact_mod_cast h₁)
  have hrange := (Int.ediv_eq_iff_of_pos (show (0 : ℤ) < q by omega)).1 hzero
  rw [hzero, hσblock N₀ (by omega) (by omega)] at hdM
  rw [hzero] at hd
  -- the classes in which the first side attains the top
  let ends : Finset (Fin P) := {ι 0, ι ((q : ℤ) - 1)}
  let inner : Finset (Fin P) := univ.filter fun y => (y : ℕ) < q
  have hmaps : ∀ y ∈ inner, π.symm y ∈ ends := by
    intro y hy
    rw [mem_filter] at hy
    set x := π.symm y with hx
    have hy' : π x = y := π.apply_symm_apply y
    have hdiv : (y : ℤ) / (q : ℤ) = 0 :=
      Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast hy.2)
    have hMmem : M ∈ ∑ K ∈ W.filter (fun K => K % (P : ℤ) = (x : ℤ)), Plus K := by
      rw [hE x, hy']
      refine hmem.2 ⟨(y : ℤ), hW _ ?_, Int.emod_eq_of_lt (by omega) (by omega),
        Multiset.mem_map.2 ⟨d, ?_, ?_⟩⟩ <;> rw [hdiv]
      · exact fun h => by rw [h] at hd; simp at hd
      · exact hd
      · rw [hσblock _ (by omega) (by exact_mod_cast hy.2)]
        linarith
    obtain ⟨N, hN, hNx, hNM⟩ := hmem.1 hMmem
    obtain ⟨e, he, heM⟩ := Multiset.mem_map.1 hNM
    have hne : N / (q : ℤ) ≠ 0 := fun h => by
      have h' := (Int.ediv_eq_iff_of_pos (show (0 : ℤ) < q by omega)).1 h
      rw [h] at he
      rw [hσblock N (by omega) (by omega)] at heM
      have := hminus N hN (e + 1) (Multiset.mem_map.2
        ⟨e, by rw [h]; exact he, by rw [h, hσblock N (by omega) (by omega)]; ring⟩)
      omega
    have hNR : R (N / q) ≠ 0 := fun h => by rw [h] at he; simp at he
    obtain ⟨j, hj⟩ := hdvd _ hNR
    obtain ⟨C, hC⟩ := shift_add_mul hσ hq hco j
    have hj0 : j ≠ 0 := fun h => hne (by rw [hj, h, mul_zero])
    -- the position of `N` in its block
    set i := N - j * q * P with hi
    have hblock := (Int.ediv_eq_iff_of_pos (show (0 : ℤ) < q by omega)).1 hj
    have hi₀ : 0 ≤ i ∧ i < q := by constructor <;> linarith
    have hval : ∀ k : ℤ, 0 ≤ k → k < q → e + (2 * j * k + C) ≤ M := fun k h₀ h₁ => by
      have hk : (k + j * q * P) / (q : ℤ) = N / (q : ℤ) := by
        rw [hj, show k + j * q * P = k + (P * j) * q by ring,
          Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt h₀ h₁, zero_add]
      have := hplus (k + j * q * P) (hW _ (by rwa [hk])) (e + σ (k + j * q * P))
        (Multiset.mem_map.2 ⟨e, by rwa [hk], rfl⟩)
      rwa [hC, hσblock k h₀ h₁, zero_add] at this
    have hMi : M = e + (2 * j * i + C) := by
      rw [← heM, show N = i + j * q * P by ring, hC, hσblock i hi₀.1 hi₀.2, zero_add]
    have hend : i = 0 ∨ i = (q : ℤ) - 1 := by
      by_contra h
      rcases lt_or_gt_of_ne hj0 with hn | hp
      · have := hval (i - 1) (by omega) (by omega)
        linarith
      · have := hval (i + 1) (by omega) (by omega)
        linarith
    have hxi : x = ι i := Fin.ext <| by
      have h₁ : ((ι i : Fin P) : ℤ) = (x : ℤ) := by
        rw [← hι, ← hNx, hi, show N - j * q * P = N + -(j * q) * P by ring,
          Int.add_mul_emod_self_right]
      omega
    simp only [ends, mem_insert, mem_singleton, hxi]
    exact hend.imp (congrArg ι) (congrArg ι)
  have hcard : inner.card ≤ ends.card :=
    card_le_card_of_injOn π.symm hmaps π.symm.injective.injOn
  constructor
  · intro hPq
    have hinner : inner.card = P := by
      simp only [inner]
      rw [filter_true_of_mem fun (y : Fin P) _ => lt_of_lt_of_le y.isLt hPq, card_univ,
        Fintype.card_fin]
    by_contra h
    have htwo : P = 2 := by
      have : ends.card ≤ 2 := card_le_two
      omega
    subst htwo
    have : (q : ℕ) % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one q with h' | h'
      · have := Nat.eq_one_of_dvd_coprimes hco dvd_rfl (Nat.dvd_of_mod_eq_zero h')
        omega
      · exact h'
    have heq : ι ((q : ℤ) - 1) = ι 0 := Fin.ext <| by simp only [ι]; omega
    simp only [ends, heq, insert_eq_of_mem (mem_singleton_self _), card_singleton] at hcard
    omega
  · intro hqP
    have hinner : inner.card = q := by
      have : inner = univ.map (Fin.castLEEmb hqP.le) := by
        ext y
        simp only [inner, mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
        exact ⟨fun h => ⟨⟨y, h⟩, Fin.ext rfl⟩, fun ⟨z, hz⟩ => hz ▸ z.isLt⟩
      rw [this, card_map, card_univ, Fintype.card_fin]
    have : ends.card ≤ 2 := card_le_two
    omega

end FarFloer.Cosmetic
