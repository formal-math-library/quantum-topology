import Canon.Lemmas.QuantumGroup.GTL.LogCoeff
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExpCoeff
import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.RingTheory.Adjoin.Basic

/-!
# The exponential of a power series, multiplied out

The coefficient of `u ^ n` in `exp (∑_{m ≥ 1} a m u ^ m)` is a sum over the ways to write `n` as an
ordered sum of positive integers. The coefficients `a m` lie in a ring that need not be commutative.

## Main results

* `Checks.QuantumAffine.expCoeff_eq_expSeries`: the exponential in the definition of the quantum
  affine algebra is this one.
* `Checks.QuantumAffine.commute_of_commute_expSeries`, `Checks.QuantumAffine.lie_of_lie_expSeries`:
  a bracket with the coefficients of an exponential determines the bracket with the exponents.
-/

namespace Checks.QuantumAffine

open QuantumGroup QuantumGroup.QuantumAffine Finset

variable {A : Type*} [Ring A]

/-- The coefficient of a power of a series without constant term: a sum over compositions. -/
theorem coeff_pow_eq_sum_composition {P : PowerSeries A} (h0 : PowerSeries.coeff 0 P = 0)
    (l n : ℕ) :
    PowerSeries.coeff n (P ^ l) = ∑ c : Composition n with c.length = l,
      (c.blocks.map fun m => PowerSeries.coeff m P).prod := by
  induction l generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs with hn
    · subst hn
      have hc : ∀ c : Composition 0, c.blocks = [] := fun c => c.blocks_eq_nil.2 rfl
      rw [filter_true_of_mem fun c _ => c.length_eq_zero.2 rfl, Fintype.sum_eq_single
        (default : Composition 0) fun c h => absurd (Composition.ext ((hc _).trans (hc _).symm)) h,
        hc, List.map_nil, List.prod_nil]
    · rw [filter_false_of_mem fun c _ => fun h => hn (c.length_eq_zero.1 h), sum_empty]
  | succ l ih =>
    rw [pow_succ', PowerSeries.coeff_mul]
    simp only [ih, mul_sum]
    rw [sum_sigma']
    have hpos : ∀ (m : ℕ) (y : A), PowerSeries.coeff m P * y ≠ 0 → 0 < m := fun m y h =>
      Nat.pos_of_ne_zero fun hm => h (by rw [hm, h0, zero_mul])
    refine sum_bij_ne_zero
      (fun x hx hne => (⟨x.1.1 :: x.2.blocks, fun {i} hi => ?_, ?_⟩ : Composition n))
      (fun x hx hne => ?_) (fun x hx hne y hy hne' hxy => ?_) (fun c hc hne => ?_)
      fun x hx hne => ?_
    · rcases List.mem_cons.1 hi with rfl | hi
      · exact hpos _ _ hne
      · exact x.2.blocks_pos hi
    · rw [List.sum_cons, x.2.blocks_sum]
      exact mem_antidiagonal.1 (mem_sigma.1 hx).1
    · simpa [Composition.length] using (mem_sigma.1 hx).2
    · obtain ⟨⟨i, j⟩, c⟩ := x
      obtain ⟨⟨i', j'⟩, c'⟩ := y
      obtain ⟨rfl, h⟩ := List.cons.inj (congrArg Composition.blocks hxy)
      obtain rfl : j = j' := (c.blocks_sum.symm.trans (congrArg List.sum h)).trans c'.blocks_sum
      exact congrArg _ (Composition.ext h)
    · obtain ⟨bs, hb, rfl⟩ := c
      have hl : bs.length = l + 1 := (mem_filter.1 hc).2
      obtain ⟨b, t, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
      refine ⟨⟨(b, t.sum), ⟨t, fun {i} hi => hb (List.mem_cons_of_mem _ hi), rfl⟩⟩, ?_, ?_, rfl⟩
      · exact mem_sigma.2 ⟨by simp, mem_filter.2
          ⟨mem_univ _, by simpa [Composition.length] using hl⟩⟩
      · simpa using hne
    · rw [List.map_cons, List.prod_cons]

variable [Algebra ℂ A]

/-- The coefficient of `u ^ n` in `exp (∑_{m ≥ 1} a m u ^ m)`, multiplied out: a sum over the ways
to write `n` as an ordered sum of positive integers. -/
noncomputable def expSeries (a : ℕ → A) (n : ℕ) : A :=
  ∑ c : Composition n, (c.length.factorial : ℂ)⁻¹ • (c.blocks.map a).prod

/-- The exponential in the definition of the quantum affine algebra is the multiplied out one. -/
theorem expCoeff_eq_expSeries (a : ℕ → A) (n : ℕ) : expCoeff a n = expSeries a n := by
  rw [expCoeff, expSeries, ← sum_fiberwise_of_maps_to (t := range (n + 1)) (g := Composition.length)
    fun c _ => mem_range.2 (Nat.lt_succ_of_le c.length_le)]
  refine sum_congr rfl fun l _ => ?_
  rw [coeff_pow_eq_sum_composition (by simp), smul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [(mem_filter.1 hc).2]
  congr 2
  refine List.map_congr_left fun m hm => ?_
  rw [PowerSeries.coeff_mk, if_neg (c.blocks_pos hm).ne']

/-- The exponential depends only on the coefficients of positive degree. -/
theorem expSeries_congr {a b : ℕ → A} (h : ∀ m, m ≠ 0 → a m = b m) (n : ℕ) :
    expSeries a n = expSeries b n :=
  sum_congr rfl fun c _ => by
    rw [List.map_congr_left fun m hm => h m (c.blocks_pos hm).ne']

/-- The exponential starts with `1`. -/
theorem expSeries_zero (a : ℕ → A) : expSeries a 0 = 1 := by
  rw [← expCoeff_eq_expSeries, expCoeff]
  simp

/-- An element that commutes with all coefficients of an exponential commutes with the exponents. -/
theorem commute_of_commute_expSeries {a : ℕ → A} {y : A} (h : ∀ n, Commute y (expSeries a n))
    (n : ℕ) (hn : n ≠ 0) : Commute y (a n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hp := Nat.pos_of_ne_zero hn
    have e := h n
    rw [expSeries, ← add_sum_erase _ _ (mem_univ (Composition.single n hp))] at e
    have hrest : Commute y (∑ c ∈ univ.erase (Composition.single n hp),
        (c.length.factorial : ℂ)⁻¹ • (c.blocks.map a).prod) := by
      refine Commute.sum_right _ _ _ fun c hc =>
        (Commute.list_prod_right _ _ fun b hb => ?_).smul_right _
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hb
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hm
      exact ih _ ((c.ne_single_iff hp).1 (ne_of_mem_erase hc) i) (c.blocks_pos hm).ne'
    simpa using (e.sub_right hrest)

/-- The derivative identity of the exponential of commuting exponents. -/
theorem smul_expSeries_succ {a : ℕ → A} (h : ∀ i j, i ≠ 0 → j ≠ 0 → Commute (a i) (a j)) (n : ℕ) :
    ((n : ℂ) + 1) • expSeries a (n + 1) =
      ∑ m ∈ range (n + 1), ((m : ℂ) + 1) • (a (m + 1) * expSeries a (n - m)) := by
  set s : Set A := Set.range fun m => a (m + 1)
  have hs : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact h _ _ i.succ_ne_zero j.succ_ne_zero
  let : CommRing (Algebra.adjoin ℂ s) :=
    { (inferInstance : Ring (Algebra.adjoin ℂ s)) with
      mul_comm := fun x y => Subtype.ext (Algebra.commute_of_mem_adjoin_of_forall_mem_commute y.2
        fun z hz => (Algebra.commute_of_mem_adjoin_of_forall_mem_commute x.2
          fun w hw => hs z hz w hw).symm) }
  set b : ℕ → Algebra.adjoin ℂ s := fun i => ⟨a (i - 1 + 1), Algebra.subset_adjoin ⟨i - 1, rfl⟩⟩
  have hb (m : ℕ) : (Algebra.adjoin ℂ s).val (expCoeff b m) = expSeries a m := by
    rw [map_expCoeff, expCoeff_eq_expSeries]
    exact expSeries_congr (fun i hi => congrArg a (Nat.sub_add_cancel (Nat.pos_of_ne_zero hi))) m
  have e := congrArg (Algebra.adjoin ℂ s).val (GTL.expCoeff_succ b n)
  simp only [map_smul, map_sum, map_mul, hb] at e
  exact e

/-- If the bracket with `y` multiplies an exponential of commuting exponents by `z u ^ m₀`, then it
takes the exponent of degree `m₀` to `z` and the others to `0`. -/
theorem lie_of_lie_expSeries {a : ℕ → A} (h : ∀ i j, i ≠ 0 → j ≠ 0 → Commute (a i) (a j))
    {y z : A} (hz : ∀ i, i ≠ 0 → Commute z (a i)) {m₀ : ℕ} (hm₀ : m₀ ≠ 0)
    (e : ∀ n, n ≠ 0 → ⁅y, expSeries a n⁆ = if m₀ ≤ n then z * expSeries a (n - m₀) else 0)
    (n : ℕ) (hn : n ≠ 0) : ⁅y, a n⁆ = if n = m₀ then z else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hp : ((p : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero p
    have hD (s t : A) : ⁅y, s * t⁆ = ⁅y, s⁆ * t + s * ⁅y, t⁆ := by
      simp only [Ring.lie_def]; noncomm_ring
    have hS (c : ℂ) (s : A) : ⁅y, c • s⁆ = c • ⁅y, s⁆ := by
      rw [Ring.lie_def, Ring.lie_def, smul_sub, smul_mul_assoc, mul_smul_comm]
    have hsum (f : ℕ → A) (k : ℕ) : ⁅y, ∑ m ∈ range k, f m⁆ = ∑ m ∈ range k, ⁅y, f m⁆ := by
      simp only [Ring.lie_def, mul_sum, sum_mul, sum_sub_distrib]
    have key := congrArg (⁅y, ·⁆) (smul_expSeries_succ h p)
    simp only [hS, hsum, hD] at key
    rw [sum_range_succ, Nat.sub_self, expSeries_zero, e _ p.succ_ne_zero] at key
    have h1 : ⁅y, (1 : A)⁆ = 0 := by rw [Ring.lie_def, mul_one, one_mul, sub_self]
    rw [h1, mul_zero, add_zero, mul_one] at key
    refine smul_right_injective A hp ?_
    simp only
    rw [← sub_eq_iff_eq_add'.2 key]
    have h2 : ∀ m ∈ range p, ((m : ℂ) + 1) •
        (⁅y, a (m + 1)⁆ * expSeries a (p - m) + a (m + 1) * ⁅y, expSeries a (p - m)⁆) =
        (if m + 1 = m₀ then ((m : ℂ) + 1) • (z * expSeries a (p - m)) else 0) +
          if m₀ ≤ p - m then ((m : ℂ) + 1) • (z * (a (m + 1) * expSeries a (p - m - m₀)))
            else 0 := by
      intro m hm
      have hm' := mem_range.1 hm
      rw [ih _ (by omega) m.succ_ne_zero, e _ (by omega)]
      split_ifs <;> simp [← mul_assoc, (hz (m + 1) m.succ_ne_zero).eq]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm₀
    simp only [Nat.succ_eq_add_one, add_left_inj] at h2 ⊢
    rw [sum_congr rfl h2, sum_add_distrib, sum_ite_eq', ← sum_filter]
    rcases lt_trichotomy p d with hd | rfl | hd
    · rw [if_neg (by omega), if_neg (by simp; omega), if_neg hd.ne,
        filter_false_of_mem fun m _ => by omega]
      simp
    · rw [if_pos le_rfl, if_neg (by simp), if_pos rfl, filter_false_of_mem fun m _ => by omega]
      simp [expSeries_zero]
    · obtain ⟨k, rfl⟩ : ∃ k, p = d + k + 1 := ⟨p - d - 1, by omega⟩
      have hf : {m ∈ range (d + k + 1) | d + 1 ≤ d + k + 1 - m} = range (k + 1) := by
        ext m
        simp only [mem_filter, mem_range]
        omega
      have hr := congrArg (z * ·) (smul_expSeries_succ h k)
      simp only [mul_sum, mul_smul_comm] at hr
      rw [if_pos (by omega), if_pos (by simp), if_neg (by omega), hf]
      have hi : ∀ m, d + k + 1 - m - (d + 1) = k - m := fun m => by omega
      simp only [hi, ← hr, show d + k + 1 + 1 - (d + 1) = k + 1 by omega,
        show d + k + 1 - d = k + 1 by omega, smul_zero]
      push_cast
      module

end Checks.QuantumAffine
