/-
Sums over `ℤ` indexed by quotient and remainder, and the comparison of two such sums.
-/
import Canon.Lemmas.CyclicExpansion.Lipschitz
import Canon.Lemmas.CyclicExpansion.FSum
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Sums over `ℤ` indexed by quotient and remainder

A sum `∑_{α < m} ∑_{n ∈ ℤ} G_α(n)` is a single sum over the integers `k = mn + α`.  For sums
`∑_k c(k) v_k` whose coefficients are values `F(q/p)` of Lipschitz maps with bounded support at
integer points `q`, two choices of the points at bounded distance give sums that differ by
`O(1/p)`, in any function `N` that is subadditive, absolutely homogeneous and at most `1` on the
`v_k`.
-/

namespace CyclicExpansion

/-- The remainder of `k` modulo `m`, as given by `Int.divModEquiv`, is `k % m`. -/
theorem coe_divModEquiv_snd (m : ℕ) [NeZero m] (k : ℤ) :
    (((Int.divModEquiv m k).2 : ℕ) : ℤ) = k % (m : ℤ) := by
  have hm : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
  show (((Fin.ofNat m (k.natMod m) : Fin m) : ℕ) : ℤ) = k % (m : ℤ)
  rw [Fin.val_ofNat, Int.natCast_mod, Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg _ hm),
    Int.emod_emod]

/-- Integers with the same remainder modulo `m` have the same second component under
`Int.divModEquiv`. -/
theorem divModEquiv_snd_eq (m : ℕ) [NeZero m] {a b : ℤ} (h : a % (m : ℤ) = b % (m : ℤ)) :
    (Int.divModEquiv m a).2 = (Int.divModEquiv m b).2 := by
  apply Fin.ext
  have h1 := coe_divModEquiv_snd m a
  have h2 := coe_divModEquiv_snd m b
  rw [h] at h1
  exact_mod_cast h1.trans h2.symm

/-- A sum over `α < m` of sums over `n ∈ ℤ` is the sum over the integers `k = mn + α`. -/
theorem sum_finsum_eq_finsum_divMod {M : Type*} [AddCommMonoid M] (m : ℕ) [NeZero m]
    (G : Fin m → ℤ → M) (hG : ∀ α, (Function.support (G α)).Finite) :
    ∑ α : Fin m, ∑ᶠ n : ℤ, G α n =
      ∑ᶠ k : ℤ, G (Int.divModEquiv m k).2 (Int.divModEquiv m k).1 := by
  have hfin : (Function.support fun x : ℤ × Fin m => G x.2 x.1).Finite := by
    refine ((Set.finite_iUnion fun α => hG α).prod
      (Set.finite_univ : (Set.univ : Set (Fin m)).Finite)).subset ?_
    rintro ⟨n, α⟩ hx
    exact ⟨Set.mem_iUnion.mpr ⟨α, hx⟩, Set.mem_univ _⟩
  rw [finsum_comp_equiv (Int.divModEquiv m) (f := fun x : ℤ × Fin m => G x.2 x.1),
    finsum_curry _ hfin]
  simp_rw [finsum_eq_sum_of_fintype]
  exact (finsum_sum_comm _ _ fun α _ => hG α).symm

/-- If `|a / m| ≤ B` then `|a| ≤ m (B + 1)`. -/
theorem abs_le_of_abs_ediv_le {m : ℕ} (hm : m ≠ 0) {a : ℤ} {B : ℕ} (h : |a / (m : ℤ)| ≤ B) :
    |a| ≤ (m : ℤ) * (B + 1) := by
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm
  have hpos : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have h1 := Int.mul_ediv_add_emod a m
  have h2 := Int.emod_nonneg a hm'
  have h3 := Int.emod_lt_of_pos a hpos
  obtain ⟨h4, h5⟩ := abs_le.mp h
  have h6 : (m : ℤ) * (a / m) ≤ m * B := mul_le_mul_of_nonneg_left h5 hpos.le
  have h7 : (m : ℤ) * -(B : ℤ) ≤ m * (a / m) := mul_le_mul_of_nonneg_left h4 hpos.le
  rw [abs_le]
  constructor <;> linarith

/-- Moving the dividend by `s` moves the quotient by at most `|s|`. -/
theorem abs_sub_ediv_sub_ediv_le {m : ℕ} (hm : m ≠ 0) (k s : ℤ) :
    |(k - s) / (m : ℤ) - k / (m : ℤ)| ≤ |s| := by
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm
  have hpos : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hone : (1 : ℤ) ≤ m := hpos
  rcases le_total 0 s with hs | hs
  · have h1 : (k - s) / (m : ℤ) ≤ k / (m : ℤ) := Int.ediv_le_ediv hpos (by linarith)
    have h2 : (k + -s * (m : ℤ)) / (m : ℤ) ≤ (k - s) / (m : ℤ) :=
      Int.ediv_le_ediv hpos (by nlinarith)
    rw [Int.add_mul_ediv_right _ _ hm'] at h2
    rw [abs_of_nonneg hs, abs_le]
    constructor <;> linarith
  · have h1 : k / (m : ℤ) ≤ (k - s) / (m : ℤ) := Int.ediv_le_ediv hpos (by linarith)
    have h2 : (k - s) / (m : ℤ) ≤ (k + -s * (m : ℤ)) / (m : ℤ) :=
      Int.ediv_le_ediv hpos (by nlinarith)
    rw [Int.add_mul_ediv_right _ _ hm'] at h2
    rw [abs_of_nonpos hs, abs_le]
    constructor <;> linarith

/-- The quotient by `m` and `δ` times the quotient by `m δ` differ by at most `δ`. -/
theorem abs_ediv_sub_mul_ediv_le {m δ : ℕ} (hδ : δ ≠ 0) (k : ℤ) :
    |k / (m : ℤ) - (δ : ℤ) * (k / ((m : ℤ) * (δ : ℤ)))| ≤ δ := by
  have hδ' : (δ : ℤ) ≠ 0 := by exact_mod_cast hδ
  have hpos : (0 : ℤ) < δ := by exact_mod_cast Nat.pos_of_ne_zero hδ
  rw [← Int.ediv_ediv_of_nonneg (Int.natCast_nonneg m)]
  have h1 := Int.mul_ediv_add_emod (k / (m : ℤ)) δ
  have h2 := Int.emod_nonneg (k / (m : ℤ)) hδ'
  have h3 := Int.emod_lt_of_pos (k / (m : ℤ)) hpos
  rw [abs_le]
  constructor <;> linarith

/-- A function `N` that vanishes at `0`, is subadditive and absolutely homogeneous, and is at
most `1` on the vectors `v k`, is bounded on a finite combination `∑_k b_k v_k` by the sum of the
`|b_k|`. -/
theorem apply_finsum_smul_le {M : Type*} [AddCommGroup M] [Module ℝ M] (N : M → ℝ) (h0 : N 0 = 0)
    (hadd : ∀ x y, N (x + y) ≤ N x + N y) (hsmul : ∀ (t : ℝ) (x : M), N (t • x) = |t| * N x)
    (v : ℤ → M) (hv : ∀ k, N (v k) ≤ 1) (b : ℤ → ℝ) (J : Finset ℤ) (hJ : ∀ k, k ∉ J → b k = 0) :
    N (∑ᶠ k : ℤ, b k • v k) ≤ ∑ k ∈ J, |b k| := by
  have hsupp : (Function.support fun k : ℤ => b k • v k) ⊆ J := by
    intro k hk
    rw [Function.mem_support] at hk
    by_contra hkJ
    apply hk
    rw [hJ k hkJ, zero_smul]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  refine (Finset.le_sum_of_subadditive N h0.le hadd J _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [hsmul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hv k)

/-- Comparison of two sums over `ℤ`: let the maps `F i` be Lipschitz with constant `L` and vanish
outside `[-R, R]`, and let `q k`, `q' k` be integers at distance at most `D` such that `|k|` is at
most `M (R p + 1) + S` whenever one of them is at most `R p` in absolute value.  Then the sums
`(1/p) ∑_k F_{j(k)}(q(k)/p) v_k` and `(1/p) ∑_k F_{j(k)}(q'(k)/p) v_k` differ by `O(1/p)`. -/
theorem apply_smul_finsum_sub_le {M₀ : Type*} [AddCommGroup M₀] [Module ℝ M₀] (N : M₀ → ℝ)
    (h0 : N 0 = 0) (hadd : ∀ x y, N (x + y) ≤ N x + N y)
    (hsmul : ∀ (t : ℝ) (x : M₀), N (t • x) = |t| * N x) (v : ℤ → M₀) (hv : ∀ k, N (v k) ≤ 1)
    {ι : Type*} (F : ι → ℝ → ℝ) {L : ℝ} {R : ℕ} (hL0 : 0 ≤ L)
    (hL : ∀ i s t, |F i s - F i t| ≤ L * |s - t|) (hR : ∀ i t, (R : ℝ) < |t| → F i t = 0)
    (p : ℕ) (hp : p ≠ 0) (j : ℤ → ι) (q q' : ℤ → ℤ) (D M S : ℕ)
    (hD : ∀ k, |q k - q' k| ≤ D)
    (hK : ∀ k, |q k| ≤ (R : ℤ) * p → |k| ≤ (M : ℤ) * (R * p + 1) + S)
    (hK' : ∀ k, |q' k| ≤ (R : ℤ) * p → |k| ≤ (M : ℤ) * (R * p + 1) + S) :
    N ((1 / (p : ℝ)) • ∑ᶠ k : ℤ, F (j k) (q k / p) • v k -
        (1 / (p : ℝ)) • ∑ᶠ k : ℤ, F (j k) (q' k / p) • v k) ≤
      ((2 * (M * (R + 1) + S) + 1 : ℕ) * (L * D)) / p := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  set K : ℕ := M * (R * p + 1) + S with hKdef
  set J : Finset ℤ := Finset.Icc (-(K : ℤ)) K with hJdef
  -- a coefficient vanishes outside `J`
  have hzero : ∀ (r : ℤ → ℤ), (∀ k, |r k| ≤ (R : ℤ) * p → |k| ≤ (M : ℤ) * (R * p + 1) + S) →
      ∀ k, k ∉ J → F (j k) (r k / p) = 0 := by
    intro r hr k hk
    apply hR
    by_contra hnot
    rw [not_lt, abs_div, abs_of_pos hpR, div_le_iff₀ hpR] at hnot
    have h1 : |r k| ≤ (R : ℤ) * p := by exact_mod_cast hnot
    have h2 := hr k h1
    apply hk
    rw [hJdef, Finset.mem_Icc, ← abs_le, hKdef]
    push_cast
    exact h2
  have hs1 : (Function.support fun k : ℤ => F (j k) (q k / p) • v k) ⊆ J := by
    intro k hk
    rw [Function.mem_support] at hk
    by_contra hkJ
    apply hk
    rw [hzero q hK k hkJ, zero_smul]
  have hs2 : (Function.support fun k : ℤ => F (j k) (q' k / p) • v k) ⊆ J := by
    intro k hk
    rw [Function.mem_support] at hk
    by_contra hkJ
    apply hk
    rw [hzero q' hK' k hkJ, zero_smul]
  rw [← smul_sub, ← finsum_sub_distrib (J.finite_toSet.subset hs1) (J.finite_toSet.subset hs2),
    hsmul]
  simp_rw [← sub_smul]
  have hb := apply_finsum_smul_le N h0 hadd hsmul v hv
    (fun k => F (j k) (q k / p) - F (j k) (q' k / p)) J
    (fun k hk => by rw [hzero q hK k hk, hzero q' hK' k hk, sub_zero])
  have hterm : ∀ k ∈ J, |F (j k) (q k / p) - F (j k) (q' k / p)| ≤ L * D / p := by
    intro k _
    refine (hL _ _ _).trans ?_
    rw [← sub_div, abs_div, abs_of_pos hpR, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hpR.le) hL0
    exact_mod_cast hD k
  have hsum : ∑ k ∈ J, |F (j k) (q k / p) - F (j k) (q' k / p)| ≤
      (2 * K + 1 : ℕ) * (L * D / p) := by
    refine (Finset.sum_le_card_nsmul J _ _ hterm).trans (le_of_eq ?_)
    rw [hJdef, Int.card_Icc, nsmul_eq_mul]
    congr 2
    omega
  have hcard : ((2 * K + 1 : ℕ) : ℝ) ≤ (2 * (M * (R + 1) + S) + 1 : ℕ) * p := by
    have h1 : 1 ≤ p := Nat.pos_of_ne_zero hp
    have h2 : 2 * K + 1 ≤ (2 * (M * (R + 1) + S) + 1) * p := by
      rw [hKdef]
      have h3 : M * (R * p + 1) ≤ M * (R + 1) * p := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left M (by nlinarith)
      have h4 : S ≤ S * p := Nat.le_mul_of_pos_right S h1
      nlinarith
    exact_mod_cast h2
  have hLD : 0 ≤ L * D / p := by positivity
  calc |1 / (p : ℝ)| * N (∑ᶠ k : ℤ, (F (j k) (q k / p) - F (j k) (q' k / p)) • v k)
      ≤ |1 / (p : ℝ)| * ((2 * K + 1 : ℕ) * (L * D / p)) :=
        mul_le_mul_of_nonneg_left (hb.trans hsum) (abs_nonneg _)
    _ ≤ |1 / (p : ℝ)| * ((2 * (M * (R + 1) + S) + 1 : ℕ) * p * (L * D / p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hLD) (abs_nonneg _)
    _ = ((2 * (M * (R + 1) + S) + 1 : ℕ) * (L * D)) / p := by
        rw [abs_of_pos (by positivity)]
        field_simp

/-- A finite family of continuous, compactly supported, piecewise polynomial maps has a common
Lipschitz constant and a common bound for the supports. -/
theorem exists_lipschitz_bound_of_piecewise_eval {J : Type*} [Fintype J] (f : J → ℝ → ℝ)
    (hf : ∀ j, Continuous (f j) ∧ HasCompactSupport (f j) ∧
      ∃ S : Finset ℝ, ∀ a b : ℝ, (∀ s ∈ S, s ∉ Set.Ioo a b) →
        ∃ q : Polynomial ℝ, ∀ t ∈ Set.Ioo a b, f j t = q.eval t) :
    ∃ (L : ℝ) (R : ℕ), 0 ≤ L ∧ (∀ j s t, |f j s - f j t| ≤ L * |s - t|) ∧
      ∀ j t, (R : ℝ) < |t| → f j t = 0 := by
  choose L hL0 hL using fun j => exists_lipschitz_of_piecewise_eval (hf j).1 (hf j).2.1 (hf j).2.2
  choose B R hB hfB hR using fun j => exists_bound_of_hasCompactSupport (hf j).1 (hf j).2.1
  refine ⟨∑ j, L j, ∑ j, R j, Finset.sum_nonneg fun j _ => hL0 j, fun j s t => ?_, fun j t ht => ?_⟩
  · refine (hL j s t).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    exact Finset.single_le_sum (fun i _ => hL0 i) (Finset.mem_univ j)
  · refine hR j t (lt_of_le_of_lt ?_ ht)
    have h1 : R j ≤ ∑ j, R j := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
    exact_mod_cast h1

/-- A sum over two indices whose first family of coefficients vanishes reduces to the second
index: `∑_{α < 2} ∑_{n ∈ ℤ} c_α(n) w_α(n)` with `c_0 = 0` is `∑_{n ∈ ℤ} c_1(n) w_1(n)`. -/
theorem sum_fin_two_ite_one_finsum {M : Type*} [AddCommMonoid M] [Module ℝ M] (g : ℤ → ℝ)
    (w : Fin (2 * 1) → ℤ → M) :
    ∑ α : Fin (2 * 1), ∑ᶠ n : ℤ, (if (α : ℕ) = 1 then g n else 0) • w α n =
      ∑ᶠ n : ℤ, g n • w ⟨1, by norm_num⟩ n := by
  rw [Finset.sum_eq_single (⟨1, by norm_num⟩ : Fin (2 * 1))]
  · simp
  · intro b _ hb
    have hb0 : (b : ℕ) ≠ 1 := fun h => hb (Fin.ext h)
    simp [hb0]
  · intro h
    exact absurd (Finset.mem_univ _) h

end CyclicExpansion
