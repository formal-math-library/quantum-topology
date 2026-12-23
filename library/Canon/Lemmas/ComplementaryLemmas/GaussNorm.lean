import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.RingTheory.PowerSeries.Restricted
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# The value of a power series at the Gauss point of a disc

Let `L` be a complete ultrametric field and `f` a power series that converges on the closed disc of
radius `R` round `0`. Round a point `x` of that disc `f` has an expansion `∑ aₙ (T - x)ⁿ`
(`ComplementaryLemmas.GaussNorm.expansion`), and its value at the Gauss point of the disc `D(x, r)`,
`r ≤ R`, is `sup |aₙ| rⁿ` (`ComplementaryLemmas.GaussNorm.value`).

* `expansion_mul`, `expansion_add`, `expansion_one`: expanding round `x` is a ring homomorphism.
* `value_mul`, `value_add_le`: the value at the Gauss point is multiplicative and ultrametric.
* `value_congr`: it depends on the disc and not on its centre.
* `iSup_nnnorm_eval_eq_value`: if `|Lˣ|` is dense, as it is for algebraically closed `L`, then the
  value is the supremum of `|f(y)|` over the points `y` of the disc.
-/

noncomputable section

open Filter Topology PowerSeries
open scoped NNReal

namespace ComplementaryLemmas.GaussNorm

variable {L : Type*} [NormedField L]

/-- The expansion of the power series `f` round `x`: the series with the coefficients
`aₙ = ∑ₘ (m choose n) fₘ x^(m - n)`, so that `f = ∑ aₙ (T - x)ⁿ`. -/
def expansion (x : L) (f : PowerSeries L) : PowerSeries L :=
  PowerSeries.mk fun n => ∑' m, (m.choose n : L) * coeff m f * x ^ (m - n)

/-- The coefficients of the expansion round `x`. -/
theorem coeff_expansion (x : L) (f : PowerSeries L) (n : ℕ) :
    coeff n (expansion x f) = ∑' m, (m.choose n : L) * coeff m f * x ^ (m - n) :=
  coeff_mk _ _

/-- The value `sup |aₙ| rⁿ` of `f = ∑ aₙ (T - x)ⁿ` at the Gauss point of the disc `D(x, r)`. -/
def value (x : L) (r : ℝ≥0) (f : PowerSeries L) : ℝ≥0 :=
  ⨆ n, ‖coeff n (expansion x f)‖₊ * r ^ n

section Gauss

variable [IsUltrametricDist L] {r : ℝ≥0} {g h : PowerSeries L}

omit [IsUltrametricDist L] in
/-- The terms `|gₙ| rⁿ` of a series that converges on the disc of radius `r` tend to `0`. -/
theorem tendsto_nnnorm (hg : IsRestricted (r : ℝ) g) :
    Tendsto (fun n => ‖coeff n g‖₊ * r ^ n) atTop (𝓝 0) := by
  rw [← NNReal.tendsto_coe]
  simpa using! (isRestricted_iff' _ _).1 hg

omit [IsUltrametricDist L] in
/-- The terms `|gₙ| rⁿ` of a series that converges on the disc of radius `r` are bounded. -/
theorem bddAbove_nnnorm (hg : IsRestricted (r : ℝ) g) :
    BddAbove (Set.range fun n => ‖coeff n g‖₊ * r ^ n) :=
  (tendsto_nnnorm hg).bddAbove_range

omit [IsUltrametricDist L] in
/-- A positive supremum of the terms `|gₙ| rⁿ` is attained, and there is a first place where it
is. -/
theorem exists_first_eq_iSup (hg : IsRestricted (r : ℝ) g)
    (h0 : 0 < ⨆ n, ‖coeff n g‖₊ * r ^ n) :
    ∃ i, ‖coeff i g‖₊ * r ^ i = ⨆ n, ‖coeff n g‖₊ * r ^ n ∧
      ∀ j < i, ‖coeff j g‖₊ * r ^ j < ⨆ n, ‖coeff n g‖₊ * r ^ n := by
  classical
  have hex : ∃ i, ‖coeff i g‖₊ * r ^ i = ⨆ n, ‖coeff n g‖₊ * r ^ n := by
    by_contra hne
    push Not at hne
    set M := ⨆ n, ‖coeff n g‖₊ * r ^ n with hM
    have hlt : ∀ i, ‖coeff i g‖₊ * r ^ i < M := fun i =>
      lt_of_le_of_ne (le_ciSup (bddAbove_nnnorm hg) i) (hne i)
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((tendsto_nnnorm hg).eventually (gt_mem_nhds (half_pos h0)))
    have hB : M ≤ max (M / 2) ((Finset.range N).sup fun i => ‖coeff i g‖₊ * r ^ i) := by
      refine ciSup_le fun i => ?_
      rcases lt_or_ge i N with hi | hi
      · exact le_max_of_le_right
          (Finset.le_sup (f := fun i => ‖coeff i g‖₊ * r ^ i) (Finset.mem_range.2 hi))
      · exact le_max_of_le_left (hN i hi).le
    refine absurd hB (not_le.2 (max_lt (NNReal.half_lt_self h0.ne') ?_))
    exact (Finset.sup_lt_iff (by simpa using h0)).2 fun i _ => hlt i
  refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj => ?_⟩
  exact lt_of_le_of_ne (le_ciSup (bddAbove_nnnorm hg) j) (Nat.find_min hex hj)

/-- **Gauss's lemma**: `sup |gₙ| rⁿ` is multiplicative on the series that converge on the disc of
radius `r`. -/
theorem iSup_nnnorm_mul (hg : IsRestricted (r : ℝ) g) (hh : IsRestricted (r : ℝ) h) :
    ⨆ n, ‖coeff n (g * h)‖₊ * r ^ n =
      (⨆ n, ‖coeff n g‖₊ * r ^ n) * ⨆ n, ‖coeff n h‖₊ * r ^ n := by
  have hterm : ∀ i j, ‖coeff i g * coeff j h‖₊ * r ^ (i + j) =
      (‖coeff i g‖₊ * r ^ i) * (‖coeff j h‖₊ * r ^ j) := fun i j => by
    rw [nnnorm_mul, pow_add]; ring
  have hG := le_ciSup (bddAbove_nnnorm hg)
  have hH := le_ciSup (bddAbove_nnnorm hh)
  refine le_antisymm (ciSup_le fun n => ?_) ?_
  · rw [coeff_mul]
    obtain ⟨p, hp, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (t := Finset.antidiagonal n) ⟨(0, n), by simp⟩ fun p => coeff p.1 g * coeff p.2 h
    rw [Finset.mem_antidiagonal] at hp
    have hle' : ‖∑ p ∈ Finset.antidiagonal n, coeff p.1 g * coeff p.2 h‖₊ ≤
        ‖coeff p.1 g * coeff p.2 h‖₊ := hle
    refine (mul_le_mul_left hle' _).trans ?_
    rw [← hp, hterm]
    exact mul_le_mul' (hG _) (hH _)
  · rcases eq_or_ne (⨆ n, ‖coeff n g‖₊ * r ^ n) 0 with h0 | h0
    · rw [h0, zero_mul]; exact zero_le
    rcases eq_or_ne (⨆ n, ‖coeff n h‖₊ * r ^ n) 0 with h1 | h1
    · rw [h1, mul_zero]; exact zero_le
    obtain ⟨i, hi, hi'⟩ := exists_first_eq_iSup hg (pos_iff_ne_zero.2 h0)
    obtain ⟨j, hj, hj'⟩ := exists_first_eq_iSup hh (pos_iff_ne_zero.2 h1)
    have hsum : ‖coeff (i + j) (g * h)‖ = ‖coeff i g * coeff j h‖ := by
      rw [coeff_mul]
      refine IsNonarchimedean.apply_sum_eq_of_lt (f := fun a : L => ‖a‖)
        IsUltrametricDist.isNonarchimedean_norm (fun a => (norm_neg a).symm)
        (k := (i, j)) (l := fun p : ℕ × ℕ => coeff p.1 g * coeff p.2 h) (by simp) fun p hp hne => ?_
      rw [Finset.mem_antidiagonal] at hp
      have hlt : ‖coeff p.1 g * coeff p.2 h‖₊ * r ^ (i + j) <
          ‖coeff i g * coeff j h‖₊ * r ^ (i + j) := by
        rw [hterm i j, hi, hj, ← hp, hterm]
        rcases lt_or_ge p.1 i with h2 | h2
        · exact (mul_le_mul' le_rfl (hH _)).trans_lt
            (mul_lt_mul_of_pos_right (hi' _ h2) (pos_iff_ne_zero.2 h1))
        · have h3 : p.2 < j := by
            rcases h2.eq_or_lt with h2 | h2
            · exact absurd (Prod.ext h2.symm (by omega)) hne
            · omega
          exact mul_lt_mul' (hG _) (hj' _ h3) zero_le (pos_iff_ne_zero.2 h0)
      have hlt' : ‖coeff p.1 g * coeff p.2 h‖₊ < ‖coeff i g * coeff j h‖₊ :=
        lt_of_mul_lt_mul_right hlt zero_le
      exact hlt'
    rw [← hi, ← hj, ← hterm]
    refine le_trans (le_of_eq ?_) (le_ciSup (bddAbove_nnnorm (isRestricted.mul _ hg hh)) (i + j))
    rw [show ‖coeff (i + j) (g * h)‖₊ = ‖coeff i g * coeff j h‖₊ from NNReal.eq hsum]

end Gauss

section Expansion

variable [IsUltrametricDist L] {x : L} {R r : ℝ≥0} {f g : PowerSeries L}

/-- The terms of the series for the `n`-th coefficient of the expansion round `x`, `|x| ≤ R`:
`|(m choose n) fₘ x^(m - n)| Rⁿ ≤ |fₘ| Rᵐ`. -/
theorem nnnorm_term_mul_le (hx : ‖x‖₊ ≤ R) (n m : ℕ) :
    ‖(m.choose n : L) * coeff m f * x ^ (m - n)‖₊ * R ^ n ≤ ‖coeff m f‖₊ * R ^ m := by
  rcases lt_or_ge m n with hm | hm
  · rw [Nat.choose_eq_zero_of_lt hm, Nat.cast_zero, zero_mul, zero_mul, nnnorm_zero, zero_mul]
    exact zero_le
  · have h1 : ‖(m.choose n : L)‖₊ ≤ 1 := IsUltrametricDist.nnnorm_natCast_le_one L _
    calc ‖(m.choose n : L) * coeff m f * x ^ (m - n)‖₊ * R ^ n
        = ‖(m.choose n : L)‖₊ * (‖coeff m f‖₊ * (‖x‖₊ ^ (m - n) * R ^ n)) := by
          rw [nnnorm_mul, nnnorm_mul, nnnorm_pow]; ring
      _ ≤ 1 * (‖coeff m f‖₊ * (R ^ (m - n) * R ^ n)) := by gcongr
      _ = ‖coeff m f‖₊ * R ^ m := by rw [one_mul, ← pow_add, Nat.sub_add_cancel hm]

/-- The series for the coefficients of the expansion round `x` converge. -/
theorem summable_term [CompleteSpace L] (hR : 0 < R) (hf : IsRestricted (R : ℝ) f) (hx : ‖x‖₊ ≤ R)
    (n : ℕ) : Summable fun m => (m.choose n : L) * coeff m f * x ^ (m - n) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
  have h := (tendsto_nnnorm hf).mul_const (R ^ n)⁻¹
  rw [zero_mul, ← NNReal.tendsto_coe] at h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) h
  have h1 := nnnorm_term_mul_le (f := f) hx n m
  rw [← le_mul_inv_iff₀ (pow_pos hR n)] at h1
  exact_mod_cast h1

/-- `|aₙ| Rⁿ` is at most any bound of the `|fₘ| Rᵐ`, `m ≥ n`. -/
theorem nnnorm_coeff_expansion_mul_le (hR : 0 < R) (hx : ‖x‖₊ ≤ R) (n : ℕ) {B : ℝ≥0}
    (hB : ∀ m, n ≤ m → ‖coeff m f‖₊ * R ^ m ≤ B) : ‖coeff n (expansion x f)‖₊ * R ^ n ≤ B := by
  rw [← le_mul_inv_iff₀ (pow_pos hR n), coeff_expansion]
  refine IsUltrametricDist.nnnorm_tsum_le_of_forall_le fun m => ?_
  rw [le_mul_inv_iff₀ (pow_pos hR n)]
  rcases lt_or_ge m n with hm | hm
  · rw [Nat.choose_eq_zero_of_lt hm, Nat.cast_zero, zero_mul, zero_mul, nnnorm_zero, zero_mul]
    exact zero_le
  · exact (nnnorm_term_mul_le hx n m).trans (hB m hm)

/-- The expansion round `x` converges on the disc of radius `R` as well. -/
theorem isRestricted_expansion (hR : 0 < R) (hf : IsRestricted (R : ℝ) f) (hx : ‖x‖₊ ≤ R) :
    IsRestricted (R : ℝ) (expansion x f) := by
  rw [isRestricted_iff']
  have h : Tendsto (fun n => ‖coeff n (expansion x f)‖₊ * R ^ n) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => absurd ha not_lt_zero, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((tendsto_nnnorm hf).eventually (gt_mem_nhds (half_pos hε)))
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    exact (nnnorm_coeff_expansion_mul_le hR hx n fun m hm => (hN m (hn.trans hm)).le).trans_lt
      (NNReal.half_lt_self hε.ne')
  simpa using! NNReal.tendsto_coe.2 h

omit [IsUltrametricDist L] in
/-- A series that converges on a disc converges on the smaller ones. -/
theorem isRestricted_of_le (hf : IsRestricted (R : ℝ) f) (hr : r ≤ R) :
    IsRestricted (r : ℝ) f := by
  rw [isRestricted_iff'] at hf ⊢
  exact squeeze_zero (fun n => by positivity) (fun n => by gcongr) hf

variable [CompleteSpace L]

/-- Expanding round `x` is additive. -/
theorem expansion_add (hR : 0 < R) (hf : IsRestricted (R : ℝ) f) (hg : IsRestricted (R : ℝ) g)
    (hx : ‖x‖₊ ≤ R) : expansion x (f + g) = expansion x f + expansion x g := by
  ext n
  rw [map_add, coeff_expansion, coeff_expansion, coeff_expansion,
    ← (summable_term hR hf hx n).tsum_add (summable_term hR hg hx n)]
  refine tsum_congr fun m => ?_
  rw [map_add]
  ring

omit [IsUltrametricDist L] [CompleteSpace L] in
/-- The expansion of a constant is the constant. -/
theorem expansion_C (c : L) : expansion x (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  rw [coeff_expansion, tsum_eq_single 0 fun m hm => by
    rw [coeff_C, if_neg hm, mul_zero, zero_mul]]
  rw [coeff_C, coeff_C, if_pos rfl, Nat.zero_sub, pow_zero, mul_one]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.choose_self, Nat.cast_one, one_mul, if_pos rfl]
  · rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hn), Nat.cast_zero, zero_mul, if_neg hn]

omit [CompleteSpace L] in
/-- An ultrametric field is a nonarchimedean ring. -/
theorem nonarchimedeanRing : NonarchimedeanRing L :=
  { is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }

/-- The products of the terms of the series for two coefficients are summable. -/
theorem summable_term_mul_term (hR : 0 < R) (hf : IsRestricted (R : ℝ) f)
    (hg : IsRestricted (R : ℝ) g) (hx : ‖x‖₊ ≤ R) (p : ℕ × ℕ) : Summable fun q : ℕ × ℕ =>
      ((q.1.choose p.1 : L) * coeff q.1 f * x ^ (q.1 - p.1)) *
        ((q.2.choose p.2 : L) * coeff q.2 g * x ^ (q.2 - p.2)) := by
  have h1 := summable_term hR hf hx p.1
  have h2 := summable_term hR hg hx p.2
  have h := @Summable.mul_of_nonarchimedean _ _ L _ _ _ nonarchimedeanRing _ _ h1 h2
  exact h

/-- **Expanding round `x` is multiplicative** (Vandermonde's identity for the coefficients). -/
theorem expansion_mul (hR : 0 < R) (hf : IsRestricted (R : ℝ) f) (hg : IsRestricted (R : ℝ) g)
    (hx : ‖x‖₊ ≤ R) : expansion x (f * g) = expansion x f * expansion x g := by
  ext n
  rw [coeff_mul, coeff_expansion]
  have hprod : ∀ p : ℕ × ℕ, coeff p.1 (expansion x f) * coeff p.2 (expansion x g) =
      ∑' m, ∑ q ∈ Finset.antidiagonal m,
        ((q.1.choose p.1 : L) * coeff q.1 f * x ^ (q.1 - p.1)) *
          ((q.2.choose p.2 : L) * coeff q.2 g * x ^ (q.2 - p.2)) := fun p => by
    rw [coeff_expansion, coeff_expansion,
      (summable_term hR hf hx p.1).tsum_mul_tsum_eq_tsum_sum_antidiagonal
        (summable_term hR hg hx p.2) (summable_term_mul_term hR hf hg hx p)]
  have hsum : ∀ p : ℕ × ℕ, Summable fun m => ∑ q ∈ Finset.antidiagonal m,
        ((q.1.choose p.1 : L) * coeff q.1 f * x ^ (q.1 - p.1)) *
          ((q.2.choose p.2 : L) * coeff q.2 g * x ^ (q.2 - p.2)) := fun p =>
    summable_sum_mul_antidiagonal_of_summable_mul
      (f := fun m => (m.choose p.1 : L) * coeff m f * x ^ (m - p.1))
      (g := fun m => (m.choose p.2 : L) * coeff m g * x ^ (m - p.2))
      (summable_term_mul_term hR hf hg hx p)
  rw [Finset.sum_congr rfl fun p _ => hprod p, ← Summable.tsum_finsetSum fun p _ => hsum p]
  refine tsum_congr fun m => ?_
  rw [coeff_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.mem_antidiagonal] at hq
  rw [← hq, Nat.add_choose_eq, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rcases lt_or_ge q.1 p.1 with h1 | h1
  · rw [Nat.choose_eq_zero_of_lt h1]
    push_cast
    ring
  rcases lt_or_ge q.2 p.2 with h2 | h2
  · rw [Nat.choose_eq_zero_of_lt h2]
    push_cast
    ring
  rw [show q.1 + q.2 - n = (q.1 - p.1) + (q.2 - p.2) by omega, pow_add]
  push_cast
  ring

/-- The terms `(m choose n) fₘ x^(m - n) zⁿ` of the double series of `f(x + z)` are summable. -/
theorem summable_double (hf : IsRestricted (R : ℝ) f) (hx : ‖x‖₊ ≤ R) {z : L}
    (hz : ‖z‖₊ ≤ R) :
    Summable fun p : ℕ × ℕ => (p.2.choose p.1 : L) * coeff p.2 f * x ^ (p.2 - p.1) * z ^ p.1 := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun p => ha.trans_le (norm_nonneg _),
    fun ε hε => ?_⟩
  lift ε to ℝ≥0 using hε.le
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_nnnorm hf).eventually
    (gt_mem_nhds (NNReal.coe_pos.1 hε)))
  refine (Set.Finite.subset (Set.toFinite (Finset.range N ×ˢ Finset.range N : Finset (ℕ × ℕ)))
    fun p hp => ?_)
  have hle : ‖(p.2.choose p.1 : L) * coeff p.2 f * x ^ (p.2 - p.1) * z ^ p.1‖₊ ≤
      ‖coeff p.2 f‖₊ * R ^ p.2 := by
    rw [nnnorm_mul, nnnorm_pow]
    exact (mul_le_mul' le_rfl (pow_le_pow_left' hz _)).trans (nnnorm_term_mul_le hx p.1 p.2)
  have hp' : ¬ ‖(p.2.choose p.1 : L) * coeff p.2 f * x ^ (p.2 - p.1) * z ^ p.1‖₊ < ε := hp
  have h2 : p.2 < N := by
    by_contra h2
    exact hp' (hle.trans_lt (hN _ (not_lt.1 h2)))
  have h1 : p.1 ≤ p.2 := by
    by_contra h1
    refine hp' ?_
    rw [Nat.choose_eq_zero_of_lt (not_le.1 h1), Nat.cast_zero, zero_mul, zero_mul, zero_mul,
      nnnorm_zero]
    exact NNReal.coe_pos.1 hε
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
  exact ⟨h1.trans_lt h2, h2⟩

/-- The expansion round `x` has the values of `f`: `∑ aₙ zⁿ = f(x + z)`. -/
theorem tsum_expansion (hf : IsRestricted (R : ℝ) f) (hx : ‖x‖₊ ≤ R) {z : L}
    (hz : ‖z‖₊ ≤ R) :
    ∑' n, coeff n (expansion x f) * z ^ n = ∑' m, coeff m f * (x + z) ^ m := by
  have h1 : ∀ n, coeff n (expansion x f) * z ^ n =
      ∑' m, (m.choose n : L) * coeff m f * x ^ (m - n) * z ^ n := fun n => by
    rw [coeff_expansion, tsum_mul_right]
  have h2 : ∀ m, coeff m f * (x + z) ^ m =
      ∑' n, (m.choose n : L) * coeff m f * x ^ (m - n) * z ^ n := fun m => by
    rw [tsum_eq_sum (s := Finset.range (m + 1)) fun n hn => by
      rw [Nat.choose_eq_zero_of_lt (by simpa using hn), Nat.cast_zero, zero_mul, zero_mul,
        zero_mul],
      add_comm x z, add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [tsum_congr h1, tsum_congr h2]
  exact Summable.tsum_comm
    (f := fun m n => (m.choose n : L) * coeff m f * x ^ (m - n) * z ^ n)
    (summable_double hf hx hz).prod_symm

/-- On the disc `D(x, r)` the values of `f` are at most the value at its Gauss point. -/
theorem nnnorm_eval_le_value (hR : 0 < R) (hf : IsRestricted (R : ℝ) f) (hx : ‖x‖₊ ≤ R)
    (hr : r ≤ R) {y : L} (hy : ‖y - x‖₊ ≤ r) : ‖∑' n, coeff n f * y ^ n‖₊ ≤ value x r f := by
  have h := tsum_expansion hf hx (hy.trans hr)
  rw [add_sub_cancel] at h
  rw [← h]
  refine IsUltrametricDist.nnnorm_tsum_le_of_forall_le fun n => ?_
  rw [nnnorm_mul, nnnorm_pow]
  exact (mul_le_mul' le_rfl (pow_le_pow_left' hy n)).trans
    (le_ciSup (bddAbove_nnnorm (isRestricted_of_le (isRestricted_expansion hR hf hx) hr)) n)

/-- If `|z|` is a little smaller than `r` then `|f(x + z)|` is a single term of the expansion: let
`|aₙ| rⁿ` be largest at `n = i`; if the terms before `i` stay below `|aᵢ| |z|ⁱ`, then
`|∑ aₙ zⁿ| = |aᵢ| |z|ⁱ`. -/
theorem nnnorm_tsum_eq {a : PowerSeries L} (ha : IsRestricted (r : ℝ) a) {i : ℕ} {z : L}
    (hi : ‖coeff i a‖₊ * r ^ i = ⨆ n, ‖coeff n a‖₊ * r ^ n) (hz : ‖z‖₊ < r)
    (hlt : ∀ j < i, ‖coeff j a‖₊ * r ^ j < ‖coeff i a * z ^ i‖₊)
    (h0 : 0 < ‖coeff i a * z ^ i‖₊) :
    ‖∑' n, coeff n a * z ^ n‖₊ = ‖coeff i a * z ^ i‖₊ := by
  have hr : 0 < r := zero_le.trans_lt hz
  have hsum : Summable fun n => coeff n a * z ^ n := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ((isRestricted_iff' _ _).1 ha)
    rw [norm_mul, norm_pow]
    gcongr
    exact hz.le
  set T := ‖coeff i a * z ^ i‖₊ with hT
  set B := max (T * (‖z‖₊ / r)) ((Finset.range i).sup fun j => ‖coeff j a‖₊ * r ^ j) with hB
  have hBT : B < T := by
    refine max_lt ?_ ((Finset.sup_lt_iff (by simpa using h0)).2 fun j hj =>
      hlt j (Finset.mem_range.1 hj))
    exact mul_lt_of_lt_one_right h0 ((div_lt_one hr).2 hz)
  have hrest : ∀ n, ‖if n = i then 0 else coeff n a * z ^ n‖₊ ≤ B := fun n => by
    split_ifs with hn
    · rw [nnnorm_zero]; exact zero_le
    rcases lt_or_gt_of_ne hn with hn | hn
    · refine le_max_of_le_right (le_trans ?_
        (Finset.le_sup (f := fun j => ‖coeff j a‖₊ * r ^ j) (Finset.mem_range.2 hn)))
      rw [nnnorm_mul, nnnorm_pow]
      exact mul_le_mul' le_rfl (pow_le_pow_left' hz.le n)
    · refine le_max_of_le_left ?_
      have h1 : ‖coeff n a‖₊ * r ^ n ≤ ‖coeff i a‖₊ * r ^ i := hi ▸ le_ciSup (bddAbove_nnnorm ha) n
      have h2 : (‖z‖₊ / r) ^ n ≤ (‖z‖₊ / r) ^ (i + 1) :=
        pow_le_pow_right_of_le_one' ((div_lt_one hr).2 hz).le hn
      have h3 : ∀ m, ‖coeff m a * z ^ m‖₊ = ‖coeff m a‖₊ * r ^ m * (‖z‖₊ / r) ^ m := fun m => by
        rw [nnnorm_mul, nnnorm_pow, div_pow, mul_assoc, mul_div_cancel₀ _ (pow_pos hr m).ne']
      rw [hT, h3, h3, mul_assoc (_ * _) (_ ^ i), ← pow_succ]
      exact mul_le_mul' h1 h2
  rw [hsum.tsum_eq_add_tsum_ite i]
  have hle := IsUltrametricDist.nnnorm_tsum_le_of_forall_le hrest
  have hne : ‖coeff i a * z ^ i‖₊ ≠ ‖∑' n, if n = i then 0 else coeff n a * z ^ n‖₊ :=
    (hle.trans_lt hBT).ne'
  rw [IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm hne]
  exact max_eq_left (hle.trans hBT.le)

/-- **The value at the Gauss point is the supremum over the disc** when `|Lˣ|` is dense (`hL`), as
it is for an algebraically closed `L` whose norm is not trivial. -/
theorem iSup_nnnorm_eval_eq_value (hL : ∀ a b : ℝ, 0 < a → a < b → ∃ z : L, a < ‖z‖ ∧ ‖z‖ < b)
    (hR : 0 < R) (hf : IsRestricted (R : ℝ) f) (hx : ‖x‖₊ ≤ R) (hr : r ≤ R) (hr0 : 0 < r) :
    ⨆ y : Metric.closedBall x (r : ℝ), ‖∑' n, coeff n f * (y : L) ^ n‖₊ = value x r f := by
  have hmem : ∀ y : Metric.closedBall x (r : ℝ), ‖(y : L) - x‖₊ ≤ r := fun y => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, ← dist_eq_norm]
    exact Metric.mem_closedBall.1 y.2
  have : Nonempty (Metric.closedBall x (r : ℝ)) := ⟨⟨x, Metric.mem_closedBall_self r.2⟩⟩
  have hle : ∀ y : Metric.closedBall x (r : ℝ), ‖∑' n, coeff n f * (y : L) ^ n‖₊ ≤ value x r f :=
    fun y => nnnorm_eval_le_value hR hf hx hr (hmem y)
  refine le_antisymm (ciSup_le hle) (le_of_forall_lt fun t ht => ?_)
  have ha := isRestricted_of_le (isRestricted_expansion hR hf hx) hr
  obtain ⟨i, hi, hi'⟩ := exists_first_eq_iSup ha (zero_le.trans_lt ht)
  set a := expansion x f
  set c := max t ((Finset.range i).sup fun j => ‖coeff j a‖₊ * r ^ j) with hc
  have hM : 0 < ⨆ n, ‖coeff n a‖₊ * r ^ n := zero_le.trans_lt ht
  have hcM : c < ‖coeff i a‖₊ * r ^ i := by
    rw [hi]
    exact max_lt ht ((Finset.sup_lt_iff (by simpa using hM)).2 fun j hj =>
      hi' j (Finset.mem_range.1 hj))
  have hcont : Continuous fun ρ : ℝ≥0 => ‖coeff i a‖₊ * ρ ^ i := by fun_prop
  obtain ⟨σ, hσ, hσ'⟩ := exists_Ioc_subset_of_mem_nhds
    (hcont.continuousAt.eventually (lt_mem_nhds hcM)) ⟨0, hr0⟩
  obtain ⟨z, hz1, hz2⟩ := hL (max σ (r / 2) : ℝ≥0) r
    (NNReal.coe_pos.2 (lt_max_of_lt_right (half_pos hr0)))
    (NNReal.coe_lt_coe.2 (max_lt hσ (NNReal.half_lt_self hr0.ne')))
  have hz1' : σ < ‖z‖₊ := (le_max_left _ _).trans_lt (NNReal.coe_lt_coe.1 hz1)
  have hz2' : ‖z‖₊ < r := hz2
  have hcz : c < ‖coeff i a * z ^ i‖₊ := by
    rw [nnnorm_mul, nnnorm_pow]
    exact hσ' ⟨hz1', hz2'.le⟩
  have hval := nnnorm_tsum_eq ha hi hz2' (fun j hj => ((Finset.le_sup
    (f := fun j => ‖coeff j a‖₊ * r ^ j) (Finset.mem_range.2 hj)).trans
      (le_max_right _ _)).trans_lt hcz) (zero_le.trans_lt hcz)
  rw [tsum_expansion hf hx (hz2'.le.trans hr)] at hval
  have hy : x + z ∈ Metric.closedBall x (r : ℝ) := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hz2.le
  have hsup := le_ciSup (f := fun y : Metric.closedBall x (r : ℝ) =>
    ‖∑' n, coeff n f * (y : L) ^ n‖₊) ⟨_, Set.forall_mem_range.2 hle⟩ ⟨x + z, hy⟩
  exact ((le_max_left _ _).trans_lt hcz).trans_le (hval ▸ hsup)

/-- The value at the Gauss point is multiplicative. -/
theorem value_mul (hR : 0 < R) (hf : IsRestricted (R : ℝ) f) (hg : IsRestricted (R : ℝ) g)
    (hx : ‖x‖₊ ≤ R) (hr : r ≤ R) : value x r (f * g) = value x r f * value x r g := by
  rw [value, expansion_mul hR hf hg hx]
  exact iSup_nnnorm_mul (isRestricted_of_le (isRestricted_expansion hR hf hx) hr)
    (isRestricted_of_le (isRestricted_expansion hR hg hx) hr)

/-- The value at the Gauss point is ultrametric. -/
theorem value_add_le (hR : 0 < R) (hf : IsRestricted (R : ℝ) f) (hg : IsRestricted (R : ℝ) g)
    (hx : ‖x‖₊ ≤ R) (hr : r ≤ R) : value x r (f + g) ≤ max (value x r f) (value x r g) := by
  rw [value, expansion_add hR hf hg hx]
  refine ciSup_le fun n => ?_
  rw [map_add]
  refine (mul_le_mul' (IsUltrametricDist.nnnorm_add_le_max _ _) le_rfl).trans ?_
  rw [max_mul_of_nonneg _ _ zero_le]
  exact max_le_max
    (le_ciSup (bddAbove_nnnorm (isRestricted_of_le (isRestricted_expansion hR hf hx) hr)) n)
    (le_ciSup (bddAbove_nnnorm (isRestricted_of_le (isRestricted_expansion hR hg hx) hr)) n)

omit [IsUltrametricDist L] [CompleteSpace L] in
/-- The value of a constant is its norm. -/
theorem value_C (c : L) : value x r (PowerSeries.C c) = ‖c‖₊ := by
  rw [value, expansion_C]
  refine le_antisymm (ciSup_le fun n => ?_) ?_
  · rw [coeff_C]
    split_ifs with hn
    · rw [hn, pow_zero, mul_one]
    · rw [nnnorm_zero, zero_mul]; exact zero_le
  · refine le_ciSup_of_le ⟨‖c‖₊, Set.forall_mem_range.2 fun n => ?_⟩ 0 (by simp)
    rw [coeff_C]
    split_ifs with hn
    · rw [hn, pow_zero, mul_one]
    · rw [nnnorm_zero, zero_mul]; exact zero_le

/-- The double series of the expansion round `x + y` of a series expanded round `x` converges. -/
theorem summable_expansion_expansion (hR : 0 < R) (hf : IsRestricted (R : ℝ) f) (hx : ‖x‖₊ ≤ R)
    {y : L} (hy : ‖y‖₊ ≤ R) (n : ℕ) : Summable fun p : ℕ × ℕ => (p.1.choose n : L) *
      ((p.2.choose p.1 : L) * coeff p.2 f * x ^ (p.2 - p.1)) * y ^ (p.1 - n) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun p => ha.trans_le (norm_nonneg _),
    fun ε hε => ?_⟩
  lift ε to ℝ≥0 using hε.le
  have hε' : 0 < ε := NNReal.coe_pos.1 hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_nnnorm hf).eventually
    (gt_mem_nhds (mul_pos hε' (pow_pos hR n))))
  refine (Set.Finite.subset (Set.toFinite (Finset.range N ×ˢ Finset.range N : Finset (ℕ × ℕ)))
    fun p hp => ?_)
  have hle : ‖(p.1.choose n : L) * ((p.2.choose p.1 : L) * coeff p.2 f * x ^ (p.2 - p.1)) *
      y ^ (p.1 - n)‖₊ * R ^ n ≤ ‖coeff p.2 f‖₊ * R ^ p.2 := by
    have h1 := nnnorm_term_mul_le (f := PowerSeries.monomial p.1
      ((p.2.choose p.1 : L) * coeff p.2 f * x ^ (p.2 - p.1))) hy n p.1
    rw [coeff_monomial_same] at h1
    exact h1.trans (nnnorm_term_mul_le hx p.1 p.2)
  have hp' : ¬ ‖(p.1.choose n : L) * ((p.2.choose p.1 : L) * coeff p.2 f * x ^ (p.2 - p.1)) *
      y ^ (p.1 - n)‖₊ < ε := hp
  have h2 : p.2 < N := by
    by_contra h2
    exact hp' (lt_of_mul_lt_mul_right (hle.trans_lt (hN _ (not_lt.1 h2))) zero_le)
  have h1 : p.1 ≤ p.2 := by
    by_contra h1
    refine hp' ?_
    rw [Nat.choose_eq_zero_of_lt (not_le.1 h1), Nat.cast_zero, zero_mul, zero_mul, mul_zero,
      zero_mul, nnnorm_zero]
    exact hε'
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
  exact ⟨h1.trans_lt h2, h2⟩

omit [IsUltrametricDist L] [CompleteSpace L] in
/-- The binomial identity behind `expansion_expansion`. -/
theorem choose_mul_pow_eq_sum (c y : L) (n k : ℕ) : (k.choose n : L) * c * (x + y) ^ (k - n) =
    ∑ m ∈ Finset.range (k + 1),
      (m.choose n : L) * ((k.choose m : L) * c * x ^ (k - m)) * y ^ (m - n) := by
  rcases lt_or_ge k n with hk | hk
  · rw [Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, zero_mul, zero_mul]
    refine (Finset.sum_eq_zero fun m hm => ?_).symm
    rw [Nat.choose_eq_zero_of_lt ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)).trans_lt hk),
      Nat.cast_zero, zero_mul, zero_mul]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h0 : ∑ m ∈ Finset.range n, (m.choose n : L) *
        (((n + d).choose m : L) * c * x ^ (n + d - m)) * y ^ (m - n) = 0 :=
      Finset.sum_eq_zero fun m hm => by
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hm), Nat.cast_zero, zero_mul, zero_mul]
    rw [add_assoc n d 1, Finset.sum_range_add _ n (d + 1), h0, zero_add, Nat.add_sub_cancel_left,
      add_comm x y, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hc := Nat.choose_mul (n := n + d) (k := n + m) (s := n) (by omega)
    rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at hc
    have hc' : ((n + d).choose (n + m) : L) * ((n + m).choose n : L) =
        ((n + d).choose n : L) * (d.choose m : L) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, hc]
    rw [Nat.add_sub_cancel_left, Nat.add_sub_add_left]
    linear_combination (-(c * x ^ (d - m) * y ^ m)) * hc'

/-- Expanding round `x` and then round `y` is expanding round `x + y`. -/
theorem expansion_expansion (hR : 0 < R) (hf : IsRestricted (R : ℝ) f) (hx : ‖x‖₊ ≤ R) {y : L}
    (hy : ‖y‖₊ ≤ R) : expansion y (expansion x f) = expansion (x + y) f := by
  ext n
  rw [coeff_expansion, coeff_expansion]
  have h1 : ∀ m, (m.choose n : L) * coeff m (expansion x f) * y ^ (m - n) =
      ∑' k, (m.choose n : L) * ((k.choose m : L) * coeff k f * x ^ (k - m)) * y ^ (m - n) :=
    fun m => by rw [coeff_expansion, tsum_mul_right, tsum_mul_left]
  have h2 : ∀ k, (k.choose n : L) * coeff k f * (x + y) ^ (k - n) =
      ∑' m, (m.choose n : L) * ((k.choose m : L) * coeff k f * x ^ (k - m)) * y ^ (m - n) :=
    fun k => by
    rw [choose_mul_pow_eq_sum, tsum_eq_sum]
    intro m hm
    rw [Nat.choose_eq_zero_of_lt (n := k) (k := m) (by simpa using hm), Nat.cast_zero, zero_mul,
      zero_mul, mul_zero, zero_mul]
  rw [tsum_congr h1, tsum_congr h2]
  exact Summable.tsum_comm (f := fun k m =>
    (m.choose n : L) * ((k.choose m : L) * coeff k f * x ^ (k - m)) * y ^ (m - n))
    (summable_expansion_expansion hR hf hx hy n).prod_symm

/-- The value at the Gauss point depends on the disc and not on its centre. -/
theorem value_congr (hR : 0 < R) (hf : IsRestricted (R : ℝ) f) (hx : ‖x‖₊ ≤ R) {y : L}
    (hy : ‖y‖₊ ≤ R) (hr : r ≤ R) (hr0 : 0 < r) (hxy : ‖x - y‖₊ ≤ r) :
    value x r f = value y r f := by
  have key : ∀ x y : L, ‖x‖₊ ≤ R → ‖y - x‖₊ ≤ r → value y r f ≤ value x r f :=
    fun x y hx hxy => by
    have h := expansion_expansion hR hf hx (y := y - x) (hxy.trans hr)
    rw [add_sub_cancel] at h
    refine ciSup_le fun n => ?_
    rw [← h]
    exact nnnorm_coeff_expansion_mul_le hr0 hxy n fun m _ =>
      le_ciSup (bddAbove_nnnorm (isRestricted_of_le (isRestricted_expansion hR hf hx) hr)) m
  refine le_antisymm (key y x hy hxy) (key x y hx ?_)
  rwa [← nnnorm_neg, neg_sub]

end Expansion

end ComplementaryLemmas.GaussNorm
