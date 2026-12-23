import Canon.Combinatorics.Additive.GowersNorm.Pseudorandom
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

open Finset Filter Asymptotics
open scoped BigOperators ENNReal Topology

noncomputable section

namespace GowersNormPseudorandomSanity

variable {G : Type*}

/-- `N → ∞` in `ℝ` along `atTop` on `ℕ+`. -/
theorem tendsto_pnat_cast : Tendsto (fun N : ℕ+ => ((N : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop

/-- A function eventually at least `N` is not `O(1)` along `atTop`. -/
theorem not_isBigO_one_of_ge {f : ℕ+ → ℝ} (hf : ∀ᶠ (N : ℕ+) in atTop, ((N : ℕ) : ℝ) ≤ f N) :
    ¬ f =O[atTop] (fun _ => (1 : ℝ)) := by
  intro h
  obtain ⟨c, hc⟩ := h.bound
  obtain ⟨N, h1, h2, h3⟩ := (hc.and (hf.and (tendsto_pnat_cast.eventually_gt_atTop c))).exists
  simp only [norm_one, mul_one, Real.norm_eq_abs] at h1
  linarith [le_abs_self (f N)]

/-- The constant measure `ν_const ≡ 1`. -/
def nuConst : ∀ N : ℕ+, ZMod N → ℝ := fun _ _ => 1

/-- The point mass `N · 1_{0}` on `ℤ_N`. -/
def pointMass : ∀ N : ℕ+, ZMod N → ℝ := fun N x => if x = 0 then ((N : ℕ) : ℝ) else 0

/-- The signed function `2N · 1_{0} − 1` on `ℤ_N`. -/
def signedMass : ∀ N : ℕ+, ZMod N → ℝ :=
  fun N x => (if x = 0 then 2 * ((N : ℕ) : ℝ) else 0) - 1

/-- The function `±1` on `ℤ/2ℤ`: `1` at `0` and `−1` at `1`. -/
def signZModTwo : ZMod 2 → ℝ := fun x => if x = 0 then 1 else -1

theorem expect_pointMass (N : ℕ+) : 𝔼 x : ZMod N, pointMass N x = 1 := by
  have hN : (0 : ℝ) < ((N : ℕ) : ℝ) := Nat.cast_pos.mpr N.pos
  rw [Fintype.expect_eq_sum_div_card]
  simp only [pointMass, Finset.sum_ite_eq', mem_univ, if_true, ZMod.card]
  exact div_self hN.ne'

theorem expect_signedMass (N : ℕ+) : 𝔼 x : ZMod N, signedMass N x = 1 := by
  have hN : (0 : ℝ) < ((N : ℕ) : ℝ) := Nat.cast_pos.mpr N.pos
  simp only [signedMass]
  rw [Finset.expect_sub_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card]
  simp only [Finset.sum_ite_eq', mem_univ, if_true, ZMod.card]
  rw [mul_div_assoc, div_self hN.ne']
  norm_num

/-- `ν_const ≡ 1` is a measure, with `E(ν_const) = 1` exactly.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §2, unnumbered
(equation 2.4).
Catalogue: nt-def-measure-on-z-n. -/
theorem isZModMeasure_nuConst (l : Filter ℕ+) :
    IsZModMeasure l nuConst ∧ ∀ N : ℕ+, 𝔼 x : ZMod N, nuConst N x = 1 := by
  have hE : ∀ N : ℕ+, 𝔼 x : ZMod N, nuConst N x = 1 := fun N => Fintype.expect_const _
  unfold IsZModMeasure
  refine ⟨⟨fun _ _ => zero_le_one, ?_⟩, hE⟩
  simp only [hE, sub_self]
  exact isLittleO_zero _ _

/-- Characterisation of `nt-def-measure-on-z-n`: the mean is `1` only asymptotically. The family
`1 + 1/N` is a measure along `atTop`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §2, unnumbered
(equation 2.4).
Catalogue: nt-def-measure-on-z-n. -/
theorem isZModMeasure_one_add_inv :
    IsZModMeasure atTop (fun N _ => 1 + 1 / ((N : ℕ) : ℝ)) := by
  unfold IsZModMeasure
  refine ⟨fun N x => by positivity, ?_⟩
  simp only [Fintype.expect_const, add_sub_cancel_left]
  rw [isLittleO_one_iff]
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_pnat_cast

/-- Characterisation of `nt-def-measure-on-z-n` (the source's remark that a measure may
concentrate on a small set): the point mass `N · 1_{0}` is a measure.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §2, unnumbered
(equation 2.4).
Catalogue: nt-def-measure-on-z-n. -/
theorem isZModMeasure_pointMass (l : Filter ℕ+) : IsZModMeasure l pointMass := by
  unfold IsZModMeasure
  refine ⟨fun N x => ?_, ?_⟩
  · unfold pointMass
    split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl
  · simp only [expect_pointMass, sub_self]
    exact isLittleO_zero _ _

/-- Non-instance for `nt-def-measure-on-z-n`: `2N · 1_{0} − 1` has mean exactly `1`, but is not a
measure along any filter, because it takes negative values (`ν : ℤ_N → ℝ⁺`).
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §2, unnumbered
(equation 2.4).
Catalogue: nt-def-measure-on-z-n. -/
theorem not_isZModMeasure_signedMass (l : Filter ℕ+) :
    (∀ N : ℕ+, 𝔼 x : ZMod N, signedMass N x = 1) ∧ ¬ IsZModMeasure l signedMass := by
  refine ⟨expect_signedMass, ?_⟩
  unfold IsZModMeasure
  rintro ⟨h, -⟩
  have h10 : (1 : ZMod ((2 : ℕ+) : ℕ)) ≠ 0 := by decide
  have := h 2 1
  simp only [signedMass, h10, if_false] at this
  norm_num at this

/-- Characterisation of `nt-def-linear-forms-condition`: `ν_const ≡ 1` satisfies the
`(m₀, t₀, L₀)`-linear forms condition for all parameters, along every filter.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, Definition 3.1.
Catalogue: nt-def-linear-forms-condition. -/
theorem linearFormsCondition_nuConst (l : Filter ℕ+) (m₀ t₀ L₀ : ℕ) :
    LinearFormsCondition l m₀ t₀ L₀ nuConst := by
  unfold LinearFormsCondition
  refine ⟨fun _ => 0, isLittleO_zero _ _, ?_⟩
  intro N m t _ _ L _ _ _ b
  simp [nuConst]

/-- The case `m = t = 1`, `L = 1`, `b = 0` is the
measure condition `E(ν) = 1 + o(1)`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, Definition 3.1.
Catalogue: nt-def-linear-forms-condition. -/
theorem LinearFormsCondition.isLittleO_expect_sub_one {l : Filter ℕ+} {m₀ t₀ L₀ : ℕ}
    {ν : ∀ N : ℕ+, ZMod N → ℝ} (hm : 1 ≤ m₀) (ht : 1 ≤ t₀) (hL : 1 ≤ L₀)
    (h : LinearFormsCondition l m₀ t₀ L₀ ν) :
    (fun N : ℕ+ => 𝔼 x : ZMod N, ν N x - 1) =o[l] (fun _ => (1 : ℝ)) := by
  unfold LinearFormsCondition at h
  obtain ⟨e, he, hb⟩ := h
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (Eventually.of_forall fun N => ?_)) he
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
  refine le_trans (le_of_eq ?_)
    ((hb N 1 1 hm ht (fun _ _ => 1) ?_ ?_ ?_ 0).trans (le_abs_self _))
  · congr 2
    rw [eq_comm]
    exact Fintype.expect_equiv (Equiv.funUnique (Fin 1) (ZMod N)) _ _ fun x => by simp
  · intro _ _
    rw [Rat.num_one, Rat.den_one, abs_one]
    exact ⟨by exact_mod_cast hL, hL⟩
  · intro _ h
    simpa using congrFun h 0
  · intro i i' hii
    exact absurd (Subsingleton.elim i i') hii

/-- The coefficients of the forms `x, x + h₁, x + h₂, x + h₁ + h₂` in `(x, h₁, h₂)`. -/
def boxForms : Fin 4 → Fin 3 → ℚ := ![![1, 0, 0], ![1, 1, 0], ![1, 0, 1], ![1, 1, 1]]

/-- Test for `nt-def-linear-forms-condition` (the source's example (3.2)): the
`(4, 3, 1)`-linear forms condition gives
`E(ν(x) ν(x + h₁) ν(x + h₂) ν(x + h₁ + h₂) | x, h₁, h₂ ∈ ℤ_N) = 1 + o(1)`. The four forms are
pairwise non-proportional but not linearly independent.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, Definition 3.1.
Catalogue: nt-def-linear-forms-condition. -/
theorem LinearFormsCondition.isLittleO_box {l : Filter ℕ+} {m₀ t₀ L₀ : ℕ}
    {ν : ∀ N : ℕ+, ZMod N → ℝ} (hm : 4 ≤ m₀) (ht : 3 ≤ t₀) (hL : 1 ≤ L₀)
    (h : LinearFormsCondition l m₀ t₀ L₀ ν) :
    (fun N : ℕ+ => 𝔼 x : Fin 3 → ZMod N,
      ν N (x 0) * ν N (x 0 + x 1) * ν N (x 0 + x 2) * ν N (x 0 + x 1 + x 2) - 1)
      =o[l] (fun _ => (1 : ℝ)) := by
  unfold LinearFormsCondition at h
  obtain ⟨e, he, hb⟩ := h
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (Eventually.of_forall fun N => ?_)) he
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
  refine le_trans (le_of_eq ?_) ((hb N 4 3 hm ht boxForms ?_ ?_ ?_ 0).trans (le_abs_self _))
  · congr 2
    refine Finset.expect_congr rfl fun x _ => ?_
    simp [boxForms, Fin.prod_univ_four, Fin.sum_univ_three]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [boxForms, hL]
  · intro i hi
    have h0 := congrFun hi 0
    fin_cases i <;> simp [boxForms] at h0
  · intro i i' hii c hc
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    have h2 := congrFun hc 2
    fin_cases i <;> fin_cases i' <;> simp [boxForms] at hii h0 h1 h2 <;> linarith

/-- Characterisation of `nt-def-correlation-condition`: `ν_const ≡ 1` satisfies the
`m₀`-correlation condition for every `m₀`, with `τ ≡ 1`. For `m ≥ 2`, `E(1) = 1` is at most the
number of pairs `i < j`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, Definition 3.2.
Catalogue: nt-def-correlation-condition. -/
theorem correlationCondition_nuConst (l : Filter ℕ+) (m₀ : ℕ) :
    CorrelationCondition l m₀ nuConst := by
  unfold CorrelationCondition
  intro m hm _
  refine ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun q _ => ?_,
    Eventually.of_forall fun N h => ?_⟩
  · simp only [Real.one_rpow, Fintype.expect_const]
    exact isBigO_refl _ _
  · have hmem : ((⟨0, by omega⟩, ⟨1, by omega⟩) : Fin m × Fin m) ∈
        univ.filter (fun ij : Fin m × Fin m => ij.1 < ij.2) := by
      simp [Fin.mk_lt_mk]
    simp only [nuConst, prod_const_one, Fintype.expect_const, sum_const, nsmul_eq_mul, mul_one]
    exact Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨_, hmem⟩)

/-- Non-instance for `nt-def-correlation-condition`: the point mass `N · 1_{0}` (a measure) fails
the `m₀`-correlation condition along `atTop` for every `m₀ ≥ 2`. With `h₁ = h₂ = 0` the weight
needs `τ(0) ≥ N`, so `E(τ²) ≥ N` is unbounded. Its first moment `E(τ)` can stay bounded, so the
condition needs the moments with `q > 1`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, Definition 3.2.
Catalogue: nt-def-correlation-condition. -/
theorem not_correlationCondition_pointMass {m₀ : ℕ} (hm : 2 ≤ m₀) :
    ¬ CorrelationCondition atTop m₀ pointMass := by
  unfold CorrelationCondition
  intro h
  obtain ⟨τ, hτ, hmom, hcor⟩ := h 2 one_lt_two hm
  refine not_isBigO_one_of_ge ?_ (hmom 2 one_le_two)
  filter_upwards [hcor] with N hN
  have hN0 : (0 : ℝ) < ((N : ℕ) : ℝ) := Nat.cast_pos.mpr N.pos
  have hp : ∀ x : ZMod N, ∏ i : Fin 2, pointMass N (x + (0 : Fin 2 → ZMod N) i) =
      if x = 0 then ((N : ℕ) : ℝ) ^ 2 else 0 := by
    intro x
    rw [Fin.prod_univ_two]
    by_cases hx : x = 0 <;> simp [pointMass, hx, sq]
  have hL : 𝔼 x : ZMod N, ∏ i : Fin 2, pointMass N (x + (0 : Fin 2 → ZMod N) i) = (N : ℕ) := by
    simp only [hp]
    rw [Fintype.expect_eq_sum_div_card]
    simp only [Finset.sum_ite_eq', mem_univ, if_true, ZMod.card]
    rw [sq, mul_div_assoc, div_self hN0.ne', mul_one]
  have hc : (univ.filter (fun ij : Fin 2 × Fin 2 => ij.1 < ij.2)).card = 1 := by decide
  have hR : ∑ ij ∈ univ.filter (fun ij : Fin 2 × Fin 2 => ij.1 < ij.2),
      τ N ((0 : Fin 2 → ZMod N) ij.1 - (0 : Fin 2 → ZMod N) ij.2) = τ N 0 := by
    simp only [Pi.zero_apply, sub_self, sum_const, hc, one_smul]
  have h1 : ((N : ℕ) : ℝ) ≤ τ N 0 := by
    have := hN 0
    rwa [hL, hR] at this
  have hτ2 : τ N 0 ^ (2 : ℝ) ≤ ∑ x, τ N x ^ (2 : ℝ) :=
    Finset.single_le_sum (f := fun x => τ N x ^ (2 : ℝ))
      (fun x _ => Real.rpow_nonneg (hτ N x) _) (mem_univ 0)
  rw [Real.rpow_two] at hτ2
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, le_div_iff₀ hN0]
  have h2 : ((N : ℕ) : ℝ) * (N : ℕ) ≤ τ N 0 ^ 2 := by nlinarith
  linarith

/-- `ν_const ≡ 1` is `k`-pseudorandom for every `k`,
along every filter.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, Definition 3.3.
Catalogue: nt-def-k-pseudorandom-measure. -/
theorem isPseudorandomMeasure_nuConst (l : Filter ℕ+) (k : ℕ) :
    IsPseudorandomMeasure l k nuConst :=
  ⟨(isZModMeasure_nuConst l).1, linearFormsCondition_nuConst l _ _ _,
    correlationCondition_nuConst l _⟩

/-- Degenerate case of `nt-def-k-pseudorandom-measure`, decided by natural-number subtraction:
for `k = 1` the linear forms condition (`t₀ = 0`) and the correlation condition (`m₀ = 1`) are
vacuous, so the `1`-pseudorandom measures are exactly the measures.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, Definition 3.3.
Catalogue: nt-def-k-pseudorandom-measure. -/
theorem isPseudorandomMeasure_one_iff (l : Filter ℕ+) (ν : ∀ N : ℕ+, ZMod N → ℝ) :
    IsPseudorandomMeasure l 1 ν ↔ IsZModMeasure l ν := by
  unfold IsPseudorandomMeasure
  refine ⟨fun h => h.1, fun h => ⟨h, ?_, ?_⟩⟩
  · unfold LinearFormsCondition
    refine ⟨fun _ => 0, isLittleO_zero _ _, ?_⟩
    intro N m t _ ht L _ hL0 _ b
    have ht0 : t = 0 := by omega
    subst ht0
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · simp
    · exact absurd (Subsingleton.elim _ _) (hL0 ⟨0, hm'⟩)
  · unfold CorrelationCondition
    intro m h1 h2
    norm_num at h2
    omega

/-- Non-instance for `nt-def-k-pseudorandom-measure`: the zero family is not `k`-pseudorandom
for any `k`, along any non-trivial filter. It is not a measure, since its mean is `0`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, Definition 3.3.
Catalogue: nt-def-k-pseudorandom-measure. -/
theorem not_isPseudorandomMeasure_zero (l : Filter ℕ+) [l.NeBot] (k : ℕ) :
    ¬ IsPseudorandomMeasure l k (fun _ _ => 0) := by
  unfold IsPseudorandomMeasure IsZModMeasure
  rintro ⟨⟨-, h⟩, -⟩
  rw [isLittleO_one_iff] at h
  simp only [Fintype.expect_const, zero_sub] at h
  exact absurd (tendsto_nhds_unique h tendsto_const_nhds) (by norm_num)

/-- Non-instance for `nt-def-k-pseudorandom-measure`: the point mass `N · 1_{0}` is a measure and
is `1`-pseudorandom, but it is not `k`-pseudorandom along `atTop` for any `k ≥ 2`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, Definition 3.3.
Catalogue: nt-def-k-pseudorandom-measure. -/
theorem not_isPseudorandomMeasure_pointMass {k : ℕ} (hk : 2 ≤ k) :
    IsPseudorandomMeasure atTop 1 pointMass ∧ ¬ IsPseudorandomMeasure atTop k pointMass := by
  refine ⟨(isPseudorandomMeasure_one_iff _ _).2 (isZModMeasure_pointMass _), ?_⟩
  unfold IsPseudorandomMeasure
  rintro ⟨-, -, h⟩
  refine not_correlationCondition_pointMass ?_ h
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right two_pos (by omega)

/-- `{0,1}^1` has the two elements `0` and `1`. -/
theorem univ_fin_one_fin_two : (univ : Finset (Fin 1 → Fin 2)) = {0, 1} := by
  ext ω
  have hω : ω = fun _ => ω 0 := funext fun i => by rw [Subsingleton.elim i 0]
  simp only [mem_univ, mem_insert, mem_singleton, true_iff]
  rw [hω]
  generalize ω 0 = a
  fin_cases a
  exacts [Or.inl rfl, Or.inr rfl]

/-- `0 ≠ 1` in `{0,1}^1`. -/
theorem zero_ne_one_fin_one_fin_two : (0 : Fin 1 → Fin 2) ≠ 1 := fun h => by
  simpa using congrFun h 0

/-- In dimension `1` the Gowers inner product is `E(f_0) E(f_1)`. -/
theorem gowersInner_one [AddCommGroup G] [Fintype G] (f : (Fin 1 → Fin 2) → G → ℝ) :
    gowersInner 1 f = (𝔼 x, f 0 x) * 𝔼 y, f 1 y := by
  have hprod : ∀ (x : G) (h : Fin 1 → G),
      ∏ ω, f ω (gowersCube x h ω) = f 0 x * f 1 (x + h 0) := by
    intro x h
    rw [univ_fin_one_fin_two, Finset.prod_pair zero_ne_one_fin_one_fin_two]
    simp [gowersCube]
  simp only [gowersInner, hprod]
  rw [Finset.expect_mul]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [← Finset.mul_expect]
  congr 1
  exact Fintype.expect_equiv ((Equiv.funUnique (Fin 1) G).trans (Equiv.addLeft x)) _ _
    fun h => by simp

/-- `‖f‖_{U^1} = |E(f)|`. -/
theorem gowersNorm_one [AddCommGroup G] [Fintype G] (f : G → ℝ) :
    gowersNorm 1 f = |𝔼 x, f x| := by
  have h2 : ((2 ^ 1 : ℕ) : ℝ)⁻¹ = ((2 : ℕ) : ℝ)⁻¹ := by norm_num
  rw [gowersNorm, gowersInner_one, h2]
  rw [← sq, ← sq_abs, Real.pow_rpow_inv_natCast (abs_nonneg _) two_ne_zero]

/-- `‖1‖_{(U^1)^*} = 1`. -/
theorem gowersDualNorm_one_const [AddCommGroup G] [Fintype G] :
    gowersDualNorm 1 (fun _ : G => (1 : ℝ)) = 1 := by
  have hinner : ∀ f : G → ℝ, ⟪f, fun _ => (1 : ℝ)⟫ₙ_[ℝ] = 𝔼 x, f x := by
    intro f
    simp [RCLike.wInner_cWeight_eq_expect]
  have hone : gowersNorm 1 (fun _ : G => (1 : ℝ)) ≤ 1 := by
    rw [gowersNorm_one, Fintype.expect_const, abs_one]
  unfold gowersDualNorm
  apply IsGreatest.csSup_eq
  refine ⟨⟨fun _ => 1, hone, ?_⟩, ?_⟩
  · simp only [hinner, Fintype.expect_const, abs_one]
  · rintro _ ⟨f, hf, rfl⟩
    simp only [Set.mem_ofPred_eq, gowersNorm_one] at hf
    simpa only [hinner] using hf

/-- In dimension `1`, `DF(x) = E(F)` for every `x`. -/
theorem gowersDualFunction_one [AddCommGroup G] [Fintype G] (F : G → ℝ) (x : G) :
    gowersDualFunction 1 F x = 𝔼 y, F y := by
  have he : (univ : Finset (Fin 1 → Fin 2)).erase 0 = {1} := by
    rw [univ_fin_one_fin_two, Finset.erase_insert (by simpa using zero_ne_one_fin_one_fin_two)]
  simp only [gowersDualFunction, he, prod_singleton]
  exact Fintype.expect_equiv ((Equiv.funUnique (Fin 1) G).trans (Equiv.addLeft x)) _ _
    fun h => by simp [gowersCube]

section DimTwo

variable [AddCommGroup G] [Fintype G]

omit [Fintype G] in
/-- The four vertices of a `2`-cube. -/
theorem prod_gowersCube_two (f : G → ℝ) (x : G) (h : Fin 2 → G) :
    ∏ ω, f (gowersCube x h ω) = f x * f (x + h 0) * (f (x + h 1) * f (x + h 1 + h 0)) := by
  rw [← Fintype.prod_equiv (finTwoArrowEquiv (Fin 2)).symm (fun p => f (gowersCube x h
    ((finTwoArrowEquiv (Fin 2)).symm p))) _ (fun _ => rfl)]
  rw [Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
  simp [gowersCube, Fin.sum_univ_two, finTwoArrowEquiv, add_comm, add_left_comm, mul_comm,
    mul_left_comm, mul_assoc]

/-- `‖f‖_{U^2}^4 = E_a (E_x f(x) f(x + a))²`. -/
theorem gowersInner_two (f : G → ℝ) :
    gowersInner 2 (fun _ => f) = 𝔼 a, (𝔼 x, f x * f (x + a)) ^ 2 := by
  have hsq : ∀ a : G, (𝔼 x, f x * f (x + a)) ^ 2 =
      𝔼 x, 𝔼 b, f x * f (x + a) * (f (x + b) * f (x + b + a)) := by
    intro a
    rw [sq, Finset.expect_mul_expect]
    refine Finset.expect_congr rfl fun x _ => ?_
    exact Fintype.expect_equiv (Equiv.subRight x) _ _ fun b => by simp
  simp only [gowersInner, prod_gowersCube_two, hsq]
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [← Fintype.expect_equiv (finTwoArrowEquiv G).symm
    (fun p : G × G => f x * f (x + p.1) * (f (x + p.2) * f (x + p.2 + p.1))) _ (fun _ => rfl)]
  rw [← Finset.univ_product_univ, Finset.expect_product' univ univ
    (fun a b => f x * f (x + a) * (f (x + b) * f (x + b + a)))]

/-- `|E(f)| ≤ ‖f‖_{U^2}` (Cauchy–Schwarz in `a`). -/
theorem abs_expect_le_gowersNorm_two [Nonempty G] (f : G → ℝ) :
    |𝔼 x, f x| ≤ gowersNorm 2 f := by
  have hmean : 𝔼 a, 𝔼 x, f x * f (x + a) = (𝔼 x, f x) ^ 2 := by
    rw [Finset.expect_comm, sq, Finset.expect_mul]
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [← Finset.mul_expect]
    congr 1
    exact Fintype.expect_equiv (Equiv.addLeft x) _ _ fun a => rfl
  have hcs := Finset.expect_mul_sq_le_sq_mul_sq univ (fun a => 𝔼 x, f x * f (x + a))
    (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Fintype.expect_const, hmean] at hcs
  rw [← gowersInner_two] at hcs
  have h4 : ((2 ^ 2 : ℕ) : ℝ)⁻¹ = ((4 : ℕ) : ℝ)⁻¹ := by norm_num
  rw [gowersNorm, h4]
  have habs : |𝔼 x, f x| = (|𝔼 x, f x| ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ :=
    (Real.pow_rpow_inv_natCast (abs_nonneg _) (by norm_num)).symm
  rw [habs]
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  calc |𝔼 x, f x| ^ 4 = ((𝔼 x, f x) ^ 2) ^ 2 := by
        rw [← pow_mul, pow_abs, abs_of_nonneg]; positivity
    _ ≤ _ := hcs

/-- `‖1‖_{U^2} = 1`. -/
theorem gowersNorm_two_const_one : gowersNorm 2 (fun _ : G => (1 : ℝ)) = 1 := by
  simp [gowersNorm, gowersInner]

/-- `‖1‖_{(U^2)^*} = 1`. -/
theorem gowersDualNorm_two_const [Nonempty G] :
    gowersDualNorm 2 (fun _ : G => (1 : ℝ)) = 1 := by
  have hinner : ∀ f : G → ℝ, ⟪f, fun _ => (1 : ℝ)⟫ₙ_[ℝ] = 𝔼 x, f x := by
    intro f
    simp [RCLike.wInner_cWeight_eq_expect]
  unfold gowersDualNorm
  apply IsGreatest.csSup_eq
  refine ⟨⟨fun _ => 1, gowersNorm_two_const_one.le, ?_⟩, ?_⟩
  · simp only [hinner, Fintype.expect_const, abs_one]
  · rintro _ ⟨f, hf, rfl⟩
    simp only [Set.mem_ofPred_eq] at hf
    simpa only [hinner] using (abs_expect_le_gowersNorm_two f).trans hf

omit [AddCommGroup G] in
/-- The normalised inner product as an average. -/
theorem wInner_eq_expect (f g : G → ℝ) : ⟪f, g⟫ₙ_[ℝ] = 𝔼 x, f x * g x := by
  simp [RCLike.wInner_cWeight_eq_expect, mul_comm]

/-- The `U^2` inner product of `f` with itself is non-negative. -/
theorem gowersInner_two_nonneg (f : G → ℝ) : 0 ≤ gowersInner 2 (fun _ => f) := by
  rw [gowersInner_two]
  exact Finset.expect_nonneg fun _ _ => sq_nonneg _

/-- `‖t f‖_{U^2}^4 = t^4 ‖f‖_{U^2}^4`. -/
theorem gowersInner_two_mul (t : ℝ) (f : G → ℝ) :
    gowersInner 2 (fun _ x => t * f x) = t ^ 4 * gowersInner 2 (fun _ => f) := by
  simp only [gowersInner_two]
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun a _ => ?_
  have : ∀ x, t * f x * (t * f (x + a)) = t ^ 2 * (f x * f (x + a)) := fun x => by ring
  simp only [this, ← Finset.mul_expect]
  ring

/-- `‖f‖_{U^2} ≤ 1` bounds `|⟨f, g⟩|` for `|g| ≤ 1`, by `|G|`. -/
theorem abs_wInner_le_card [Nonempty G] {g : G → ℝ} (hg : ∀ x, |g x| ≤ 1) {f : G → ℝ}
    (hf : gowersNorm 2 f ≤ 1) : |⟪f, g⟫ₙ_[ℝ]| ≤ Fintype.card G := by
  have hn : (1 : ℝ) ≤ Fintype.card G := Nat.one_le_cast.mpr Fintype.card_pos
  have hI0 := gowersInner_two_nonneg f
  have hI : gowersInner 2 (fun _ => f) ≤ 1 := by
    by_contra hlt
    have h4 : ((2 ^ 2 : ℕ) : ℝ)⁻¹ = 4⁻¹ := by norm_num
    rw [gowersNorm, h4] at hf
    exact absurd hf (not_le.mpr (Real.one_lt_rpow (not_le.mp hlt) (by norm_num)))
  have h0 : (𝔼 x, f x * f (x + 0)) ^ 2 ≤ Fintype.card G * gowersInner 2 (fun _ => f) := by
    rw [gowersInner_two,
      Fintype.expect_eq_sum_div_card (fun a => (𝔼 x, f x * f (x + a)) ^ 2),
      mul_div_cancel₀ _ (by positivity)]
    exact Finset.single_le_sum (f := fun a => (𝔼 x, f x * f (x + a)) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ 0)
  simp only [add_zero] at h0
  have hg2 : 𝔼 x, g x ^ 2 ≤ 1 := by
    refine (Finset.expect_le_expect fun x _ => ?_).trans (Fintype.expect_const (1 : ℝ)).le
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hg x)
  have hf2 : 0 ≤ 𝔼 x, f x ^ 2 := Finset.expect_nonneg fun _ _ => sq_nonneg _
  have hcs := Finset.expect_mul_sq_le_sq_mul_sq univ f g
  have hsq : ∀ x, f x * f x = f x ^ 2 := fun x => (sq (f x)).symm
  simp only [hsq] at h0
  rw [wInner_eq_expect]
  have h1 : (𝔼 x, f x * g x) ^ 2 ≤ 𝔼 x, f x ^ 2 :=
    hcs.trans (mul_le_of_le_one_right hf2 hg2)
  have h2 : |𝔼 x, f x * g x| ^ 4 ≤ (Fintype.card G : ℝ) ^ 4 := by
    calc |𝔼 x, f x * g x| ^ 4 = ((𝔼 x, f x * g x) ^ 2) ^ 2 := by
          rw [← pow_mul, pow_abs, abs_of_nonneg (by positivity)]
      _ ≤ (𝔼 x, f x ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ ≤ Fintype.card G * 1 := h0.trans (mul_le_mul_of_nonneg_left hI (by positivity))
      _ = (Fintype.card G : ℝ) ^ 1 := by ring
      _ ≤ _ := pow_le_pow_right₀ hn (by norm_num)
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by norm_num)).mp h2

/-- A test function in the `U^2` unit ball bounds the dual norm of `|g| ≤ 1`. -/
theorem abs_wInner_le_gowersDualNorm_two [Nonempty G] {g : G → ℝ} (hg : ∀ x, |g x| ≤ 1)
    {f : G → ℝ} (hf : gowersNorm 2 f ≤ 1) : |⟪f, g⟫ₙ_[ℝ]| ≤ gowersDualNorm 2 g := by
  refine le_csSup ⟨Fintype.card G, ?_⟩ ⟨f, hf, rfl⟩
  rintro _ ⟨f', hf', rfl⟩
  exact abs_wInner_le_card hg hf'

end DimTwo

section Legendre

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `Σ_x χ(x) χ(x + a) = −1` for the quadratic character and `a ≠ 0`. -/
theorem sum_quadraticChar_mul_add (hF : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) :
    ∑ x : F, quadraticChar F x * quadraticChar F (x + a) = -1 := by
  set χ := quadraticChar F
  have hJ : jacobiSum χ χ = -χ (-1) := by
    have := jacobiSum_nontrivial_inv (R := ℤ) (quadraticChar_ne_one hF)
    rwa [(quadraticChar_isQuadratic F).inv] at this
  have h1 : χ (-1) ^ 2 = 1 := quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)
  have ha2 : χ a ^ 2 = 1 := quadraticChar_sq_one ha
  calc ∑ x, χ x * χ (x + a) = ∑ y, χ (-a * y) * χ (-a * y + a) :=
        (Fintype.sum_equiv (Equiv.mulLeft₀ (-a) (neg_ne_zero.mpr ha)) _ _ fun _ => rfl).symm
    _ = ∑ y, χ (-1) * χ a ^ 2 * (χ y * χ (1 - y)) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        have e1 : -a * y = -1 * a * y := by ring
        have e2 : -a * y + a = a * (1 - y) := by ring
        rw [e2, e1, map_mul, map_mul, map_mul]
        ring
    _ = χ (-1) * χ a ^ 2 * jacobiSum χ χ := by rw [← Finset.mul_sum]; rfl
    _ = -1 := by rw [hJ, ha2]; linear_combination -h1

/-- The quadratic character takes values in `{−1, 0, 1}`. -/
theorem abs_quadraticChar_le_one (x : F) : |(quadraticChar F x : ℝ)| ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rcases quadraticChar_dichotomy hx with h | h <;> simp [h]

/-- `χ(x)² = 1` for `x ≠ 0`. -/
theorem quadraticChar_sq_real {x : F} (hx : x ≠ 0) : (quadraticChar F x : ℝ) ^ 2 = 1 := by
  exact_mod_cast quadraticChar_sq_one hx

/-- `Σ_x χ(x)² = |F| − 1`. -/
theorem sum_quadraticChar_sq_real :
    ∑ x : F, (quadraticChar F x : ℝ) ^ 2 = Fintype.card F - 1 := by
  rw [← Finset.add_sum_erase _ _ (mem_univ 0)]
  rw [Finset.sum_congr rfl fun x hx => quadraticChar_sq_real (Finset.ne_of_mem_erase hx)]
  simp [Finset.card_erase_of_mem, Nat.cast_sub Fintype.card_pos]

end Legendre

/-- The Legendre family: `(x/N)` for `N` prime, `0` otherwise. -/
def legendreFamily : ∀ N : ℕ+, ZMod N → ℝ := fun N x =>
  if h : (N : ℕ).Prime then
    have : Fact (N : ℕ).Prime := ⟨h⟩
    (quadraticChar (ZMod N) x : ℝ)
  else 0

/-- The Legendre family is bounded by `1`. -/
theorem abs_legendreFamily_le (N : ℕ+) (x : ZMod N) : |legendreFamily N x| ≤ 1 := by
  unfold legendreFamily
  split_ifs with h
  · have : Fact (N : ℕ).Prime := ⟨h⟩
    exact abs_quadraticChar_le_one x
  · simp

/-- For `N ≥ 3` prime and `2k⁴ ≤ N`, `‖(x/N)‖_{(U^2)^*} ≥ k/2`, tested on `k · (x/N)`. -/
theorem le_gowersDualNorm_legendreFamily (N : ℕ+) (hp : (N : ℕ).Prime) (h3 : 3 ≤ (N : ℕ))
    (k : ℕ) (hk : 2 * k ^ 4 ≤ (N : ℕ)) :
    (k : ℝ) / 2 ≤ gowersDualNorm 2 (legendreFamily N) := by
  have : Fact (N : ℕ).Prime := ⟨hp⟩
  set χ : ZMod N → ℝ := fun x => (quadraticChar (ZMod N) x : ℝ) with hχ
  have hg : legendreFamily N = χ := by
    funext x
    simp [legendreFamily, hp, hχ]
  rw [hg]
  have hp0 : (0 : ℝ) < (N : ℕ) := by exact_mod_cast N.pos
  have hp3 : (3 : ℝ) ≤ (N : ℕ) := by exact_mod_cast h3
  have hchar : ringChar (ZMod N) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hcard : (Fintype.card (ZMod N) : ℝ) = (N : ℕ) := by rw [ZMod.card]
  have hauto : ∀ a : ZMod N, a ≠ 0 → 𝔼 x, χ x * χ (x + a) = -1 / (N : ℕ) := by
    intro a ha
    rw [Fintype.expect_eq_sum_div_card, hcard]
    congr 1
    rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, ← sum_quadraticChar_mul_add hchar ha]
    push_cast [hχ]
    rfl
  have hΓ0 : 𝔼 x, χ x * χ (x + 0) = ((N : ℕ) - 1) / (N : ℕ) := by
    simp only [add_zero, ← sq]
    rw [Fintype.expect_eq_sum_div_card, sum_quadraticChar_sq_real, hcard]
  have hI : gowersInner 2 (fun _ => χ) ≤ 2 / (N : ℕ) := by
    rw [gowersInner_two, Fintype.expect_eq_sum_div_card, hcard]
    refine div_le_div_of_nonneg_right ?_ hp0.le
    rw [← Finset.add_sum_erase _ _ (mem_univ 0), hΓ0]
    rw [Finset.sum_congr rfl fun a ha => by rw [hauto a (Finset.ne_of_mem_erase ha)]]
    rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card,
      nsmul_eq_mul, Nat.cast_sub N.pos, Nat.cast_one]
    have h1 : ((N : ℕ) - 1 : ℝ) / (N : ℕ) ≤ 1 := by rw [div_le_one hp0]; linarith
    have h2 : ((N : ℕ) - 1 : ℝ) / (N : ℕ) ≥ 0 := div_nonneg (by linarith) hp0.le
    have h3 : ((N : ℕ) - 1 : ℝ) * (-1 / (N : ℕ)) ^ 2 ≤ 1 := by
      rw [neg_div, neg_sq, div_pow, one_pow, ← div_eq_mul_one_div, div_le_one (by positivity)]
      nlinarith
    nlinarith
  have hk' : (2 : ℝ) * (k : ℝ) ^ 4 ≤ (N : ℕ) := by exact_mod_cast hk
  have hf : gowersNorm 2 (fun x => (k : ℝ) * χ x) ≤ 1 := by
    rw [gowersNorm, gowersInner_two_mul]
    refine Real.rpow_le_one (mul_nonneg (by positivity) (gowersInner_two_nonneg _)) ?_
      (by positivity)
    calc (k : ℝ) ^ 4 * gowersInner 2 (fun _ => χ) ≤ (k : ℝ) ^ 4 * (2 / (N : ℕ)) :=
          mul_le_mul_of_nonneg_left hI (by positivity)
      _ ≤ 1 := by rw [← mul_div_assoc, div_le_one hp0]; linarith
  refine le_trans ?_ (abs_wInner_le_gowersDualNorm_two (abs_quadraticChar_le_one) hf)
  rw [wInner_eq_expect]
  have he : 𝔼 x, (k : ℝ) * χ x * χ x = k * (((N : ℕ) - 1) / (N : ℕ)) := by
    rw [← hΓ0, Finset.mul_expect]
    simp only [add_zero, mul_assoc]
  rw [he, abs_of_nonneg (by
    have : (0 : ℝ) ≤ ((N : ℕ) - 1) / (N : ℕ) := div_nonneg (by linarith) hp0.le
    positivity)]
  have : (1 : ℝ) / 2 ≤ ((N : ℕ) - 1) / (N : ℕ) := by
    rw [le_div_iff₀ hp0]; linarith
  calc (k : ℝ) / 2 = k * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)

/-- Characterisation of `nt-def-gowers-anti-uniform-function-2` in its easiest instance: the
constant family `1` is Gowers anti-uniform in dimension `1` along every filter. Its dual norm is
`1` for every `N`: bounded, not small.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §6, unnumbered.
Catalogue: nt-def-gowers-anti-uniform-function-2. -/
theorem isGowersAntiUniform_one (l : Filter ℕ+) : IsGowersAntiUniform l 1 (fun _ _ => 1) := by
  unfold IsGowersAntiUniform
  refine ⟨?_, ?_⟩
  · simp only [gowersDualNorm_one_const]
    exact isBigO_refl _ _
  · simp only [cLpNorm, if_true, ciSup_const, abs_one]
    exact isBigO_refl _ _

/-- Non-instance for `nt-def-gowers-anti-uniform-function-2`: the constant family `N` is Gowers
anti-uniform in no dimension `d` along `atTop`, because its sup norm is `N`. In dimension `0` its
dual norm takes the junk value `0`, so the sup-norm clause is what excludes it there.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §6, unnumbered.
Catalogue: nt-def-gowers-anti-uniform-function-2. -/
theorem not_isGowersAntiUniform_const (d : ℕ) :
    ¬ IsGowersAntiUniform atTop d (fun N _ => ((N : ℕ) : ℝ)) := by
  unfold IsGowersAntiUniform
  rintro ⟨-, h⟩
  refine not_isBigO_one_of_ge (Eventually.of_forall fun N => ?_) h
  dsimp only
  rw [cLpNorm, if_pos rfl, ciSup_const, abs_of_nonneg (Nat.cast_nonneg _)]

/-- Test for `nt-def-gowers-anti-uniform-function-2`, in the source's range `d = k − 1 ≥ 2`:
`‖1‖_{(U^2)^*} = 1` on every `ℤ_N`, because `|E(f)| ≤ ‖f‖_{U^2}`. So the constant family `1` is
Gowers anti-uniform in dimension `2` along every filter: its dual norm is bounded, not small.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §6, unnumbered.
Catalogue: nt-def-gowers-anti-uniform-function-2. -/
theorem isGowersAntiUniform_two_one (l : Filter ℕ+) :
    (∀ N : ℕ+, gowersDualNorm 2 (fun _ : ZMod N => (1 : ℝ)) = 1) ∧
      IsGowersAntiUniform l 2 (fun _ _ => 1) := by
  refine ⟨fun N => gowersDualNorm_two_const, ?_⟩
  unfold IsGowersAntiUniform
  refine ⟨?_, ?_⟩
  · simp only [gowersDualNorm_two_const]
    exact isBigO_refl _ _
  · simp only [cLpNorm, if_true, ciSup_const, abs_one]
    exact isBigO_refl _ _

/-- Non-instance for `nt-def-gowers-anti-uniform-function-2`, excluded by the dual-norm clause
alone: the Legendre family `g_N(x) = (x/N)` (`0` for composite `N`) has sup norm at most `1`, but
its `(U^2)^*` norm is at least of order `N^{1/4}` along the primes, since `Σ_x (x/N)((x+a)/N) = −1`
for `a ≠ 0` makes `‖(x/N)‖_{U^2}^4 ≤ 2/N`. So it is not Gowers anti-uniform in dimension `2`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §6, unnumbered.
Catalogue: nt-def-gowers-anti-uniform-function-2. -/
theorem not_isGowersAntiUniform_legendreFamily :
    (fun N : ℕ+ => cLpNorm ∞ (legendreFamily N)) =O[atTop] (fun _ => (1 : ℝ)) ∧
      ¬ IsGowersAntiUniform atTop 2 legendreFamily := by
  refine ⟨IsBigO.of_bound 1 (Eventually.of_forall fun N => ?_), ?_⟩
  · simp only [cLpNorm, if_true, norm_one, mul_one, Real.norm_eq_abs]
    rw [abs_le]
    constructor
    · exact le_ciSup_of_le (Set.finite_range _).bddAbove 0
        ((neg_one_lt_zero.trans_le (abs_nonneg _)).le)
    · exact ciSup_le fun x => abs_legendreFamily_le N x
  · unfold IsGowersAntiUniform
    rintro ⟨h, -⟩
    obtain ⟨c, hc⟩ := h.bound
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hc
    set k : ℕ := ⌈2 * |c|⌉₊ + 1 with hkdef
    obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (max (N₀ : ℕ) (2 * k ^ 4 + 3))
    set N : ℕ+ := ⟨p, hp.pos⟩
    have hNp : (N : ℕ) = p := rfl
    have hle := hN₀ N (by rw [← PNat.coe_le_coe, hNp]; omega)
    have hlow := le_gowersDualNorm_legendreFamily N (hNp ▸ hp) (by rw [hNp]; omega) k
      (by rw [hNp]; omega)
    simp only [norm_one, mul_one, Real.norm_eq_abs] at hle
    have hk : 2 * |c| < k := by
      rw [hkdef]; push_cast
      linarith [Nat.le_ceil (2 * |c|)]
    linarith [le_abs_self (gowersDualNorm 2 (legendreFamily N)), le_abs_self c]

/-- Characterisation of `nt-def-gowers-anti-uniform-function`
: the constant `1` is its own dual function, so it is basic Gowers anti-uniform relative
to every non-negative weight `ν`, in every dimension. With `ν = 0` this needs the bound
`|F| ≤ ν + 1`, not `|F| ≤ ν`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §6, unnumbered
(p. 22, prose, just after (6.6)).
Catalogue: nt-def-gowers-anti-uniform-function. -/
theorem isBasicGowersAntiUniform_one [AddCommGroup G] [Fintype G] (d : ℕ) {ν : G → ℝ}
    (hν : ∀ x, 0 ≤ ν x) : IsBasicGowersAntiUniform d ν (fun _ => 1) := by
  unfold IsBasicGowersAntiUniform
  refine ⟨fun _ => 1, fun x => by simp [hν x], ?_⟩
  funext x
  simp [gowersDualFunction]

/-- `±1` is a character of `ℤ/2ℤ`. -/
theorem signZModTwo_add (a b : ZMod 2) :
    signZModTwo (a + b) = signZModTwo a * signZModTwo b := by
  have key : ∀ a b : ZMod 2, (a + b = 0 ↔ (a = 0 ↔ b = 0)) := by decide
  unfold signZModTwo
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, key a b]

/-- A product of values of `±1` is its value at the sum. -/
theorem prod_signZModTwo {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ZMod 2) :
    ∏ i ∈ s, signZModTwo (c i) = signZModTwo (∑ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty => simp [signZModTwo]
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, signZModTwo_add]

/-- Test for `nt-def-gowers-anti-uniform-function`, in its real-valued instance: on `ℤ/2ℤ` the
phase `±1 = e^{2πi x/2}`, a polynomial phase of degree `1 = k − 2` for `k = 3`, satisfies
`DF = F` for the `U^2` dual function. So it is basic Gowers anti-uniform relative to `ν = 0`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §6, unnumbered
(p. 22, prose, just after (6.6)).
Catalogue: nt-def-gowers-anti-uniform-function. -/
theorem isBasicGowersAntiUniform_signZModTwo :
    gowersDualFunction 2 signZModTwo = signZModTwo ∧
      IsBasicGowersAntiUniform 2 (0 : ZMod 2 → ℝ) signZModTwo := by
  have hsum : ∀ (x : ZMod 2) (h : Fin 2 → ZMod 2),
      ∑ ω ∈ (univ : Finset (Fin 2 → Fin 2)).erase 0, gowersCube x h ω = x := by decide
  have hD : gowersDualFunction 2 signZModTwo = signZModTwo := by
    funext x
    simp only [gowersDualFunction, prod_signZModTwo, hsum, Fintype.expect_const]
  refine ⟨hD, ?_⟩
  unfold IsBasicGowersAntiUniform
  refine ⟨signZModTwo, fun x => ?_, hD⟩
  by_cases hx : x = 0 <;> simp [signZModTwo, hx]

/-- Non-instance for `nt-def-gowers-anti-uniform-function`: in dimension `1` every dual function
is the constant `E(F)`. So `±1` on `ℤ/2ℤ` is not basic Gowers anti-uniform relative to `ν = 0`,
although it is bounded by `ν + 1`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §6, unnumbered
(p. 22, prose, just after (6.6)).
Catalogue: nt-def-gowers-anti-uniform-function. -/
theorem not_isBasicGowersAntiUniform_one_signZModTwo :
    (∀ x, |signZModTwo x| ≤ (0 : ZMod 2 → ℝ) x + 1) ∧
      ¬ IsBasicGowersAntiUniform 1 (0 : ZMod 2 → ℝ) signZModTwo := by
  refine ⟨fun x => ?_, ?_⟩
  · by_cases hx : x = 0 <;> simp [signZModTwo, hx]
  unfold IsBasicGowersAntiUniform
  rintro ⟨F, -, hF⟩
  have h0 := congrFun hF 0
  have h1 := congrFun hF 1
  rw [gowersDualFunction_one] at h0 h1
  have := h0.symm.trans h1
  simp [signZModTwo] at this
  norm_num at this

end GowersNormPseudorandomSanity
