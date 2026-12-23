import Canon.Lemmas.ComplementaryLemmas.GaussNorm
import Canon.RingTheory.Valuation.AffinoidAlgebra
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Ring.Ultra

noncomputable section

open Filter Topology MvPowerSeries
open scoped NNReal

namespace TateDisc

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]

/-- `K⟨T⟩`, the one-variable Tate algebra of the tree, with its Gauss-norm topology. -/
abbrev Disc : Type _ := tateAlgebra K (Fin 1)

/-- The bridge `K⟨T⟩ → K⟦T⟧`: the inclusion into `K⟦T₀⟧`, then the renaming `Fin 1 ≃ Unit`. -/
def toPowerSeries : Disc K →+* PowerSeries K :=
  ((renameEquiv K finOneEquiv : MvPowerSeries (Fin 1) K ≃ₐ[K] MvPowerSeries Unit K).toRingEquiv
    : MvPowerSeries (Fin 1) K →+* MvPowerSeries Unit K).comp
    (tateAlgebra K (Fin 1)).val.toRingHom

variable {K}

/-- The `n`-th coefficient of `toPowerSeries f` is the coefficient of `T₀ⁿ` in `f`. -/
theorem coeff_toPowerSeries (f : Disc K) (n : ℕ) :
    PowerSeries.coeff n (toPowerSeries K f) =
      coeff (Finsupp.single 0 n) (f : MvPowerSeries (Fin 1) K) := by
  have h := coeff_embDomain_rename (R := K) finOneEquiv.toEmbedding
    (f : MvPowerSeries (Fin 1) K) (Finsupp.single 0 n)
  rw [Finsupp.embDomain_single] at h
  exact h

/-- Every coefficient of `f ∈ K⟨T⟩ ⊆ K⟦T₀⟧` is a coefficient of `toPowerSeries f`. -/
theorem coeff_eq_coeff_toPowerSeries (f : Disc K) (t : Fin 1 →₀ ℕ) :
    coeff t (f : MvPowerSeries (Fin 1) K) = PowerSeries.coeff (t 0) (toPowerSeries K f) := by
  rw [coeff_toPowerSeries]
  conv_lhs => rw [Finsupp.unique_single t]
  rfl

/-- The coefficients of `f ∈ K⟨T⟩` tend to `0`. -/
theorem tendsto_coeff (f : Disc K) :
    Tendsto (fun n => PowerSeries.coeff n (toPowerSeries K f)) cofinite (𝓝 0) := by
  have h : IsRestricted (1 : Fin 1 → ℝ) (f : MvPowerSeries (Fin 1) K) := f.2
  have h1 : Tendsto (fun t : Fin 1 →₀ ℕ => ‖coeff t (f : MvPowerSeries (Fin 1) K)‖) cofinite
      (𝓝 0) := by
    refine h.congr fun t => ?_
    rw [Finsupp.prod]
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (h1.comp (Finsupp.single_injective 0).tendsto_cofinite).congr fun n => ?_
  rw [Function.comp_apply, coeff_toPowerSeries]

/-- Every `f ∈ K⟨T⟩` has bounded coefficients. -/
theorem exists_bound (f : Disc K) :
    ∃ B : ℝ≥0, ∀ n, ‖PowerSeries.coeff n (toPowerSeries K f)‖₊ ≤ B := by
  obtain ⟨B, hB⟩ := (tendsto_coeff f).nnnorm.bddAbove_range_of_cofinite
  exact ⟨B, fun n => hB ⟨n, rfl⟩⟩

variable (K)

/-- `𝒪_K⟨T⟩ = {f ∈ K⟨T⟩ | ∀ n, ‖aₙ‖ ≤ 1}`, a subring of `K⟨T⟩`. -/
def unitBall : Subring (Disc K) where
  carrier := {f | ∀ n, ‖PowerSeries.coeff n (toPowerSeries K f)‖ ≤ 1}
  mul_mem' {f g} hf hg n := by
    rw [map_mul, PowerSeries.coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun p _ => ?_
    rw [norm_mul]
    exact mul_le_one₀ (hf _) (norm_nonneg _) (hg _)
  one_mem' n := by
    rw [map_one, PowerSeries.coeff_one]
    split_ifs <;> simp only [norm_one, norm_zero, le_refl, zero_le_one]
  add_mem' {f g} hf hg n := by
    rw [map_add, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf n) (hg n))
  zero_mem' n := by
    rw [map_zero, map_zero, norm_zero]
    exact zero_le_one
  neg_mem' {f} hf n := by
    rw [map_neg, map_neg, norm_neg]
    exact hf n

variable {K}

/-- `f(y) = ∑ aₙ yⁿ`, the value of `f ∈ K⟨T⟩` at `y ∈ K` . -/
def eval (y : K) (f : Disc K) : K :=
  ∑' n, PowerSeries.coeff n (toPowerSeries K f) * y ^ n

omit [IsUltrametricDist K] in
/-- For `‖y‖ ≤ 1` the terms `aₙ yⁿ` are bounded by `‖aₙ‖`. -/
theorem norm_term_le {y : K} (hy : ‖y‖ ≤ 1) (a : K) (n : ℕ) : ‖a * y ^ n‖ ≤ ‖a‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy)

/-- For complete `K` and `‖y‖ ≤ 1` the series `∑ aₙ yⁿ` converges. -/
theorem summable_eval [CompleteSpace K] (f : Disc K) {y : K} (hy : ‖y‖ ≤ 1) :
    Summable fun n => PowerSeries.coeff n (toPowerSeries K f) * y ^ n := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => norm_term_le hy _ n)
    ((tendsto_zero_iff_norm_tendsto_zero).1 (tendsto_coeff f))

/-- `|f(y)| ≤ B` when every coefficient has norm `≤ B`, for `‖y‖ ≤ 1` (ultrametric bound). -/
theorem nnnorm_eval_le (f : Disc K) {y : K} (hy : ‖y‖ ≤ 1) {B : ℝ≥0}
    (hB : ∀ n, ‖PowerSeries.coeff n (toPowerSeries K f)‖₊ ≤ B) : ‖eval y f‖₊ ≤ B := by
  rw [← NNReal.coe_le_coe, coe_nnnorm]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg B.2 fun n =>
    (norm_term_le hy _ n).trans (hB n)

/-- `0(y) = 0`. -/
theorem eval_zero (y : K) : eval y (0 : Disc K) = 0 := by
  simp only [eval, map_zero, zero_mul, tsum_zero]

/-- `1(y) = 1`. -/
theorem eval_one (y : K) : eval y (1 : Disc K) = 1 := by
  rw [eval, tsum_eq_single 0 fun n hn => by
    rw [map_one, PowerSeries.coeff_one, if_neg hn, zero_mul]]
  rw [map_one, PowerSeries.coeff_one, if_pos rfl, pow_zero, one_mul]

/-- `(f + g)(y) = f(y) + g(y)` for `‖y‖ ≤ 1`. -/
theorem eval_add [CompleteSpace K] {y : K} (hy : ‖y‖ ≤ 1) (f g : Disc K) :
    eval y (f + g) = eval y f + eval y g := by
  rw [eval, eval, eval, ← (summable_eval f hy).tsum_add (summable_eval g hy)]
  refine tsum_congr fun n => ?_
  rw [map_add, map_add, add_mul]

/-- An ultrametric normed field is a nonarchimedean topological ring. -/
theorem nonarchimedeanRing : NonarchimedeanRing K :=
  { is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }

/-- `(f g)(y) = f(y) g(y)` for `‖y‖ ≤ 1`: the Cauchy product in a complete nonarchimedean field. -/
theorem eval_mul [CompleteSpace K] {y : K} (hy : ‖y‖ ≤ 1) (f g : Disc K) :
    eval y (f * g) = eval y f * eval y g := by
  have hf := summable_eval f hy
  have hg := summable_eval g hy
  have hfg :=
    @Summable.mul_of_nonarchimedean _ _ K _ _ _ (nonarchimedeanRing (K := K)) _ _ hf hg
  rw [eval, eval, eval, hf.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg hfg]
  refine tsum_congr fun n => ?_
  rw [map_mul, PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [← hp, pow_add]
  exact mul_mul_mul_comm _ _ _ _

/-- The variable `T ∈ K⟨T⟩`. -/
def X : Disc K :=
  ⟨MvPowerSeries.X 0, isRestricted_monomial _ _ _⟩

/-- The constant `c ∈ K⟨T⟩`. -/
def C (c : K) : Disc K :=
  algebraMap K (Disc K) c

/-- `cⁿ = (cⁿ)` for constants. -/
theorem C_pow (c : K) (n : ℕ) : C c ^ n = C (c ^ n) :=
  (map_pow (algebraMap K (Disc K)) c n).symm

/-- The coefficients of the constant `c`. -/
theorem coeff_toPowerSeries_C (c : K) (n : ℕ) :
    PowerSeries.coeff n (toPowerSeries K (C c)) = if n = 0 then c else 0 := by
  rw [coeff_toPowerSeries]
  change coeff (Finsupp.single 0 n) (algebraMap K (MvPowerSeries (Fin 1) K) c) = _
  rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, coeff_C]
  by_cases hn : n = 0
  · rw [if_pos (by rw [hn, Finsupp.single_zero]), if_pos hn]
  · rw [if_neg (by rw [Finsupp.single_eq_zero]; exact hn), if_neg hn]

/-- `c(y) = c`. -/
theorem eval_C (y c : K) : eval y (C c) = c := by
  rw [eval, tsum_eq_single 0 fun n hn => by rw [coeff_toPowerSeries_C, if_neg hn, zero_mul]]
  rw [coeff_toPowerSeries_C, if_pos rfl, pow_zero, mul_one]

variable (K) in
/-- Evaluation at `y` with `‖y‖ ≤ 1` as a ring map `K⟨T⟩ → K`. -/
def evalRingHom [CompleteSpace K] (y : K) (hy : ‖y‖ ≤ 1) : Disc K →+* K where
  toFun := eval y
  map_one' := eval_one y
  map_mul' := eval_mul hy
  map_zero' := eval_zero y
  map_add' := eval_add hy

/-- Points of `D(x, r)` have norm `≤ 1` when `‖x‖ ≤ 1` and `r ≤ 1`. -/
theorem norm_le_one_of_mem {x : K} (hx : ‖x‖ ≤ 1) {r : ℝ≥0} (hr : r ≤ 1)
    (y : Metric.closedBall x (r : ℝ)) : ‖(y : K)‖ ≤ 1 := by
  have hy : ‖(y : K) - x‖ ≤ 1 := by
    rw [← dist_eq_norm]
    exact (Metric.mem_closedBall.1 y.2).trans (by exact_mod_cast hr)
  have h := IsUltrametricDist.norm_add_le_max ((y : K) - x) x
  rw [sub_add_cancel] at h
  exact h.trans (max_le hy hx)

/-- A series in `K⟨T⟩` converges on the closed unit disc. -/
theorem _root_.ComplementaryLemmas.GaussPoint.isRestricted_toPowerSeries (f : Disc K) :
    PowerSeries.IsRestricted ((1 : ℝ≥0) : ℝ) (toPowerSeries K f) := by
  rw [PowerSeries.isRestricted_iff', ← Nat.cofinite_eq_atTop]
  refine (tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_coeff f)).congr fun n => ?_
  rw [NNReal.coe_one, one_pow, mul_one]

variable (K) in
/-- The value `|f(x_r)|` of `f ∈ K⟨T⟩` at the Gauss point `x_r` of the disc `D(x, r)`: the largest
`|aₙ| rⁿ`, where `f = ∑ aₙ (T - x)ⁿ`. -/
abbrev gp (x : K) (r : ℝ≥0) (f : Disc K) : ℝ≥0 :=
  ComplementaryLemmas.GaussNorm.value x r (toPowerSeries K f)

/-- `gp K x r f ≤ B` when every coefficient of `f` has norm `≤ B` (`‖x‖ ≤ 1`, `r ≤ 1`). -/
theorem gp_le {x : K} (hx : ‖x‖ ≤ 1) {r : ℝ≥0} (hr : r ≤ 1) (f : Disc K) {B : ℝ≥0}
    (hB : ∀ n, ‖PowerSeries.coeff n (toPowerSeries K f)‖₊ ≤ B) : gp K x r f ≤ B := by
  refine ciSup_le fun n => (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hr)).trans ?_
  have h := ComplementaryLemmas.GaussNorm.nnnorm_coeff_expansion_mul_le one_pos hx n
    (f := toPowerSeries K f) (B := B) fun m _ => by
      rw [one_pow, mul_one]
      exact hB m
  rwa [one_pow, mul_one] at h

/-- `|0(x_r)| = 0`. -/
theorem gp_zero (x : K) (r : ℝ≥0) : gp K x r 0 = 0 := by
  have h := ComplementaryLemmas.GaussNorm.value_C (x := x) (r := r) (0 : K)
  rwa [map_zero, nnnorm_zero, ← map_zero (toPowerSeries K)] at h

/-- `|1(x_r)| = 1`. -/
theorem gp_one (x : K) (r : ℝ≥0) : gp K x r 1 = 1 := by
  have h := ComplementaryLemmas.GaussNorm.value_C (x := x) (r := r) (1 : K)
  rwa [map_one, nnnorm_one, ← map_one (toPowerSeries K)] at h

end TateDisc
