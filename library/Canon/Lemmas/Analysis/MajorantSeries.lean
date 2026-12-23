/-
Series of polynomials that converge in the majorant norm are analytic.
-/
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Series of polynomials converging in a majorant norm

The majorant of a polynomial at `ρ` is the sum of the absolute values of its monomials at
`(ρ, …, ρ)`.  It is subadditive and submultiplicative and bounds the values on the polydisc of
radius `ρ`, and a series of polynomials whose majorants at `ρ > 0` are summable is analytic on
the open polydisc (`MvPolynomial.analyticOnNhd_tsum_eval`).
-/

noncomputable section

open Finset
open scoped ENNReal NNReal

namespace MvPolynomial

variable {ι : Type*}

/-- The majorant of a polynomial at radius `ρ`: the sum of the `‖c‖ ρ ^ |α|` over its monomials
`c X ^ α`. -/
def majorant (ρ : ℝ) (P : MvPolynomial ι ℂ) : ℝ :=
  ∑ α ∈ P.support, ‖P.coeff α‖ * ρ ^ α.degree

variable {ρ : ℝ}

/-- The majorant can be summed over any set containing the support. -/
theorem majorant_eq_sum {P : MvPolynomial ι ℂ} {s : Finset (ι →₀ ℕ)} (h : P.support ⊆ s) :
    majorant ρ P = ∑ α ∈ s, ‖P.coeff α‖ * ρ ^ α.degree :=
  sum_subset h fun α _ hα => by simp [notMem_support_iff.1 hα]

/-- The majorant is nonnegative. -/
theorem majorant_nonneg (hρ : 0 ≤ ρ) (P : MvPolynomial ι ℂ) : 0 ≤ majorant ρ P :=
  sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hρ _)

/-- The majorant of a monomial. -/
theorem majorant_monomial_le (α : ι →₀ ℕ) (c : ℂ) :
    majorant ρ (monomial α c) ≤ ‖c‖ * ρ ^ α.degree := by
  classical
  rw [majorant_eq_sum (s := {α}) support_monomial_subset, sum_singleton, coeff_monomial,
    if_pos rfl]

/-- The majorant is subadditive. -/
theorem majorant_add_le (hρ : 0 ≤ ρ) (P Q : MvPolynomial ι ℂ) :
    majorant ρ (P + Q) ≤ majorant ρ P + majorant ρ Q := by
  classical
  rw [majorant_eq_sum (P := P + Q) (s := P.support ∪ Q.support) support_add,
    majorant_eq_sum (P := P) (s := P.support ∪ Q.support) subset_union_left,
    majorant_eq_sum (P := Q) (s := P.support ∪ Q.support) subset_union_right, ← sum_add_distrib]
  refine sum_le_sum fun α _ => ?_
  rw [← add_mul, coeff_add]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hρ _)

/-- The majorant of zero. -/
@[simp]
theorem majorant_zero : majorant ρ (0 : MvPolynomial ι ℂ) = 0 := by
  simp [majorant]

/-- The majorant of a finite sum. -/
theorem majorant_sum_le (hρ : 0 ≤ ρ) {κ : Type*} (s : Finset κ) (P : κ → MvPolynomial ι ℂ) :
    majorant ρ (∑ k ∈ s, P k) ≤ ∑ k ∈ s, majorant ρ (P k) :=
  le_sum_of_subadditive _ majorant_zero.le (majorant_add_le hρ) s P

/-- The majorant of a scalar multiple. -/
theorem majorant_smul (c : ℂ) (P : MvPolynomial ι ℂ) :
    majorant ρ (c • P) = ‖c‖ * majorant ρ P := by
  rw [majorant_eq_sum (P := c • P) (s := P.support) support_smul, majorant, mul_sum]
  exact sum_congr rfl fun α _ => by rw [coeff_smul, smul_eq_mul, norm_mul, mul_assoc]

/-- The majorant of one is at most one. -/
theorem majorant_one_le : majorant ρ (1 : MvPolynomial ι ℂ) ≤ 1 := by
  refine (majorant_monomial_le 0 1).trans ?_
  simp

/-- The majorant is submultiplicative. -/
theorem majorant_mul_le (hρ : 0 ≤ ρ) (P Q : MvPolynomial ι ℂ) :
    majorant ρ (P * Q) ≤ majorant ρ P * majorant ρ Q := by
  rw [show majorant ρ P * majorant ρ Q = ∑ α ∈ P.support, ∑ β ∈ Q.support,
      ‖P.coeff α‖ * ρ ^ α.degree * (‖Q.coeff β‖ * ρ ^ β.degree) from sum_mul_sum _ _ _ _]
  rw [show P * Q = ∑ α ∈ P.support, ∑ β ∈ Q.support,
      monomial (α + β) (P.coeff α * Q.coeff β) by
    conv_lhs => rw [as_sum P, as_sum Q]
    simp only [sum_mul_sum, monomial_mul]]
  refine (majorant_sum_le hρ _ _).trans (sum_le_sum fun α _ => ?_)
  refine (majorant_sum_le hρ _ _).trans (sum_le_sum fun β _ => ?_)
  refine (majorant_monomial_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, map_add, pow_add]
  ring

/-- The majorant of a power. -/
theorem majorant_pow_le (hρ : 0 ≤ ρ) (P : MvPolynomial ι ℂ) (n : ℕ) :
    majorant ρ (P ^ n) ≤ majorant ρ P ^ n := by
  induction n with
  | zero => simpa using majorant_one_le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (majorant_mul_le hρ _ _).trans
      (mul_le_mul_of_nonneg_right ih (majorant_nonneg hρ _))

variable [Fintype ι]

/-- The product of the coordinates of a point along a monomial has norm at most the power of its
norm. -/
theorem norm_prod_pow_le (v : ι → ℂ) (α : ι →₀ ℕ) :
    ‖α.prod fun i e => v i ^ e‖ ≤ ‖v‖ ^ α.degree := by
  rw [Finsupp.degree_apply, ← prod_pow_eq_pow_sum, Finsupp.prod, norm_prod]
  refine prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) _

/-- The majorant bounds the values on the polydisc. -/
theorem norm_eval_le_majorant (P : MvPolynomial ι ℂ) {v : ι → ℂ} (hv : ‖v‖ ≤ ρ) :
    ‖eval v P‖ ≤ majorant ρ P := by
  conv_lhs => rw [as_sum P, map_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun α _ => ?_)
  rw [eval_monomial, norm_mul]
  exact mul_le_mul_of_nonneg_left
    ((norm_prod_pow_le v α).trans (pow_le_pow_left₀ (norm_nonneg _) hv _)) (norm_nonneg _)

/-- A monomial of degree `k` comes from a `k`-linear form of norm at most one. -/
theorem exists_monomialForm (α : ι →₀ ℕ) (k : ℕ) :
    ∃ m : ContinuousMultilinearMap ℂ (fun _ : Fin k => ι → ℂ) ℂ,
      ‖m‖ ≤ (if α.degree = k then 1 else 0) ∧
        ∀ v : ι → ℂ, m (fun _ => v) = if α.degree = k then α.prod fun i e => v i ^ e else 0 := by
  split_ifs with h
  · let l := α.toMultiset.toList
    have hl : l.length = k := by
      rw [Multiset.length_toList, Finsupp.card_toMultiset, ← h, Finsupp.degree_apply]
      rfl
    let β : Fin k → ι := fun j => l.get (j.cast hl.symm)
    let m : ContinuousMultilinearMap ℂ (fun _ : Fin k => ι → ℂ) ℂ :=
      (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).compContinuousLinearMap fun j =>
        ContinuousLinearMap.proj (β j)
    refine ⟨m, ?_, fun v => ?_⟩
    · refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun w => ?_
      rw [one_mul]
      simp only [m, ContinuousMultilinearMap.compContinuousLinearMap_apply,
        ContinuousMultilinearMap.mkPiAlgebra_apply, ContinuousLinearMap.proj_apply, norm_prod]
      exact prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => norm_le_pi_norm (w j) (β j)
    · simp only [m, ContinuousMultilinearMap.compContinuousLinearMap_apply,
        ContinuousMultilinearMap.mkPiAlgebra_apply, ContinuousLinearMap.proj_apply]
      have h1 : ∏ j : Fin k, v (β j) = ((l.map v).prod) := by
        rw [← Fin.prod_univ_fun_getElem l v]
        exact Fintype.prod_equiv (finCongr hl.symm) _ _ fun j => rfl
      rw [h1, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
      rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index]
      · simp
      · simp [pow_add]
  · exact ⟨0, by simp, fun v => rfl⟩

/-- **A series of polynomials with summable majorants is analytic on the polydisc.** -/
theorem analyticOnNhd_tsum_eval (hρ : 0 < ρ) {Q : ℕ → MvPolynomial ι ℂ}
    (hQ : Summable fun n => majorant ρ (Q n)) :
    AnalyticOnNhd ℂ (fun v : ι → ℂ => ∑' n, eval v (Q n)) (Metric.ball 0 ρ) := by
  choose m hm hmv using exists_monomialForm (ι := ι)
  let q : ℕ → ∀ k, ContinuousMultilinearMap ℂ (fun _ : Fin k => ι → ℂ) ℂ := fun n k =>
    ∑ α ∈ (Q n).support, (Q n).coeff α • m α k
  let w : ℕ × ℕ → ℝ := fun p =>
    ∑ α ∈ (Q p.1).support, if α.degree = p.2 then ‖(Q p.1).coeff α‖ * ρ ^ p.2 else 0
  have hw0 : 0 ≤ w := fun p => sum_nonneg fun α _ => by
    split_ifs
    · positivity
    · exact le_rfl
  have hwn : ∀ n, HasSum (fun k => w (n, k)) (majorant ρ (Q n)) := fun n => by
    refine hasSum_sum fun α _ => ?_
    have e : (fun k => if α.degree = k then ‖(Q n).coeff α‖ * ρ ^ k else 0) =
        fun k => if k = α.degree then ‖(Q n).coeff α‖ * ρ ^ α.degree else 0 := by
      funext k
      by_cases h : α.degree = k
      · rw [if_pos h, if_pos h.symm, h]
      · rw [if_neg h, if_neg (Ne.symm h)]
    show HasSum (fun k => if α.degree = k then ‖(Q n).coeff α‖ * ρ ^ k else 0) _
    rw [e]
    exact hasSum_ite_eq _ _
  have hw : Summable w := (summable_prod_of_nonneg hw0).2
    ⟨fun n => (hwn n).summable, hQ.congr fun n => (hwn n).tsum_eq.symm⟩
  have hq : ∀ n k, ‖q n k‖ * ρ ^ k ≤ w (n, k) := fun n k => by
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun α _ => ?_
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm α k) (norm_nonneg _))
      (by positivity)).trans ?_
    split_ifs <;> simp
  have hqsum : ∀ k, Summable fun n => q n k := fun k => by
    refine Summable.of_norm_bounded
      ((hw.comp_injective (i := fun n => (n, k)) fun a b h => by simpa using h).mul_right
        (ρ ^ k)⁻¹) fun n => ?_
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact hq n k
  let p : FormalMultilinearSeries ℂ (ι → ℂ) ℂ := fun k => ∑' n, q n k
  have hrad : (ρ.toNNReal : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound (∑' i, w i) fun k => ?_
    have h1 : Summable fun n => ‖q n k‖ :=
      Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        exact hq n k)
        ((hw.comp_injective (i := fun n => (n, k)) fun a b h => by simpa using h).mul_right
          (ρ ^ k)⁻¹)
    refine (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm h1) (by positivity)).trans ?_
    rw [Real.coe_toNNReal _ hρ.le, ← tsum_mul_right]
    refine (Summable.tsum_le_tsum (fun n => hq n k) (h1.mul_right _)
      (hw.comp_injective fun a b h => by simpa using h)).trans ?_
    exact tsum_comp_le_tsum_of_inj hw hw0 fun a b h => by simpa using h
  have hps : HasFPowerSeriesOnBall (fun v : ι → ℂ => ∑' n, eval v (Q n)) p 0
      (ρ.toNNReal : ℝ≥0∞) := by
    refine ⟨hrad, ENNReal.coe_pos.2 (Real.toNNReal_pos.2 hρ), fun {v} hv => ?_⟩
    have hv' : ‖v‖ ≤ ρ := by
      rw [Metric.mem_eball, edist_zero_right, enorm_lt_coe] at hv
      exact (Real.lt_toNNReal_iff_coe_lt.1 hv).le
    rw [zero_add]
    let F : ℕ × ℕ → ℂ := fun i => q i.1 i.2 fun _ => v
    have hF : Summable F := by
      refine Summable.of_norm_bounded hw fun i => ?_
      refine ((q i.1 i.2).le_opNorm _).trans (le_trans ?_ (hq i.1 i.2))
      rw [prod_const, card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv' _) (norm_nonneg _)
    have hrow : ∀ n, HasSum (fun k => F (n, k)) (eval v (Q n)) := fun n => by
      have e : eval v (Q n) = ∑ α ∈ (Q n).support, (Q n).coeff α * α.prod fun i e => v i ^ e := by
        rw [eval_eq]
        rfl
      rw [e]
      simp only [F, q, _root_.sum_apply, smul_apply,
        hmv, smul_eq_mul]
      refine hasSum_sum fun α _ => ?_
      simp only [mul_ite, mul_zero, eq_comm (a := α.degree)]
      exact hasSum_ite_eq _ _
    have hcol : ∀ k, HasSum (fun n => F (n, k)) (p k fun _ => v) := fun k =>
      (hqsum k).hasSum.mapL (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => ι → ℂ) ℂ fun _ => v)
    have htot := hF.hasSum
    rw [(htot.prod_fiberwise hrow).tsum_eq]
    exact ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 htot).prod_fiberwise hcol
  have han := hps.analyticOnNhd
  rwa [Metric.eball_coe, Real.coe_toNNReal _ hρ.le] at han

end MvPolynomial

end
