/-
Power series in q and v with Laurent polynomials in X as coefficients.
-/
import Canon.Lemmas.DAHA.TypeA.DemazureLusztig
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.PiTopology
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Instances.Rat

/-!
# Series with Laurent polynomials as coefficients

The density of the constant terms is a power series in `q` and `v` whose coefficients are Laurent
polynomials in `X_1, …, X_N`.  Its coefficients at the monomials `X^b` are power series in `q` and
`v`.  The substitution `X_j ↦ q X_j` is not defined for all these series, so it is treated as a
relation; the relation is compatible with sums, products and limits.

## Main definitions

* `DAHA.TypeA.seriesCoeff b r`: the coefficient of `X^b`.
* `DAHA.TypeA.substitutionGraph φ w`: the graph of the substitution `X^(φ b) ↦ q^(w b) X^b`.
-/

noncomputable section

open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology

namespace DAHA.TypeA

variable {n : ℕ}

/-- The coefficients of a product of Laurent polynomials. -/
theorem coeff_mul_laurent {K : Type*} [Field K] (f g : Laurent K n) (b : Exponent n) :
    (f * g).coeff b = ∑ a ∈ f.coeff.support, f.coeff a * g.coeff (b - a) := by
  classical
  simp only [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [← eq_sub_iff_add_eq', Finset.sum_ite_eq', Finsupp.mem_support_iff]
  simp +contextual

/-- The coefficient of `X^b`, a power series in `q` and `v`. -/
def seriesCoeff (b : Exponent n) :
    MvPowerSeries (Fin 2) (Laurent ℚ n) →+ MvPowerSeries (Fin 2) ℚ where
  toFun r := fun d => (coeff d r).coeff b
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The coefficients of the coefficient of `X^b`. -/
theorem coeff_seriesCoeff (b : Exponent n) (r : MvPowerSeries (Fin 2) (Laurent ℚ n))
    (d : Fin 2 →₀ ℕ) : coeff d (seriesCoeff b r) = (coeff d r).coeff b := rfl

/-- Series without `X` are scalars. -/
theorem seriesCoeff_map_mul (b : Exponent n) (s : MvPowerSeries (Fin 2) ℚ)
    (r : MvPowerSeries (Fin 2) (Laurent ℚ n)) :
    seriesCoeff b (map (algebraMap ℚ (Laurent ℚ n)) s * r) = s * seriesCoeff b r := by
  classical
  ext d
  rw [coeff_seriesCoeff, coeff_mul, coeff_mul, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_map, ← Algebra.smul_def]
  rfl

/-- The coefficients of a monomial. -/
theorem seriesCoeff_C_mon (a b : Exponent n) :
    seriesCoeff b (C (mon a)) = if a = b then 1 else 0 := by
  classical
  ext d
  rw [coeff_seriesCoeff, coeff_C]
  split_ifs with h h' <;> simp_all [mon, coeff_one]

/-- The coefficients of a product with a monomial. -/
theorem seriesCoeff_C_mon_mul (a b : Exponent n) (r : MvPowerSeries (Fin 2) (Laurent ℚ n)) :
    seriesCoeff b (C (mon a) * r) = seriesCoeff (b - a) r := by
  ext d
  rw [coeff_seriesCoeff, coeff_seriesCoeff, coeff_C_mul]
  conv_lhs => rw [← add_sub_cancel a b]
  rw [mon, AddMonoidAlgebra.coeff_single_mul_add, one_mul]

/-- The coefficients of a product. -/
theorem hasSum_seriesCoeff_mul (r s : MvPowerSeries (Fin 2) (Laurent ℚ n)) (b : Exponent n) :
    HasSum (fun a => seriesCoeff a r * seriesCoeff (b - a) s) (seriesCoeff b (r * s)) := by
  classical
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  simp only [coeff_mul, coeff_seriesCoeff]
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine hasSum_sum fun p _ => ?_
  rw [coeff_mul_laurent]
  exact hasSum_sum_of_ne_finset_zero fun a ha => by
    rw [Finsupp.notMem_support_iff.1 ha, zero_mul]

/-- The pairs of series `(r, s)` where `s` arises from `r` by the substitution
`X^(φ b) ↦ q^(w b) X^b`. -/
def substitutionGraph (φ : Exponent n ≃+ Exponent n) (w : Exponent n →+ ℤ) :
    Subring (MvPowerSeries (Fin 2) (Laurent ℚ n) × MvPowerSeries (Fin 2) (Laurent ℚ n)) where
  carrier := {p | ∀ b, X 0 ^ (-w b).toNat * seriesCoeff b p.2 =
    X 0 ^ (w b).toNat * seriesCoeff (φ b) p.1}
  zero_mem' b := by simp
  add_mem' h h' b := by simp only [Prod.snd_add, Prod.fst_add, map_add, mul_add, h b, h' b]
  neg_mem' h b := by simp only [Prod.snd_neg, Prod.fst_neg, map_neg, mul_neg, h b]
  one_mem' b := by
    have h : (1 : MvPowerSeries (Fin 2) (Laurent ℚ n)) = C (mon 0) := by simp [mon_zero]
    by_cases hb : b = 0
    · simp [hb]
    · simp [h, seriesCoeff_C_mon, Ne.symm hb, eq_comm (a := (0 : Exponent n)), hb]
  mul_mem' {x y} h h' b := by
    have hs := (hasSum_seriesCoeff_mul x.2 y.2 b).mul_left (X 0 ^ (-w b).toNat)
    have hr := (φ.toEquiv.hasSum_iff.2 (hasSum_seriesCoeff_mul x.1 y.1 (φ b))).mul_left
      (X 0 ^ (w b).toNat)
    refine hs.unique (hr.congr_fun fun a => ?_)
    have ha := h a
    have hb := h' (b - a)
    rw [map_sub w b a] at hb
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (-w a).toNat + (-(w b - w a)).toNat = m + (-w b).toNat :=
      ⟨(-w a).toNat + (-(w b - w a)).toNat - (-w b).toNat, by omega⟩
    have hm' : (w a).toNat + (w b - w a).toNat = m + (w b).toNat := by omega
    have e := congrArg (fun k => (X 0 : MvPowerSeries (Fin 2) ℚ) ^ k) hm
    have e' := congrArg (fun k => (X 0 : MvPowerSeries (Fin 2) ℚ) ^ k) hm'
    simp only [pow_add] at e e'
    refine mul_left_cancel₀ (pow_ne_zero m
      (nonZeroDivisors.ne_zero (X_mem_nonzeroDivisors (i := 0)))) ?_
    rw [Function.comp_apply, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv, ← map_sub]
    linear_combination (X 0 ^ (-(w b - w a)).toNat * seriesCoeff (b - a) y.2) * ha +
      (X 0 ^ (w a).toNat * seriesCoeff (φ a) x.1) * hb -
      seriesCoeff a x.2 * seriesCoeff (b - a) y.2 * e +
      seriesCoeff (φ a) x.1 * seriesCoeff (φ (b - a)) y.1 * e'

variable {φ : Exponent n ≃+ Exponent n} {w : Exponent n →+ ℤ}

/-- A substitution on monomials. -/
theorem monomial_mem_substitutionGraph (s : MvPowerSeries (Fin 2) ℚ) {i i' : ℕ} {a a' : Exponent n}
    (ha : φ a' = a) (hi : (i' : ℤ) = i + w a') :
    (map (algebraMap ℚ (Laurent ℚ n)) (X 0 ^ i * s) * C (mon a),
      map (algebraMap ℚ (Laurent ℚ n)) (X 0 ^ i' * s) * C (mon a')) ∈ substitutionGraph φ w :=
  fun b => by
    subst ha
    rw [seriesCoeff_map_mul, seriesCoeff_map_mul, seriesCoeff_C_mon, seriesCoeff_C_mon]
    by_cases hb : a' = b
    · subst hb
      rw [if_pos rfl, if_pos rfl, mul_one, mul_one, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
      congr 2
      omega
    · rw [if_neg hb, if_neg (mt (fun h => φ.injective h) hb), mul_zero, mul_zero, mul_zero,
        mul_zero]

/-- The graph of a substitution is closed. -/
theorem isClosed_substitutionGraph [TopologicalSpace (Laurent ℚ n)]
    [DiscreteTopology (Laurent ℚ n)] : IsClosed (SetLike.coe (substitutionGraph φ w)) := by
  have hc : ∀ b : Exponent n, Continuous (seriesCoeff b) := fun b => continuous_pi fun d =>
    (continuous_of_discreteTopology (f := fun x : Laurent ℚ n => x.coeff b)).comp
      (WithPiTopology.continuous_coeff _ d)
  simp only [substitutionGraph, Subring.coe_set_mk, Set.ofPred_forall]
  exact isClosed_iInter fun b => isClosed_eq (((hc b).comp continuous_snd).const_mul _)
    (((hc (φ b)).comp continuous_fst).const_mul _)

end DAHA.TypeA

end
