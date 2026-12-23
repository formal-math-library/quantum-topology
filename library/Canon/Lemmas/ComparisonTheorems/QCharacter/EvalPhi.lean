import Canon.Lemmas.ComparisonTheorems.QCharacter.Expansion
import Canon.Lemmas.GarsideBaxter.Baxter.PlusSeries
import Canon.QuantumGroup.QuantumAffineQCharacter.BorelComparison

/-!
# The ℓ-weight of a monomial as a product of series

The ℓ-weight `m(φ(z))` of a monomial is defined through a rational function. Its components are the
series at zero by which the joint generalised eigenspaces of the monomial are defined. So the
ℓ-weight determines the monomial.

## Main statements

* `ComparisonTheorems.QCharacter.evalPhi_eq`
* `ComparisonTheorems.QCharacter.evalPhi_injective`
-/

open QuantumGroup QuantumGroup.QuantumAffine
open scoped LaurentSeries

namespace ComparisonTheorems.QCharacter

open _root_.QuantumAffine (variableSeries monomialSeries_single)
open GarsideBaxter.Baxter (monomialLWeight monomialLWeight_injective)

variable {K : Type*} [Field K]

/-- The Laurent series of a constant rational function. -/
theorem coe_ratFunc_C (b : K) :
    ((RatFunc.C b : RatFunc K) : K⸨X⸩) = ((PowerSeries.C b : PowerSeries K) : K⸨X⸩) := by
  rw [← Polynomial.coe_C, RatFunc.coe_coe, RatFunc.coePolynomial_eq_algebraMap,
    RatFunc.algebraMap_C]

/-- The Laurent series of the rational function `1 - b z`. -/
theorem coe_one_sub_C_mul_X (b : K) :
    ((1 - RatFunc.C b * RatFunc.X : RatFunc K) : K⸨X⸩) =
      ((1 - PowerSeries.C b * PowerSeries.X : PowerSeries K) : K⸨X⸩) := by
  rw [map_sub, map_one, map_mul, coe_ratFunc_C, RatFunc.coe_X, PowerSeries.coe_sub,
    PowerSeries.coe_one, PowerSeries.coe_mul, PowerSeries.coe_X]

/-- The Laurent series of the rational function `r (1 - a r⁻¹ z) / (1 - a r z)` of a variable is the
series of that variable. -/
theorem coe_variable (r a : Kˣ) :
    ((RatFunc.C (r : K) * (1 - RatFunc.C ((a : K) * (r : K)⁻¹) * RatFunc.X) /
        (1 - RatFunc.C ((a : K) * r) * RatFunc.X) : RatFunc K) : K⸨X⸩) =
      ((variableSeries r a : PowerSeries K) : K⸨X⸩) := by
  rw [map_div₀, map_mul, coe_one_sub_C_mul_X, coe_one_sub_C_mul_X, coe_ratFunc_C, variableSeries,
    Units.val_mul, Units.val_mul, PowerSeries.coe_mul, PowerSeries.coe_mul, map_units_inv,
    div_eq_mul_inv]
  simp

/-- The Laurent series of a power of an invertible power series. -/
theorem coe_units_zpow (w : (PowerSeries K)ˣ) (n : ℤ) :
    (((w ^ n : (PowerSeries K)ˣ) : PowerSeries K) : K⸨X⸩) = ((w : PowerSeries K) : K⸨X⸩) ^ n := by
  have h := Units.val_zpow_eq_zpow_val
    (Units.map (HahnSeries.ofPowerSeries ℤ K : PowerSeries K →* K⸨X⸩) w) n
  rwa [← map_zpow] at h

variable {I : Type} (C : CartanDatum I) (q : ℂˣ)

/-- **The ℓ-weight of a monomial.** The components of `m(φ(z))` are the series at zero by which the
joint generalised eigenspaces of the monomial are defined. -/
theorem evalPhi_eq (m : I × ℂˣ →₀ ℤ) : evalPhi C q m = monomialLWeight C q m := by
  classical
  funext i
  have hinj : Function.Injective (Prod.mk i : ℂˣ → I × ℂˣ) := Prod.mk_right_injective i
  have hser : monomialLWeight C q m i = ((∏ a ∈ m.support.preimage (Prod.mk i) hinj.injOn,
      variableSeries (qPow C q i) a ^ m (i, a) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := by
    refine congrArg Units.val ?_
    conv_lhs => rw [← m.sum_single, map_finsuppSum]
    simp only [monomialSeries_single]
    rw [Finsupp.sum, toMul_sum, ← Finset.prod_preimage (Prod.mk i) m.support hinj.injOn]
    · exact Finset.prod_congr rfl fun a _ => by rw [if_pos rfl, toMul_zsmul, toMul_ofMul]
    · rintro ⟨j, a⟩ _ h
      rw [if_neg fun hj : j = i => h ⟨a, by rw [hj]⟩, toMul_zsmul, toMul_ofMul, one_zpow]
  refine mk_coeff_eq ?_
  rw [hser, monomialFunction, finprod_eq_prod_of_mulSupport_subset
    (s := m.support.preimage (Prod.mk i) hinj.injOn) _ fun a ha => by
      simp only [Finset.coe_preimage, Set.mem_preimage, Finset.mem_coe, Finsupp.mem_support_iff]
      exact fun h => ha (by simp only [h, zpow_zero]),
    Units.coe_prod, map_prod, map_prod]
  exact Finset.prod_congr rfl fun a _ => by rw [map_zpow₀, coe_variable, coe_units_zpow]

variable {C q}

/-- Distinct monomials have distinct ℓ-weights. -/
theorem evalPhi_injective (hq : ¬ IsOfFinOrder q) : Function.Injective (evalPhi C q) := by
  rw [show evalPhi C q = monomialLWeight C q from funext (evalPhi_eq C q)]
  exact monomialLWeight_injective hq

end ComparisonTheorems.QCharacter
