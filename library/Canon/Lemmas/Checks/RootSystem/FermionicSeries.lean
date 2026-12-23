/-
Fermionic sums are the coefficients of the fermionic series.
-/
import Canon.Lemmas.RootSystem.FiniteType
import Canon.RootSystem.FermionicSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.PNat.Interval
import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# The fermionic series

For a family `ν = (ν^{(i)}_k)` Hernandez defines a formal series `F(ν)` in `z_i = e^(-α_i)`, the
sum over all families `N = (N^{(i)}_k)` of the products over `i` and `k` of
`binom (P^{(i)}_k + N^{(i)}_k, N^{(i)}_k) z_i^(k N^{(i)}_k)`, where `binom (a, b)` is
`Γ(a + 1) / (Γ(a - b + 1) Γ(b + 1))`.  The library has numbers `fermionicSum ν y` instead, with
binomials that are polynomials in `P`.  For data of finite type these numbers are the coefficients
of `F(ν)`, read at the weights `y = ∑ k ν^{(i)}_k ϖ_i - ∑ m_i α_i`.

## Main statements

* `Checks.FermionicSeries.binomial_eq_polyBinomial`: the binomials of the source, taken as limits
  where the Gamma function has poles, are the polynomial binomials.
* `Checks.FermionicSeries.coeff_series`: the coefficients of `F(ν)` are the fermionic sums.
* `Checks.FermionicSeries.fermionicSum_eq_zero`: at all other weights the fermionic sum is `0`.
-/

open Filter Topology QuantumGroup QuantumGroup.CartanDatum

namespace Checks.FermionicSeries

/-! ### Binomials -/

/-- The quotient of values of the Gamma function in the source. -/
noncomputable def gammaQuotient (a : ℂ) (b : ℕ) : ℂ :=
  Complex.Gamma (a + 1) / (Complex.Gamma (a - b + 1) * Complex.Gamma (b + 1))

/-- The binomial coefficient of the source: the quotient of Gamma values, by continuity also where
the numerator has a pole. -/
noncomputable def binomial (a : ℂ) (b : ℕ) : ℂ :=
  limUnder (𝓝[≠] a) fun s => gammaQuotient s b

/-- Where the numerator has no pole the binomial is the quotient itself. -/
theorem binomial_eq_gammaQuotient {a : ℂ} (ha : ∀ m : ℕ, a + 1 ≠ -m) (b : ℕ) :
    binomial a b = gammaQuotient a b := by
  have h1 : ContinuousAt (fun s => Complex.Gamma (s + 1)) a :=
    (Complex.differentiableAt_Gamma _ ha).continuousAt.comp
      (f := fun s : ℂ => s + 1) (by fun_prop)
  have h2 : Continuous fun s : ℂ => (Complex.Gamma (s - b + 1))⁻¹ :=
    Complex.differentiable_one_div_Gamma.continuous.comp (by fun_prop)
  have h3 : ContinuousAt (fun s => gammaQuotient s b) a := by
    simp only [gammaQuotient, div_eq_mul_inv, mul_inv]
    exact h1.mul (h2.continuousAt.mul continuousAt_const)
  exact (h3.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

/-- Away from the integers the quotient of Gamma values is a polynomial. -/
theorem gammaQuotient_eq {a : ℂ} (ha : ∀ m : ℤ, a ≠ m) (b : ℕ) :
    gammaQuotient a b = (∏ t ∈ Finset.range b, (a - b + t + 1)) / b.factorial := by
  have key : ∀ n : ℕ, Complex.Gamma (a - b + n + 1) =
      (∏ t ∈ Finset.range n, (a - b + t + 1)) * Complex.Gamma (a - b + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h0 : a - b + n + 1 ≠ 0 := fun h => ha (b - n - 1) (by push_cast; linear_combination h)
      rw [Finset.prod_range_succ, Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ h0, ih]
      ring
  have hG : Complex.Gamma (a - b + 1) ≠ 0 :=
    Complex.Gamma_ne_zero fun m h => ha (b - m - 1) (by push_cast; linear_combination h)
  have hb := key b
  rw [sub_add_cancel] at hb
  rw [gammaQuotient, Complex.Gamma_nat_eq_factorial, hb, mul_comm (Complex.Gamma _),
    mul_div_mul_right _ _ hG]

/-- The binomials `binom (p + n, n)` of the source are the polynomial binomials. -/
theorem binomial_eq_polyBinomial (p : ℚ) (n : ℕ) : binomial (p + n) n = polyBinomial p n := by
  have h1 : Tendsto (fun a : ℂ => (∏ t ∈ Finset.range n, (a - n + t + 1)) / n.factorial)
      (𝓝[≠] ((p : ℂ) + n)) (𝓝 (polyBinomial p n : ℂ)) := by
    have h2 : Continuous fun a : ℂ =>
        (∏ t ∈ Finset.range n, (a - n + t + 1)) / (n.factorial : ℂ) := by fun_prop
    have h3 := (h2.tendsto ((p : ℂ) + n)).mono_left (nhdsWithin_le_nhds (s := {(p : ℂ) + n}ᶜ))
    simpa [polyBinomial] using h3
  have hc : IsClosedEmbedding ((↑) : ℤ → ℂ) := by
    simpa [Function.comp_def] using
      Complex.isometry_ofReal.isClosedEmbedding.comp Int.isClosedEmbedding_coe_real
  have hZ := isClosed_and_discrete_iff.1 ⟨hc.isClosed_range, hc.isEmbedding.isDiscrete_range⟩
    ((p : ℂ) + n)
  refine (h1.congr' ?_).limUnder_eq
  filter_upwards [disjoint_principal_right.1 hZ] with a ha
  exact (gammaQuotient_eq (fun m h => ha ⟨m, h.symm⟩) n).symm

/-! ### The series -/

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The summand of a family `N` in the series of the source: the product of the terms
`binom (P^{(i)}_k + N^{(i)}_k, N^{(i)}_k) z_i^(k N^{(i)}_k)`, where `z_i = e^(-α_i)`. -/
noncomputable def summand (C : CartanDatum I) (ν N : (I × ℕ+) →₀ ℕ) : MvPowerSeries I ℂ :=
  N.prod fun p n => MvPowerSeries.C (binomial (C.vacancy ν N p.1 p.2 + n) n) *
    MvPowerSeries.X p.1 ^ ((p.2 : ℕ) * n)

/-- The series `F(ν)` of the source: the sum over all families `N`, coefficient by coefficient. -/
noncomputable def series (C : CartanDatum I) (ν : (I × ℕ+) →₀ ℕ) : MvPowerSeries I ℂ :=
  fun m => ∑ᶠ N, MvPowerSeries.coeff m (summand C ν N)

/-- The exponents `∑_k k N^{(i)}_k` of the variables in the summand of a family `N`. -/
noncomputable def exponent (N : (I × ℕ+) →₀ ℕ) : I →₀ ℕ :=
  N.sum fun p n => Finsupp.single p.1 ((p.2 : ℕ) * n)

omit [Fintype I] in
/-- The exponents are the total degrees of the family. -/
theorem exponent_apply (N : (I × ℕ+) →₀ ℕ) (i : I) : (exponent N i : ℤ) = totalDegree N i := by
  rw [exponent, totalDegree, Finsupp.sum, Finsupp.finsetSum_apply, Nat.cast_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finsupp.single_apply]
  split_ifs <;> simp

omit [Fintype I] in
/-- The summand of `N` is one monomial. -/
theorem summand_eq (C : CartanDatum I) (ν N : (I × ℕ+) →₀ ℕ) :
    summand C ν N = MvPowerSeries.monomial (exponent N)
      ((∏ p ∈ N.support, polyBinomial (C.vacancy ν N p.1 p.2) (N p) : ℚ) : ℂ) := by
  rw [summand, exponent, Rat.cast_prod, Finsupp.sum, ← MvPowerSeries.prod_monomial]
  refine Finset.prod_congr rfl fun p _ => ?_
  dsimp only
  rw [binomial_eq_polyBinomial, MvPowerSeries.X_pow_eq, ← MvPowerSeries.monomial_zero_eq_C_apply,
    MvPowerSeries.monomial_mul_monomial, zero_add, mul_one]

omit [Fintype I] in
/-- Finitely many families have given exponents. -/
theorem finite_setOf_exponent_eq [Finite I] (m : I →₀ ℕ) :
    {N : (I × ℕ+) →₀ ℕ | exponent N = m}.Finite := by
  have hle : ∀ N : (I × ℕ+) →₀ ℕ, exponent N = m → ∀ p, (p.2 : ℕ) * N p ≤ m p.1 := by
    rintro N rfl p
    by_cases hp : N p = 0
    · simp [hp]
    rw [exponent, Finsupp.sum, Finsupp.finsetSum_apply]
    refine le_trans ?_ (Finset.single_le_sum (f := fun q : I × ℕ+ =>
      (Finsupp.single q.1 ((q.2 : ℕ) * N q)) p.1) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.2 hp))
    simp
  have := Fintype.ofFinite I
  let M : (I × ℕ+) →₀ ℕ := Finsupp.onFinset
    (Finset.univ ×ˢ Finset.Icc 1 (Nat.succPNat (Finsupp.degree m)))
    (fun p => if (p.2 : ℕ) ≤ m p.1 then m p.1 else 0) fun p hp => by
      have h1 : (p.2 : ℕ) ≤ m p.1 := by
        by_contra h
        exact hp (if_neg h)
      refine Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_Icc.2 ⟨one_le, ?_⟩⟩
      exact PNat.coe_le_coe _ _ |>.1 (h1.trans ((Finsupp.le_degree _ _).trans (Nat.le_succ _)))
  refine (Set.finite_Iic M).subset fun N hN p => ?_
  rcases Nat.eq_zero_or_pos (N p) with h0 | h0
  · rw [h0]
    exact Nat.zero_le _
  · have h1 := hle N hN p
    have h2 := Nat.le_mul_of_pos_right (p.2 : ℕ) h0
    have h3 := Nat.le_mul_of_pos_left (N p) p.2.pos
    rw [Finsupp.onFinset_apply, if_pos (h2.trans h1)]
    exact h3.trans h1

/-- **The coefficients of the series are the fermionic sums.**  The coefficient of
`∏ e^(-m_i α_i)` in `F(ν)`, to which finitely many families contribute, is the fermionic sum at the
weight `∑ k ν^{(i)}_k ϖ_i - ∑ m_i α_i`. -/
theorem coeff_series {C : CartanDatum I} (hC : C.IsFiniteType) (ν : (I × ℕ+) →₀ ℕ) (m : I →₀ ℕ) :
    {N | MvPowerSeries.coeff m (summand C ν N) ≠ 0}.Finite ∧
      MvPowerSeries.coeff m (series C ν) =
        C.fermionicSum ν (totalDegree ν - C.toWeight fun i => m i) := by
  have hset : {N : (I × ℕ+) →₀ ℕ | C.toWeight (totalDegree N) =
      totalDegree ν - (totalDegree ν - C.toWeight fun i => m i)} = {N | exponent N = m} := by
    ext N
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, sub_sub_cancel, hC.toWeight_injective.eq_iff,
      Finsupp.ext_iff, funext_iff]
    refine forall_congr' fun i => ?_
    rw [← exponent_apply, Nat.cast_inj]
  have hfin := finite_setOf_exponent_eq m
  have h0 : ∀ N, exponent N ≠ m → MvPowerSeries.coeff m (summand C ν N) = 0 := fun N h => by
    rw [summand_eq, MvPowerSeries.coeff_monomial_ne h.symm]
  refine ⟨hfin.subset fun N hN => by_contra fun h => hN (h0 N h), ?_⟩
  change ∑ᶠ N, MvPowerSeries.coeff m (summand C ν N) = _
  rw [fermionicSum, hset, finsum_mem_eq_finite_toFinset_sum _ hfin, Rat.cast_sum,
    finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun N hN => by_contra fun h =>
      hN (h0 N fun h' => h (by simpa using h'))]
  refine Finset.sum_congr rfl fun N hN => ?_
  rw [summand_eq, ← show exponent N = m from hfin.mem_toFinset.1 hN,
    MvPowerSeries.coeff_monomial_same]

/-- At a weight that is no `∑ k ν^{(i)}_k ϖ_i - ∑ m_i α_i` the fermionic sum is `0`. -/
theorem fermionicSum_eq_zero {C : CartanDatum I} {ν : (I × ℕ+) →₀ ℕ} {y : I → ℤ}
    (hy : ∀ m : I →₀ ℕ, y ≠ totalDegree ν - C.toWeight fun i => m i) : C.fermionicSum ν y = 0 := by
  refine finsum_mem_eq_zero_of_forall_eq_zero fun N hN => absurd ?_ (hy (exponent N))
  rw [show (fun i => (exponent N i : ℤ)) = totalDegree N from funext (exponent_apply N),
    show C.toWeight (totalDegree N) = _ from hN, sub_sub_cancel]

end Checks.FermionicSeries
