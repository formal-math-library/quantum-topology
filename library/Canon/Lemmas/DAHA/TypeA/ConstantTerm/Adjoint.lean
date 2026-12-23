/-
The Macdonald operator is self-adjoint for the constant term.
-/
import Canon.Lemmas.DAHA.TypeA.ConstantTerm.Density
import Canon.Lemmas.DAHA.TypeA.DeltaOperator

/-!
# The constant term and the Macdonald operator

Let `δ` be the density and let `K` contain the series in `q` and `v`.  On symmetric polynomials the
Macdonald operator `D` is a sum of substitutions `X_j ↦ q X_j` with coefficients that have the
denominators `1 - X_i / X_j`.  These divide `δ`, and so `D` is self-adjoint for the constant term of
`f(X) g(X⁻¹) δ`.

## Main definitions

* `DAHA.TypeA.constantTerm κ r f`: the constant term of `f r`.

## Main results

* `DAHA.TypeA.constantTerm_macdonaldOperator`: the operator is self-adjoint.
-/

noncomputable section

open MvPowerSeries (map C X)

namespace DAHA.TypeA

variable {n : ℕ} {K : Type*} [Field K] {q v : Kˣ}

/-- The coefficients after `X ↦ X⁻¹`. -/
theorem coeff_invertVars (f : Laurent K n) (b : Exponent n) :
    (invertVars f).coeff b = f.coeff (-b) := by
  simp [invertVars]

/-- The Macdonald operator on symmetric polynomials without denominators. -/
theorem prod_mul_macdonaldOperator {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f) :
    (∏ p ∈ Finset.univ.offDiag, (1 - mon (rootExponent p))) * macdonaldOperator n q v f =
      ∑ j, (∏ p ∈ Finset.univ.offDiag,
        (1 - (if p.1 = j then (v : K) ^ 2 else 1) • mon (rootExponent p))) * scaleCoord q j f := by
  refine IsFractionRing.injective (Laurent K n) (Rational K n) ?_
  show incl K n _ = incl K n _
  rw [map_mul, incl_macdonaldOperator hf, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp : ∏ l ∈ Finset.univ.erase j, pairFactor v j l = ∏ p ∈ Finset.univ.offDiag,
      if p.1 = j then pairFactor v p.1 p.2 else (1 : Rational K n) := by
    rw [Finset.prod_finset_product Finset.univ.offDiag Finset.univ (fun i => Finset.univ.erase i)
      fun p => by simp [eq_comm]]
    refine Eq.trans ?_ (Finset.prod_eq_single j (fun i _ hi => by simp [hi]) (by simp)).symm
    simp
  rw [map_mul, ← mul_assoc, hp, map_prod, map_prod, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun p hpd => ?_
  have hne := rationalVar_sub_ne (K := K) (Finset.mem_offDiag.1 hpd).2.2
  have hmon : incl K n (mon (rootExponent p)) * rationalVar K n p.2 = rationalVar K n p.1 := by
    rw [← map_mul, mon_mul, sub_add_cancel]
  split_ifs with h
  · have ht : incl K n (algebraMap K (Laurent K n) ((v : K) ^ 2)) = const ((v : K) ^ 2) := rfl
    rw [pairFactor, mul_div_assoc', div_eq_iff hne, Algebra.smul_def, map_sub, map_sub, map_one,
      map_mul, ht]
    linear_combination (1 - const ((v : K) ^ 2)) * hmon
  · simp

variable (κ : MvPowerSeries (Fin 2) ℚ →+* K)

/-- The constant term of the product with a series, the coefficients being mapped to a field. -/
def constantTerm (r : MvPowerSeries (Fin 2) (Laurent ℚ n)) : Laurent K n →ₗ[K] K :=
  Finsupp.linearCombination K (fun a => κ (seriesCoeff (-a) r)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

/-- The constant term on a monomial. -/
theorem constantTerm_mon (r : MvPowerSeries (Fin 2) (Laurent ℚ n)) (a : Exponent n) :
    constantTerm κ r (mon a) = κ (seriesCoeff (-a) r) := by
  simp [constantTerm, mon]

/-- Equality of linear maps on Laurent polynomials is tested on monomials. -/
theorem linearMap_ext_mon {M : Type*} [AddCommMonoid M] [Module K M] {F G : Laurent K n →ₗ[K] M}
    (h : ∀ a, F (mon a) = G (mon a)) : F = G := by
  refine LinearMap.ext fun f => ?_
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single a x =>
    rw [show (AddMonoidAlgebra.single a x : Laurent K n) = x • mon a by simp [mon], map_smul,
      map_smul, h]

/-- A factor of the series may be moved to the polynomial. -/
theorem constantTerm_mul (s : MvPowerSeries (Fin 2) ℚ) (c : Exponent n)
    (r : MvPowerSeries (Fin 2) (Laurent ℚ n)) (f : Laurent K n) :
    constantTerm κ ((1 - map (algebraMap ℚ (Laurent ℚ n)) s * C (mon c)) * r) f =
      constantTerm κ r ((1 - κ s • mon c) * f) := by
  refine LinearMap.congr_fun (g := constantTerm κ r ∘ₗ LinearMap.mulLeft K (1 - κ s • mon c))
    (linearMap_ext_mon fun a => ?_) f
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, sub_mul, one_mul, sub_mul, one_mul,
    smul_mul_assoc, mon_mul, map_sub, map_smul, constantTerm_mon, constantTerm_mon,
    constantTerm_mon, map_sub, map_sub, mul_assoc, seriesCoeff_map_mul, seriesCoeff_C_mon_mul,
    neg_sub_left, map_mul, smul_eq_mul]

/-- Several factors of the series may be moved to the polynomial. -/
theorem constantTerm_prod_mul {ι : Type*} (T : Finset ι) (s : ι → MvPowerSeries (Fin 2) ℚ)
    (c : ι → Exponent n) (r : MvPowerSeries (Fin 2) (Laurent ℚ n)) (f : Laurent K n) :
    constantTerm κ ((∏ i ∈ T, (1 - map (algebraMap ℚ (Laurent ℚ n)) (s i) * C (mon (c i)))) * r) f =
      constantTerm κ r ((∏ i ∈ T, (1 - κ (s i) • mon (c i))) * f) := by
  classical
  induction T using Finset.induction_on generalizing f with
  | empty => simp
  | insert i T hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, mul_assoc, constantTerm_mul, ih,
      mul_left_comm, mul_assoc]

variable {κ}

/-- The substitution `X_(j+1) ↦ q X_(j+1)` under the constant term with a series that goes to itself
under this substitution after `X ↦ X⁻¹`. -/
theorem constantTerm_scaleCoord (hq : κ (X 0) = q) {j : Fin (n + 1)}
    {r : MvPowerSeries (Fin 2) (Laurent ℚ n)}
    (h : (r, r) ∈ substitutionGraph (AddEquiv.neg _) (Pi.evalAddMonoidHom _ j)) (f : Laurent K n) :
    constantTerm κ r (scaleCoord q j f) = constantTerm κ r (invertVars f) := by
  refine LinearMap.congr_fun (f := constantTerm κ r ∘ₗ (scaleCoord q j).toLinearMap)
    (g := constantTerm κ r ∘ₗ (invertVars (K := K) (n := n)).toLinearMap)
    (linearMap_ext_mon fun a => ?_) f
  have hs : scaleCoord q j (mon a : Laurent K n) = ((q ^ a j : Kˣ) : K) • mon a := by
    simp [scaleCoord, mon]
  have ha : (q : K) ^ (-a j).toNat * κ (seriesCoeff a r) =
      (q : K) ^ (a j).toNat * κ (seriesCoeff (-a) r) := by
    simpa [hq] using congrArg κ (h a)
  have hw : ((q ^ a j : Kˣ) : K) * (q : K) ^ (-a j).toNat = (q : K) ^ (a j).toNat := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
      ← zpow_natCast, ← zpow_add]
    congr 2
    omega
  refine mul_left_cancel₀ (pow_ne_zero (-a j).toNat q.ne_zero) ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    AlgEquiv.toLinearMap_apply, hs, map_smul, invertVars_mon, constantTerm_mon, constantTerm_mon,
    neg_neg, ha, ← hw, smul_eq_mul]
  ring

/-- The Macdonald operator under the constant term. -/
theorem constantTerm_macdonaldOperator_mul (hv : κ (X 1) = v)
    (ε : MvPowerSeries (Fin 2) (Laurent ℚ n)) {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f)
    (h : Laurent K n) :
    constantTerm κ ((∏ p ∈ Finset.univ.offDiag, (1 - C (mon (rootExponent p)))) * ε)
        (macdonaldOperator n q v f * h) =
      ∑ j, constantTerm κ ((∏ p ∈ Finset.univ.offDiag,
        (1 - X 1 ^ (2 * if p.1 = j then 1 else 0) * C (mon (rootExponent p)))) * ε)
          (scaleCoord q j f * h) := by
  have h1 := fun s : Fin (n + 1) × Fin (n + 1) → ℕ =>
    constantTerm_prod_mul κ Finset.univ.offDiag (fun p => X 1 ^ (2 * s p)) rootExponent ε
  simp only [map_pow, MvPowerSeries.map_X] at h1
  have h2 := h1 fun _ => 0
  simp only [mul_zero, pow_zero, one_mul, one_smul] at h2
  rw [h2, ← mul_assoc, prod_mul_macdonaldOperator hf, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h1 (fun p => if p.1 = j then 1 else 0), mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun p _ => ?_
  split_ifs <;> simp [hv]

/-- **The Macdonald operator is self-adjoint** for the constant term with the density. -/
theorem constantTerm_macdonaldOperator (hq : κ (X 0) = q) (hv : κ (X 1) = v)
    {ε : MvPowerSeries (Fin 2) (Laurent ℚ n)}
    (hε : ∀ j, ((∏ p ∈ Finset.univ.offDiag,
        (1 - X 1 ^ (2 * if p.1 = j then 1 else 0) * C (mon (rootExponent p)))) * ε,
      (∏ p ∈ Finset.univ.offDiag,
        (1 - X 1 ^ (2 * if p.1 = j then 1 else 0) * C (mon (rootExponent p)))) * ε) ∈
          substitutionGraph (AddEquiv.neg _) (Pi.evalAddMonoidHom _ j))
    {f g : Laurent K n} (hf : ∀ i, simpleSwap i f = f) (hg : ∀ i, simpleSwap i g = g) :
    constantTerm κ ((∏ p ∈ Finset.univ.offDiag, (1 - C (mon (rootExponent p)))) * ε)
        (macdonaldOperator n q v f * invertVars g) =
      constantTerm κ ((∏ p ∈ Finset.univ.offDiag, (1 - C (mon (rootExponent p)))) * ε)
        (macdonaldOperator n q v g * invertVars f) := by
  rw [constantTerm_macdonaldOperator_mul hv ε hf, constantTerm_macdonaldOperator_mul hv ε hg]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : scaleCoord q j (invertVars (scaleCoord q j g)) = invertVars g :=
    AddMonoidAlgebra.ext (Finsupp.ext fun b => by
      rw [coeff_scaleCoord, coeff_invertVars, coeff_invertVars, coeff_scaleCoord, ← mul_assoc,
        ← Units.val_mul, ← zpow_add]
      simp)
  rw [← hs, ← map_mul, constantTerm_scaleCoord hq (hε j), map_mul, invertVars_invertVars,
    mul_comm (invertVars f)]

end DAHA.TypeA

end
