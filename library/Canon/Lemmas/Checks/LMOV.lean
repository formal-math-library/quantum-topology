/-
The functions of Labastida, Mariño, Ooguri and Vafa in the form of Liu and Peng.
-/
import Canon.Lemmas.LMOV.Families
import Canon.Lemmas.LMOV.GenusSeries
import Canon.Lemmas.PowerSeries.LogOf
import Canon.Lemmas.SymmetricFunction.CompleteFunctions
import Canon.Lemmas.SymmetricFunction.PowerSumDual

/-!
# The functions of Labastida, Mariño, Ooguri and Vafa in the source's form

The definitions of `Canon.LMOV.Basic` are written with an exponential, with power sums, with a sum
over all tuples and with the factor `z²` on the left.  Here they are brought to the form of the
source: the free energy is a logarithm, the products `∏ s_(A^α)((x^α)^d)` are those of the Schur
polynomials in the variables `(x^α_j)^d`, the sum over `B` runs over the tuples with
`|B^α| = |A^α|`, and the expansion in the genus has the powers `z^(2g-2)`.

## Main results

* `Checks.LMOV.isFreeEnergyFamily_iff_log`: the free energy `F = log Z`.
* `Checks.LMOV.aeval_schurProduct_mul`: the products of Schur functions, in finitely many variables.
* `Checks.LMOV.isBPSFamily_iff_sum`: the functions `P_B` through the sum over `|B^α| = |A^α|`.
* `Checks.LMOV.isBPSNumbers_iff`: the expansion in the genus.
-/

noncomputable section

open Finset Homfly LMOV SymmetricFunction

namespace Checks.LMOV

variable {k : ℕ}

/-- The exponential of the logarithm of a series with constant term `1` is that series. -/
theorem exp_subst_log_subst {σ : Type*} {Z : MvPowerSeries σ AQField}
    (hZ : MvPowerSeries.constantCoeff Z = 1) :
    (PowerSeries.exp AQField).subst ((PowerSeries.log AQField).subst (Z - 1)) = Z := by
  have hs : PowerSeries.HasSubst (Z - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp [hZ])
  have h := PowerSeries.exp_subst_logOf (A := AQField) (f := 1 + PowerSeries.X) (by simp)
  rw [PowerSeries.logOf_one_add_X] at h
  rw [← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log hs, h,
    PowerSeries.subst_add hs, PowerSeries.subst_X hs, ← PowerSeries.coe_substAlgHom hs, map_one,
    add_sub_cancel]

/-- **The free energy is the logarithm of the generating series.** -/
theorem isFreeEnergyFamily_iff_log {W f : (Fin k → YoungDiagram) → AQField}
    (hW : W (fun _ => ⊥) = 1) :
    IsFreeEnergyFamily W f ↔ f (fun _ => ⊥) = 0 ∧
      (PowerSeries.log AQField).subst (partitionFunction W - 1) = plethysticSum f := by
  have hZ : MvPowerSeries.constantCoeff (partitionFunction W) = 1 := by
    rw [constantCoeff_partitionFunction, hW]
  refine and_congr_right fun hf => ⟨fun h => ?_, fun h => ?_⟩
  · refine QuiverSeries.exp_subst_injective ?_ (constantCoeff_plethysticSum hf) ?_
    · exact PowerSeries.constantCoeff_subst_eq_zero (by simp [hZ]) _ PowerSeries.constantCoeff_log
    · rw [exp_subst_log_subst hZ, h]
  · rw [← h, exp_subst_log_subst hZ]

/-- **The products of Schur functions.**  In finitely many variables `x^α` the product of the
families is `∏ s_(A^α)((x^α)^d)`, each factor being the quotient of two alternants in the `d`-th
powers of the variables. -/
theorem aeval_schurProduct_mul {C : Type*} [CommRing C] [Algebra AQField C] {N d : ℕ} (hd : 0 < d)
    (x : Fin k → Fin N → C) (A : Fin k → YoungDiagram) (hA : ∀ i, (A i).colLen 0 ≤ N) :
    MvPolynomial.aeval (fun m : Fin k × ℕ => ∑ a, x m.1 a ^ (m.2 + 1)) (schurProduct d A) *
        ∏ i, Matrix.det (Matrix.of fun r j : Fin N => (x i j ^ d) ^ (N - 1 - (r : ℕ))) =
      ∏ i, Matrix.det
        (Matrix.of fun r j : Fin N => (x i j ^ d) ^ ((A i).rowLen r + (N - 1 - (r : ℕ)))) := by
  let : Algebra ℚ C := ((algebraMap AQField C).comp (algebraMap ℚ AQField)).toAlgebra
  set ev : MvPolynomial (Fin k × ℕ) AQField →ₐ[AQField] C :=
    MvPolynomial.aeval fun m : Fin k × ℕ => ∑ a, x m.1 a ^ (m.2 + 1) with hev
  rw [schurProduct, map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  let φ : MvPolynomial ℕ ℚ →+* C := ev.toRingHom.comp
    (specializePowerSum fun j => (MvPolynomial.X (i, d * j - 1) :
      MvPolynomial (Fin k × ℕ) AQField)).toRingHom
  have hφ : ∀ m, φ (MvPolynomial.X m) =
      JacobiTrudi.completeHom (fun j => x i j ^ d) (m + 1) := by
    intro m
    change ev.toRingHom (specializePowerSum _ (MvPolynomial.X m)) = _
    rw [specializePowerSum, MvPolynomial.aeval_X, ringHom_completeOfPowerSum,
      completeHom_eq_completeOfPowerSum]
    refine completeOfPowerSum_congr (fun j hj => ?_) _
    change ev (MvPolynomial.X (i, d * j - 1)) = _
    rw [hev, MvPolynomial.aeval_X]
    refine sum_congr rfl fun a _ => ?_
    rw [← pow_mul, Nat.sub_add_cancel (Nat.mul_pos hd hj)]
  change φ (schur ℚ (A i)) * _ = _
  rw [JacobiTrudi.map_schur φ (JacobiTrudi.completeHom_zero _) hφ (A i) (hA i)]
  exact JacobiTrudi.jtDet_completeHom_mul_alternant _ fun r : Fin N => (A i).rowLen r

/-- **The functions `P_B`.**  The sum runs over the tuples `B` with `|B^α| = |A^α|`. -/
theorem isBPSFamily_iff_sum {f P : (Fin k → YoungDiagram) → AQField} :
    IsBPSFamily f P ↔ P (fun _ => ⊥) = 0 ∧ ∀ A : Fin k → YoungDiagram, A ≠ (fun _ => ⊥) →
      f A = ∑ B ∈ tuplesOfSize fun i => (A i).card, P B * ∏ i, transitionCoefficient (A i) (B i) :=
  and_congr_right fun _ => forall₂_congr fun A _ => by rw [finsum_transition]

/-- **The expansion in the genus** for finitely many nonzero numbers. -/
theorem isBPSNumbers_iff {P : AQField} {N : ℕ × ℤ →₀ ℚ} :
    IsBPSNumbers P N ↔ P = N.sum fun gj c => algebraMap ℚ AQField c *
      (((AQField.q⁻¹ : AQFieldˣ) : AQField) - (AQField.q : AQField)) ^ (2 * (gj.1 : ℤ) - 2) *
        ((AQField.a ^ gj.2 : AQFieldˣ) : AQField) := by
  have hz' : (((AQField.q⁻¹ : AQFieldˣ) : AQField) - (AQField.q : AQField)) = -genusVariable := by
    rw [genusVariable, neg_sub]
  have hz : genusVariable ≠ 0 := by
    have h := cycleFactor_ne_zero (Finsupp.single 0 1)
    rw [cycleFactor, Finsupp.prod_single_index (by simp), zero_add, pow_one, pow_one, pow_one,
      hz'] at h
    exact neg_ne_zero.1 (right_ne_zero_of_mul h)
  rw [isBPSNumbers_iff_sum, ← eq_div_iff (pow_ne_zero 2 hz), Finsupp.sum, Finsupp.sum, sum_div, hz']
  refine Eq.congr_right (sum_congr rfl fun gj _ => ?_)
  have he : (-genusVariable) ^ (2 * (gj.1 : ℤ) - 2) =
      genusVariable ^ (2 * gj.1) / genusVariable ^ 2 := by
    rw [Even.neg_zpow ⟨(gj.1 : ℤ) - 1, by ring⟩, zpow_sub₀ hz]
    norm_cast
  rw [he]
  ring

end Checks.LMOV
