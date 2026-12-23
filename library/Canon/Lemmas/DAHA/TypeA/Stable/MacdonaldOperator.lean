/-
The Macdonald operator and the product of all variables.
-/
import Canon.Lemmas.DAHA.TypeA.MacdonaldYInverse
import Canon.Lemmas.DAHA.TypeA.Stable.RaisedFamilies

/-!
# The Macdonald operator and the product of all variables

## Main results

* `DAHA.TypeA.shift_leadingProd_all`: `π` multiplies the product by `q⁻¹`.
* `DAHA.TypeA.macdonaldOperator_leadingProd_mul`: `D` passes the product of all variables up to
  the factor `q`.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {q v : Kˣ}

/-- The shift multiplies the product of all variables by `q⁻¹`. -/
theorem shift_leadingProd_all (q : Kˣ) :
    scaledShift q 1 (leadingProd K n (n + 1)) = (↑q⁻¹ : K) • leadingProd K n (n + 1) := by
  rw [leadingProd, Finset.prod_range_succ, map_mul, shift_laurentVar q le_rfl, if_pos rfl,
    Algebra.smul_def]
  have h := laurentVar_mul_shift_leadingProd (K := K) q (le_refl n)
  rw [← Finset.prod_range_succ, ← leadingProd, ← leadingProd]
  linear_combination algebraMap K (Laurent K n) (↑q⁻¹ : K) * h

/-- A `Y` on a multiple of the product of all variables. -/
theorem polynomialRep_y_leadingProd_mul {k : ℕ} (hk : k ≤ n) (g : Laurent K n) :
    scaledRep n q 1 v (y k : (ScaledAlgebra n q 1 v)ˣ) (leadingProd K n (n + 1) * g) =
      (↑q⁻¹ : K) • (leadingProd K n (n + 1) *
        scaledRep n q 1 v (y k : (ScaledAlgebra n q 1 v)ˣ) g) := by
  have hT : ∀ i : Fin n, simpleSwap i (leadingProd K n (n + 1)) = leadingProd K n (n + 1) :=
    fun i => simpleSwap_leadingProd le_rfl (by have := i.2; omega)
  induction k generalizing g with
  | zero =>
    obtain ⟨-, hp, -⟩ := polynomialRep_units n q 1 v
    have hπ : ∀ x : Laurent K n,
        scaledRep n q 1 v (piUnit : (ScaledAlgebra n q 1 v)ˣ) x = scaledShift q 1 x :=
      fun x => LinearMap.congr_fun (congrArg Units.val hp) x
    have hd : ∀ m, m ≤ n → ∀ x : Laurent K n,
        scaledRep n q 1 v (Words.down tUnit m : (ScaledAlgebra n q 1 v)ˣ)
            (leadingProd K n (n + 1) * x) =
          leadingProd K n (n + 1) *
            scaledRep n q 1 v (Words.down tUnit m : (ScaledAlgebra n q 1 v)ˣ) x := fun m => by
      induction m with
      | zero => intro _ x; simp [Words.down]
      | succ m ih =>
        intro hm x
        simp only [Words.down, Units.val_mul, map_mul, Module.End.mul_apply,
          polynomialRep_tUnit_apply, ih (by omega), heckeUnit_apply v (show m < n by omega),
          demazureLusztig_mul v _ (hT _)]
    simp only [y, Units.val_mul, map_mul, Module.End.mul_apply, hd n le_rfl, hπ,
      shift_leadingProd_all, smul_mul_assoc]
  | succ k ih =>
    simp only [y, Units.val_mul, map_mul, Module.End.mul_apply, polynomialRep_tUnit_inv_apply,
      heckeUnit_inv_apply v (show k < n by omega), demazureLusztig_mul v _ (hT _),
      ← mul_smul_comm, ← mul_sub]
    rw [ih (by omega), map_smul, demazureLusztig_mul v _ (hT _), smul_comm _ (↑q⁻¹ : K),
      ← smul_sub, ← mul_smul_comm ((v : K) - ↑v⁻¹), ← mul_sub, mul_smul_comm (↑q⁻¹ : K)]

/-- The Macdonald operator passes the product of all variables up to the factor `q`. -/
theorem macdonaldOperator_leadingProd_mul (g : Laurent K n) :
    macdonaldOperator n q v (leadingProd K n (n + 1) * g) =
      (q : K) • (leadingProd K n (n + 1) * macdonaldOperator n q v g) := by
  simp only [macdonaldOperator_eq, LinearMap.smul_apply, LinearMap.sum_apply, mul_smul_comm,
    Finset.mul_sum, Finset.smul_sum, smul_comm (q : K) ((v ^ n : Kˣ) : K)]
  refine Finset.sum_congr rfl fun k hk => congrArg _ ?_
  rw [Finset.mem_range] at hk
  set Y : (ScaledAlgebra n q 1 v)ˣ := y k
  have h := polynomialRep_y_leadingProd_mul (q := q) (v := v) (show k ≤ n by omega)
    (scaledRep n q 1 v (↑Y⁻¹ : ScaledAlgebra n q 1 v) g)
  rw [← Module.End.mul_apply (scaledRep n q 1 v (Y : ScaledAlgebra n q 1 v)), ← map_mul,
    Units.mul_inv, map_one, Module.End.one_apply] at h
  have h' := congrArg (scaledRep n q 1 v (↑Y⁻¹ : ScaledAlgebra n q 1 v)) h
  rw [← Module.End.mul_apply (scaledRep n q 1 v (↑Y⁻¹ : ScaledAlgebra n q 1 v)), ← map_mul,
    Units.inv_mul, map_one, Module.End.one_apply, map_smul] at h'
  rw [h', smul_smul, Units.mul_inv, one_smul]

end DAHA.TypeA
