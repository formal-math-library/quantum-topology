/-
The forms of an integrable module: divided powers of the `E_i`, vectors of negative weight.
-/
import Canon.Lemmas.Crystal.Global.Invariant
import Canon.Lemmas.QuantumGroup.KBinomial
import Canon.Lemmas.QuantumGroup.Integrality
import Canon.Lemmas.Crystal.Loop.Polarization
import Canon.Lemmas.Crystal.GlobalBasis

/-!
# The rational form of `V(λ)` and the operators `E_i`

Let `V_A` be the rational form `U_A⁻ • v_λ` of the integrable module `V(λ)`, `A = ℚ[q, q⁻¹]`.

## Main results

* `QuantumGroup.IntegrableModule.RootForm.dividedPower_opE_mul_dividedPower_opF`: the commutation formula
  `E_i^(r) F_i^(s) = ∑_t F_i^(s-t) [K_i; 2t - r - s choose t] E_i^(r-t)` on `V(λ)`.
* `QuantumGroup.IntegrableModule.RootForm.dividedPower_opE_mem_dividedPowerSpan`: for every subring `S`
  of `ℚ(q)` that contains `q` and `q⁻¹`, the form `U_S⁻ • v_λ` of `V(λ)` is stable under the
  divided powers `E_i^(s)`.
* `QuantumGroup.IntegrableModule.RootForm.dividedPower_opE_mem_rationalForm`: the case of `V_A`.
* `QuantumGroup.IntegrableModule.RootForm.rationalForm_le_span_inter_weightSpace`: `V_A` is spanned by
  its weight vectors.
* `QuantumGroup.IntegrableModule.RootForm.mem_lowerForm_of_weight_neg`: a vector of `V_A` on which `K_i`
  acts as `q_i ^ (-k)`, `k ≥ 1`, lies in `∑_{s ≥ k} F_i^(s) V_A`.  The proof is by induction on
  the order of nilpotency of `F_i` on the vector, from the identity
  `F_i^(k) E_i^(k) x = ∑_{t ≤ k} [k choose t] E_i^(k-t) F_i^(k-t) x`, whose term `t = k` is `x`.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open scoped Pointwise

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-! ### The relations of quantum `sl₂` among the operators `E_i`, `F_i`, `K_i` of `V(λ)` -/

/-- `q_i = q ^ d_i` is not a root of unity. -/
theorem qUnit_pow_ne_one (i : I) (m : ℕ) (hm : m ≠ 0) :
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ m ≠ 1 := by
  have h := LusztigAlgebraB.mk0_X_pow_zpow_ne_one C i (m : ℤ) (by exact_mod_cast hm)
  rwa [zpow_natCast] at h

/-- `K_i K_i⁻¹ = 1` as operators of `V(λ)`. -/
theorem opK_mul_opKInv (i : I) : opK C n i * opKInv C n i = 1 :=
  LinearMap.ext fun x => opK_opKInv C n i x

/-- `K_i⁻¹ K_i = 1` as operators of `V(λ)`. -/
theorem opKInv_mul_opK (i : I) : opKInv C n i * opK C n i = 1 :=
  LinearMap.ext fun x => opKInv_opK C n i x

/-- `K_i E_i = q_i² E_i K_i` as operators of `V(λ)`. -/
theorem opK_mul_opE (i : I) :
    opK C n i * opE C n i =
      ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^
        (2 : ℤ) • (opE C n i * opK C n i) := by
  refine LinearMap.ext fun x => ?_
  rw [Module.End.mul_apply, opK_opE, LinearMap.smul_apply, Module.End.mul_apply]
  congr 1
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, zpow_ofNat, ← pow_mul, mul_comm]

/-- `K_i F_i = q_i⁻² F_i K_i` as operators of `V(λ)`. -/
theorem opK_mul_opF (i : I) :
    opK C n i * opF C n i =
      ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^
        (-2 : ℤ) • (opF C n i * opK C n i) := by
  refine LinearMap.ext fun x => ?_
  rw [Module.End.mul_apply, opK_opF, LinearMap.smul_apply, Module.End.mul_apply]
  congr 1
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, zpow_neg, zpow_ofNat, ← pow_mul, mul_comm]

/-- `E_i F_i - F_i E_i = (K_i - K_i⁻¹) / (q_i - q_i⁻¹)` as operators of `V(λ)`. -/
theorem opE_mul_opF_sub (i : I) :
    opE C n i * opF C n i - opF C n i * opE C n i =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i : (RatFunc ℚ)ˣ) :
          RatFunc ℚ) -
        ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i : (RatFunc ℚ)ˣ) :
          RatFunc ℚ)⁻¹)⁻¹ • (opK C n i - opKInv C n i) := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, opE_opF_sub_eq,
    LinearMap.smul_apply, LinearMap.sub_apply, Units.val_pow_eq_pow_val, Units.val_mk0]

/-- The commutation formula for divided powers on `V(λ)`:
`E_i^(r) F_i^(s) = ∑_t F_i^(s-t) [K_i; 2t - r - s choose t] E_i^(r-t)`. -/
theorem dividedPower_opE_mul_dividedPower_opF (i : I) (r s : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opE C n i) r *
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i) s =
      ∑ t ∈ Finset.range (min r s + 1),
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i)
            (s - t) *
          kBinom (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opK C n i)
            (opKInv C n i) (2 * t - r - s) t *
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opE C n i)
            (r - t) :=
  KBinomial.dividedPower_mul_dividedPower (qUnit_pow_ne_one C i) (opK_mul_opKInv C n i)
    (opKInv_mul_opK C n i) (opK_mul_opE C n i) (opK_mul_opF C n i) (opE_mul_opF_sub C n i) r s

/-! ### Eigenvalues of `K_i` -/

/-- If `K_i` acts on `x` as `q_i ^ a`, it acts on `E_i ^ p x` as `q_i ^ (a + 2 p)`. -/
theorem opK_opE_pow_of_eigen (i : I) (a : ℤ) (p : ℕ) (x : IntegrableModule.RootForm C n)
    (hx : opK C n i x =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ a : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) • x) :
    opK C n i ((opE C n i ^ p) x) =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (a + 2 * p) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) • (opE C n i ^ p) x := by
  induction p with
  | zero => simpa using hx
  | succ p ih =>
    rw [pow_succ', Module.End.mul_apply, opK_opE_of_eigen C n i _ _ ih]
    congr 3
    push_cast
    ring

/-- If `K_i` acts on `x` as `q_i ^ a`, it acts on `E_i^(p) x` as `q_i ^ (a + 2 p)`. -/
theorem opK_dividedPower_opE_of_eigen (i : I) (a : ℤ) (p : ℕ) (x : IntegrableModule.RootForm C n)
    (hx : opK C n i x =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ a : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) • x) :
    opK C n i (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opE C n i) p x) =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (a + 2 * p) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opE C n i) p x := by
  rw [dividedPower_eq_inv_smul, LinearMap.smul_apply, map_smul,
    opK_opE_pow_of_eigen C n i a p x hx, smul_comm]

/-- If `K_i` acts on `x` as `q_i ^ a`, then `K_i⁻¹` acts on `x` as `q_i ^ (-a)`. -/
theorem opKInv_of_eigen (i : I) (a : ℤ) (x : IntegrableModule.RootForm C n)
    (hx : opK C n i x =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ a : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) • x) :
    opKInv C n i x =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (-a) : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) • x := by
  have h := congrArg (opKInv C n i) hx
  rw [opKInv_opK, map_smul] at h
  conv_rhs => rw [h]
  rw [smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]

/-- A vector of weight `λ - ν` is an eigenvector of `K_i` for the eigenvalue
`q_i ^ ⟨h_i, λ - ν⟩`. -/
theorem opK_eigen_of_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n ν) :
    opK C n i x =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^
        ((n i : ℤ) - ν.sum fun j k => (k : ℤ) * C.cartan i j) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • x := by
  rw [opK_of_mem_weightSpace C n i hx, LusztigAlgebraB.val_mk0_X_pow_zpow]
  congr 2
  rw [mul_sub, Finsupp.mul_sum]
  congr 1
  refine Finsupp.sum_congr fun j _ => ?_
  rw [CartanDatum.pairing]
  ring

/-! ### The forms over a subring and the elements `[K_i; c choose t]` -/

section Form

variable {R₀ : Type*} [CommRing R₀] {_ : Algebra R₀ (RatFunc ℚ)} (S : Subalgebra R₀ (RatFunc ℚ))
  (hX : (RatFunc.X : RatFunc ℚ) ∈ S) (hX' : (RatFunc.X : RatFunc ℚ)⁻¹ ∈ S)

include hX in
/-- `q_i = q ^ d_i` lies in every subalgebra of `ℚ(q)` that contains `q`. -/
theorem qUnit_mem_of_mem (i : I) :
    ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈
      S := by
  rw [Units.val_pow_eq_pow_val, Units.val_mk0]
  exact pow_mem hX _

include hX' in
/-- `q_i⁻¹` lies in every subalgebra of `ℚ(q)` that contains `q⁻¹`. -/
theorem qUnit_inv_mem_of_mem (i : I) :
    (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)⁻¹ : (RatFunc ℚ)ˣ) :
      RatFunc ℚ) ∈ S := by
  rw [← inv_pow, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0]
  exact pow_mem hX' _

include hX hX' in
/-- The scalar by which `[K_i; c choose t]` acts on an eigenvector of `K_i` lies in every
subalgebra of `ℚ(q)` that contains `q` and `q⁻¹`. -/
theorem prod_qInt_mem_of_mem (i : I) (m : ℤ) (t : ℕ) :
    ∏ j ∈ Finset.range t,
        (qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ((j : ℤ) + 1))⁻¹ *
          qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (m - j) ∈ S := by
  rw [KBinomial.prod_qInt_eq_ite (qUnit_pow_ne_one C i)]
  split_ifs
  · exact qBinomial_mem _ _ (qUnit_mem_of_mem C S hX i) (qUnit_inv_mem_of_mem C S hX' i) _ _
  · exact mul_mem (pow_mem (neg_mem (one_mem _)) _)
      (qBinomial_mem _ _ (qUnit_mem_of_mem C S hX i) (qUnit_inv_mem_of_mem C S hX' i) _ _)

include hX hX' in
/-- On an eigenvector `z` of `K_i` for the eigenvalue `q_i ^ a`, the element `[K_i; c choose t]`
acts as an element of every subalgebra of `ℚ(q)` that contains `q` and `q⁻¹`. -/
theorem exists_kBinom_apply_eq_of_mem (i : I) (c : ℤ) (t : ℕ) {a : ℤ} {z : IntegrableModule.RootForm C n}
    (hK : opK C n i z =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ a : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) • z) :
    ∃ b ∈ S,
      kBinom (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opK C n i)
        (opKInv C n i) c t z = b • z := by
  refine ⟨_, prod_qInt_mem_of_mem C S hX hX' i (a + c) t, ?_⟩
  have hK' := opKInv_of_eigen C n i a z hK
  rw [Units.val_zpow_eq_zpow_val] at hK hK'
  exact KBinomial.kBinom_smul_eq (K := opK C n i) (K' := opKInv C n i) (qUnit_pow_ne_one C i) a
    hK hK' c t

end Form

/-- `q_i = q ^ d_i` is a Laurent polynomial in `q`. -/
theorem qUnit_mem_laurentSubalgebra (i : I) :
    ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈
      laurentSubalgebra ℚ ℚ :=
  qUnit_mem_of_mem C _ (X_mem_laurentSubalgebra ℚ) i

/-- `q_i⁻¹` is a Laurent polynomial in `q`. -/
theorem qUnit_inv_mem_laurentSubalgebra (i : I) :
    (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)⁻¹ : (RatFunc ℚ)ˣ) :
      RatFunc ℚ) ∈ laurentSubalgebra ℚ ℚ :=
  qUnit_inv_mem_of_mem C _ (inv_X_mem_laurentSubalgebra ℚ) i

/-! ### The forms of `V(λ)` are stable under the divided powers of `E_i` -/

/-- The divided power of the operator `F_j` of `V(λ)` is the action of `θ_j^(m)`. -/
theorem dividedPower_opF_apply (j : I) (m : ℕ) (x : IntegrableModule.RootForm C n) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j) (opF C n j) m x =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j)
        (LusztigAlgebraB.theta C j) m • x := by
  rw [← dividedPowerInt_opF_apply, Crystal.dividedPowerInt_natCast, dividedPower_eq_inv_smul]

/-- The divided powers of `E_i` kill the highest weight vector. -/
theorem dividedPower_opE_vector (i : I) (s : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opE C n i) s
      (vector C n) = if s = 0 then vector C n else 0 := by
  cases s with
  | zero => rw [dividedPower_zero, Module.End.one_apply, if_pos rfl]
  | succ s =>
    rw [dividedPower_eq_inv_smul, LinearMap.smul_apply, pow_succ, Module.End.mul_apply,
      opE_vector, map_zero, smul_zero, if_neg (Nat.succ_ne_zero s)]

/-- The divided powers of `E_i` and of `F_j` commute on `V(λ)` for `j ≠ i`. -/
theorem commute_dividedPower_opE_dividedPower_opF {i j : I} (h : j ≠ i) (s m : ℕ) :
    Commute
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opE C n i) s)
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j) (opF C n j)
        m) := by
  have h0 : Commute (opE C n i) (opF C n j) := LinearMap.ext fun x => opE_opF_of_ne C n h x
  rw [dividedPower_eq_inv_smul, dividedPower_eq_inv_smul]
  exact ((h0.pow_pow s m).smul_left _).smul_right _

section Form

variable {R₀ : Type*} [CommRing R₀] {_ : Algebra R₀ (RatFunc ℚ)} (S : Subalgebra R₀ (RatFunc ℚ))
  (hX : (RatFunc.X : RatFunc ℚ) ∈ S) (hX' : (RatFunc.X : RatFunc ℚ)⁻¹ ∈ S)

include hX hX' in
/-- If all divided powers `E_i^(s)` map a weight vector `y` into the `S`-form of `V(λ)`, they
map `θ_j^(m) • y` into it. -/
theorem dividedPower_opE_dividedPower_theta_smul_mem_dividedPowerSpan (i j : I) (m : ℕ)
    {ν : I →₀ ℕ} {y : IntegrableModule.RootForm C n} (hy : y ∈ weightSpace C n ν)
    (h : ∀ s : ℕ, dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opE C n i) s y ∈ dividedPowerSpan C n S) (s : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opE C n i) s
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j)
          (LusztigAlgebraB.theta C j) m • y) ∈ dividedPowerSpan C n S := by
  have hstable : ∀ (k : ℕ) {z : IntegrableModule.RootForm C n}, z ∈ dividedPowerSpan C n S →
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j)
        (LusztigAlgebraB.theta C j) k • z ∈ dividedPowerSpan C n S := fun k z hz =>
    smul_mem_dividedPowerSpan C n _ (LusztigAlgebraB.dividedPower_theta_mem_integralForm C _ j k) hz
  rw [← dividedPower_opF_apply, ← Module.End.mul_apply]
  by_cases hji : j = i
  · subst hji
    rw [dividedPower_opE_mul_dividedPower_opF, LinearMap.sum_apply]
    refine sum_mem fun t _ => ?_
    rw [Module.End.mul_apply, Module.End.mul_apply]
    obtain ⟨b, hb, e⟩ := exists_kBinom_apply_eq_of_mem C n S hX hX' j (2 * t - s - m) t
      (opK_dividedPower_opE_of_eigen C n j _ (s - t) y (opK_eigen_of_mem_weightSpace C n j hy))
    rw [e, map_smul, dividedPower_opF_apply]
    exact Submodule.smul_mem _ (⟨b, hb⟩ : S) (hstable _ (h (s - t)))
  · rw [(commute_dividedPower_opE_dividedPower_opF C n hji s m).eq, Module.End.mul_apply,
      dividedPower_opF_apply]
    exact hstable _ (h s)

include hX hX' in
/-- The `S`-form of `V(λ)` is spanned over `S` by weight vectors that all divided powers of
`E_i` map into the `S`-form. -/
theorem dividedPowerSpan_le_span_weightVectors (i : I) :
    dividedPowerSpan C n S ≤ Submodule.span S
      {y | (∃ ν : I →₀ ℕ, y ∈ weightSpace C n ν) ∧ ∀ s : ℕ,
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opE C n i) s
          y ∈ dividedPowerSpan C n S} := by
  set W := Submodule.span S
    {y | (∃ ν : I →₀ ℕ, y ∈ weightSpace C n ν) ∧ ∀ s : ℕ,
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opE C n i) s
        y ∈ dividedPowerSpan C n S} with hW
  have hb : ∀ (j : I) (m : ℕ), ∀ x ∈ W,
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j)
        (LusztigAlgebraB.theta C j) m • x ∈ W := by
    intro j m x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨ν, hν⟩, hy2⟩ := hy
      exact Submodule.subset_span ⟨⟨_, dividedPower_theta_smul_mem_weightSpace C n j m hν⟩,
        dividedPower_opE_dividedPower_theta_smul_mem_dividedPowerSpan C n S hX hX' i j m hν hy2⟩
    | zero => rw [smul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ a hx
  have hc : ∀ P ∈ LusztigAlgebraB.dividedPowerSubalgebra C S, ∀ x ∈ W, P • x ∈ W := by
    intro P hP
    induction hP using Algebra.adjoin_induction with
    | mem P hP =>
      obtain ⟨j, m, rfl⟩ := hP
      exact hb j m
    | algebraMap a =>
      intro x hx
      have e : algebraMap S (LusztigAlgebraB C) a • x = a • x := by
        rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
      rw [e]
      exact Submodule.smul_mem _ a hx
    | add P Q _ _ hP hQ =>
      intro x hx
      rw [add_smul]
      exact add_mem (hP x hx) (hQ x hx)
    | mul P Q _ _ hP hQ =>
      intro x hx
      rw [mul_smul]
      exact hP _ (hQ x hx)
  have hd : vector C n ∈ W := by
    refine Submodule.subset_span ⟨⟨0, vector_mem_weightSpace C n⟩, fun s => ?_⟩
    rw [dividedPower_opE_vector]
    split_ifs
    · exact vector_mem_dividedPowerSpan C n _
    · exact zero_mem _
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨P, hP, rfl⟩
  exact hc P hP _ hd

include hX hX' in
/-- **The forms of `V(λ)` are stable under the divided powers of `E_i`**: over every subalgebra
`S` of `ℚ(q)` that contains `q` and `q⁻¹`, the `S`-form `U_S⁻ • v_λ` is mapped into itself by
all `E_i^(s)`. -/
theorem dividedPower_opE_mem_dividedPowerSpan (i : I) (s : ℕ) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ dividedPowerSpan C n S) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opE C n i) s x ∈
      dividedPowerSpan C n S := by
  have hx' := dividedPowerSpan_le_span_weightVectors C n S hX hX' i hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact hy.2 s
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    have e : a • x = (a : RatFunc ℚ) • x := rfl
    rw [e, map_smul]
    exact Submodule.smul_mem _ a hx

end Form

/-- **The rational form of `V(λ)` is stable under the divided powers of `E_i`.** -/
theorem dividedPower_opE_mem_rationalForm (i : I) (s : ℕ) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ rationalForm C n) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opE C n i) s x ∈
      rationalForm C n :=
  dividedPower_opE_mem_dividedPowerSpan C n _ (X_mem_laurentSubalgebra ℚ)
    (inv_X_mem_laurentSubalgebra ℚ) i s hx

/-- The rational form of `V(λ)` is spanned over `ℚ[q, q⁻¹]` by its weight vectors. -/
theorem rationalForm_le_span_inter_weightSpace :
    rationalForm C n ≤ Submodule.span (laurentSubalgebra ℚ ℚ)
      {y | y ∈ rationalForm C n ∧ ∃ ν : I →₀ ℕ, y ∈ weightSpace C n ν} := by
  classical
  by_cases hI : Nonempty I
  · obtain ⟨i⟩ := hI
    refine (dividedPowerSpan_le_span_weightVectors C n _ (X_mem_laurentSubalgebra ℚ)
      (inv_X_mem_laurentSubalgebra ℚ) i).trans (Submodule.span_mono ?_)
    rintro y ⟨hν, hy⟩
    have h0 := hy 0
    rw [dividedPower_zero, Module.End.one_apply] at h0
    exact ⟨h0, hν⟩
  · intro x hx
    rw [not_nonempty_iff] at hI
    have h := iSup_weightSpace C n
    rw [iSup_unique] at h
    exact Submodule.subset_span
      ⟨hx, default, by rw [show weightSpace C n default = ⊤ from h]; trivial⟩

/-! ### Vectors of negative weight -/

/-- The commutation formula for divided powers on `V(λ)`, with `F_i` on the left:
`F_i^(r) E_i^(s) = ∑_t E_i^(s-t) [K_i⁻¹; 2t - r - s choose t] F_i^(r-t)`. -/
theorem dividedPower_opF_mul_dividedPower_opE (i : I) (r s : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i) r *
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opE C n i) s =
      ∑ t ∈ Finset.range (min r s + 1),
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opE C n i)
            (s - t) *
          kBinom (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opKInv C n i)
            (opK C n i) (2 * t - r - s) t *
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i)
            (r - t) := by
  refine KBinomial.dividedPower_mul_dividedPower (qUnit_pow_ne_one C i) (opKInv_mul_opK C n i)
    (opK_mul_opKInv C n i)
    (KBinomial.K'_mul_F (opK_mul_opKInv C n i) (opKInv_mul_opK C n i) (opK_mul_opF C n i))
    (KBinomial.K'_mul_E (opK_mul_opKInv C n i) (opKInv_mul_opK C n i) (opK_mul_opE C n i))
    ?_ r s
  rw [← neg_sub (opE C n i * opF C n i), opE_mul_opF_sub, ← smul_neg, neg_sub]

/-- If `K_i` acts on `x` as `q_i ^ a`, it acts on `F_i ^ p x` as `q_i ^ (a - 2 p)`. -/
theorem opK_opF_pow_of_eigen (i : I) (a : ℤ) (p : ℕ) (x : IntegrableModule.RootForm C n)
    (hx : opK C n i x =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ a : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) • x) :
    opK C n i ((opF C n i ^ p) x) =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (a - 2 * p) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) • (opF C n i ^ p) x := by
  induction p with
  | zero => simpa using hx
  | succ p ih =>
    rw [pow_succ', Module.End.mul_apply, opK_opF_of_eigen C n i _ _ ih]
    congr 3
    push_cast
    ring

/-- If `K_i` acts on `x` as `q_i ^ a`, it acts on `F_i^(p) x` as `q_i ^ (a - 2 p)`. -/
theorem opK_dividedPower_opF_of_eigen (i : I) (a : ℤ) (p : ℕ) (x : IntegrableModule.RootForm C n)
    (hx : opK C n i x =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ a : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) • x) :
    opK C n i (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opF C n i) p x) =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (a - 2 * p) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opF C n i) p x := by
  rw [dividedPower_eq_inv_smul, LinearMap.smul_apply, map_smul,
    opK_opF_pow_of_eigen C n i a p x hx, smul_comm]

/-- The elements `[K_i; c choose t]` map the rational form of `V(λ)` into itself. -/
theorem kBinom_apply_mem_rationalForm (i : I) (c : ℤ) (t : ℕ) {z : IntegrableModule.RootForm C n}
    (hz : z ∈ rationalForm C n) :
    kBinom (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opK C n i)
      (opKInv C n i) c t z ∈ rationalForm C n := by
  have hz' := rationalForm_le_span_inter_weightSpace C n hz
  clear hz
  induction hz' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨hy1, ν, hν⟩ := hy
    obtain ⟨b, hb, e⟩ := exists_kBinom_apply_eq_of_mem C n _ (X_mem_laurentSubalgebra ℚ)
      (inv_X_mem_laurentSubalgebra ℚ) i c t (opK_eigen_of_mem_weightSpace C n i hν)
    rw [e]
    exact Submodule.smul_mem _ (⟨b, hb⟩ : laurentSubalgebra ℚ ℚ) hy1
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    have e : a • x = (a : RatFunc ℚ) • x := rfl
    rw [e, map_smul]
    exact Submodule.smul_mem _ a hx

/-- The forms `Σ_{s ≥ c} F_i^(s) V_A` decrease with `c`. -/
theorem lowerForm_anti (i : I) {c c' : ℕ} (h : c ≤ c') : lowerForm C n i c' ≤ lowerForm C n i c :=
  Submodule.span_mono (by
    rintro _ ⟨s, hs, y, hy, rfl⟩
    exact ⟨s, h.trans hs, y, hy, rfl⟩)

/-- `θ_i^(s) • y` lies in `Σ_{s ≥ c} F_i^(s) V_A` for `s ≥ c` and `y` in the rational form. -/
theorem dividedPower_theta_smul_mem_lowerForm (i : I) {c s : ℕ} (h : c ≤ s)
    {y : IntegrableModule.RootForm C n} (hy : y ∈ rationalForm C n) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (LusztigAlgebraB.theta C i) s • y ∈ lowerForm C n i c :=
  Submodule.subset_span ⟨s, h, y, hy, rfl⟩

/-- `E_i^(j)` maps `Σ_{s ≥ c + j} F_i^(s) V_A` into `Σ_{s ≥ c} F_i^(s) V_A`. -/
theorem dividedPower_opE_mem_lowerForm (i : I) (j c : ℕ) {z : IntegrableModule.RootForm C n}
    (hz : z ∈ lowerForm C n i (c + j)) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opE C n i) j z ∈
      lowerForm C n i c := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, w, hw, rfl⟩ := hx
    rw [← dividedPower_opF_apply, ← Module.End.mul_apply, dividedPower_opE_mul_dividedPower_opF,
      LinearMap.sum_apply]
    refine sum_mem fun u hu => ?_
    rw [Module.End.mul_apply, Module.End.mul_apply, dividedPower_opF_apply]
    have hu' := Finset.mem_range.mp hu
    exact dividedPower_theta_smul_mem_lowerForm C n i (by omega)
      (kBinom_apply_mem_rationalForm C n i _ _ (dividedPower_opE_mem_rationalForm C n i _ hw))
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    have e : a • x = (a : RatFunc ℚ) • x := rfl
    rw [e, map_smul]
    exact Submodule.smul_mem _ a hx

/-- On a vector `x` on which `K_i` acts as `q_i ^ (-k)`, the element
`[K_i⁻¹; 2t - 2k choose t]` acts on `F_i^(k-t) x` as the Gaussian binomial coefficient
`[k choose t]`. -/
theorem kBinom_opKInv_dividedPower_opF_apply (i : I) {k t : ℕ} (ht : t ≤ k)
    {x : IntegrableModule.RootForm C n}
    (hw : opK C n i x =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (-(k : ℤ)) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) • x) :
    kBinom (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opKInv C n i)
        (opK C n i) (2 * t - k - k) t
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i)
          (k - t) x) =
      qBinomial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) k t •
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i)
          (k - t) x := by
  have hK := opK_dividedPower_opF_of_eigen C n i _ (k - t) x hw
  have hK' := opKInv_of_eigen C n i _ _ hK
  have e1 : -(k : ℤ) - 2 * ((k - t : ℕ) : ℤ) = -((k : ℤ) + 2 * ((k : ℤ) - t)) := by
    push_cast [Nat.cast_sub ht]
    ring
  rw [e1] at hK hK'
  rw [neg_neg] at hK'
  rw [Units.val_zpow_eq_zpow_val] at hK hK'
  have e := KBinomial.kBinom_smul_eq (K := opKInv C n i) (K' := opK C n i)
    (qUnit_pow_ne_one C i) _ hK' hK (2 * t - k - k) t
  rw [Module.End.smul_def] at e
  rw [e, ← KBinomial.prod_qInt_eq_qBinomial (qUnit_pow_ne_one C i) k t]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 2
  ring

/-- On a vector `x` on which `K_i` acts as `q_i ^ (-k)`:
`F_i^(k) E_i^(k) x = ∑_{t ≤ k} [k choose t] E_i^(k-t) F_i^(k-t) x`. -/
theorem dividedPower_opF_dividedPower_opE_apply (i : I) {k : ℕ} {x : IntegrableModule.RootForm C n}
    (hw : opK C n i x =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (-(k : ℤ)) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) • x) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i) k
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opE C n i) k
          x) =
      ∑ t ∈ Finset.range (k + 1),
        qBinomial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) k t •
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opE C n i)
            (k - t)
            (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
              (opF C n i) (k - t) x) := by
  rw [← Module.End.mul_apply, dividedPower_opF_mul_dividedPower_opE, LinearMap.sum_apply, min_self]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  rw [Module.End.mul_apply, Module.End.mul_apply,
    kBinom_opKInv_dividedPower_opF_apply C n i ht' hw, map_smul]

/-- **Vectors of negative weight.**  A vector of the rational form of `V(λ)` on which `K_i`
acts as `q_i ^ (-k)`, `k ≥ 1`, is a combination over `ℚ[q, q⁻¹]` of vectors `F_i^(s) y` with
`s ≥ k` and `y` in the rational form. -/
theorem mem_lowerForm_of_weight_neg (i : I) {k : ℕ} (hk : 1 ≤ k) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ rationalForm C n)
    (hw : opK C n i x =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (-(k : ℤ)) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) • x) :
    x ∈ lowerForm C n i k := by
  obtain ⟨d, hd⟩ := exists_opF_pow_eq_zero C n i x
  induction d generalizing k x with
  | zero =>
    rw [pow_zero, Module.End.one_apply] at hd
    rw [hd]
    exact zero_mem _
  | succ d ih =>
    have key := dividedPower_opF_dividedPower_opE_apply C n i hw
    rw [Finset.sum_range_succ] at key
    simp only [Nat.sub_self, dividedPower_zero, Module.End.one_apply, qBinomial_self,
      one_smul] at key
    have e : x = dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opF C n i) k
          (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (opE C n i) k x) -
        ∑ t ∈ Finset.range k,
          qBinomial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) k t •
            dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
              (opE C n i) (k - t)
              (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
                (opF C n i) (k - t) x) := by
      rw [key, add_sub_cancel_left]
    rw [e]
    refine sub_mem ?_ (sum_mem fun t ht => ?_)
    · rw [dividedPower_opF_apply]
      exact dividedPower_theta_smul_mem_lowerForm C n i le_rfl
        (dividedPower_opE_mem_rationalForm C n i k hx)
    · have ht' : t < k := Finset.mem_range.mp ht
      have hz : dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opF C n i) (k - t) x ∈ lowerForm C n i (k + 2 * (k - t)) := by
        refine ih (k := k + 2 * (k - t)) (by omega) ?_ ?_ ?_
        · rw [dividedPower_opF_apply]
          exact smul_mem_dividedPowerSpan C n _
            (LusztigAlgebraB.dividedPower_theta_mem_integralForm C _ i _) hx
        · have h1 := opK_dividedPower_opF_of_eigen C n i _ (k - t) x hw
          rw [h1]
          congr 3
          push_cast
          ring
        · rw [dividedPower_eq_inv_smul, LinearMap.smul_apply, map_smul, ← Module.End.mul_apply,
            ← pow_add]
          have e2 : d + (k - t) = (k - t - 1) + (d + 1) := by omega
          rw [e2, pow_add, Module.End.mul_apply, hd, map_zero, smul_zero]
      have h2 := dividedPower_opE_mem_lowerForm C n i (k - t) (k + (k - t))
        (by rwa [show k + (k - t) + (k - t) = k + 2 * (k - t) by ring])
      exact Submodule.smul_mem _
        (⟨_, qBinomial_mem _ _ (qUnit_mem_laurentSubalgebra C i)
          (qUnit_inv_mem_laurentSubalgebra C i) k t⟩ : laurentSubalgebra ℚ ℚ)
        (lowerForm_anti C n i (Nat.le_add_right _ _) h2)

/-- The same for a vector of weight `λ - ξ` with `⟨h_i, λ - ξ⟩ = -k`, `k ≥ 1`. -/
theorem mem_lowerForm_of_mem_weightSpace (i : I) {k : ℕ} (hk : 1 ≤ k) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ rationalForm C n) {ξ : I →₀ ℕ} (hxξ : x ∈ weightSpace C n ξ)
    (hw : (n i : ℤ) - ξ.sum (fun j c => (c : ℤ) * C.cartan i j) = -(k : ℤ)) :
    x ∈ lowerForm C n i k := by
  refine mem_lowerForm_of_weight_neg C n i hk hx ?_
  rw [← hw]
  exact opK_eigen_of_mem_weightSpace C n i hxξ

end IntegrableModule.RootForm

end QuantumGroup
