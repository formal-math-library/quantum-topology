/-
Kashiwara's operators on the integrable highest weight modules of a quantum group: lemmas.
-/
import Canon.Crystal.KashiwaraModule
import Canon.Lemmas.QuantumGroup.IntegrableOperator
import Canon.Lemmas.Crystal.StringLattice
import Canon.Lemmas.Crystal.StringShift
import Canon.Lemmas.QuantumGroup.DividedPower

/-!
# Lemmas on Kashiwara's operators on `V(λ)`

Let `V(λ) = QuantumGroup.IntegrableModule.RootForm C n` be the integrable highest weight module with
`⟨h_i, λ⟩ = n i`, and let `f̃_i = kashiwaraF C n i`, `ẽ_i = kashiwaraE C n i` be Kashiwara's
operators on it.  Write `θ_i^(m)` for the divided power
`dividedPowerB (q ^ d i) (theta C i) m`, with `q` the unit `RatFunc.X` of `ℚ(q)`.

* The string recipe of the definition is the generic one of `Canon.Crystal.StringShift`
  (`dividedF_eq`, `stringShift_eq`, `kashiwaraF_eq`, `kashiwaraE_eq`).
* Values along a string: if `E_i u = 0` and `K_i u = q_i ^ l • u`, then
  `f̃_i (θ_i^(m) • u) = θ_i^(m+1) • u` for `m ≤ l` and `ẽ_i (θ_i^(m+1) • u) = θ_i^(m) • u` for
  `m + 1 ≤ l`, and `ẽ_i u = 0` (`kashiwaraF_dividedPower_smul`,
  `kashiwaraE_dividedPower_succ_smul`, `kashiwaraE_apply_of_opE_eq_zero`).
* The string through the highest weight vector: `f̃_i ^ k v_λ = θ_i^(k) • v_λ`, which is nonzero
  exactly for `k ≤ n i` (`kashiwaraF_pow_vector`, `kashiwaraF_pow_vector_eq_zero`,
  `kashiwaraF_pow_vector_ne_zero`), and `ẽ_i` undoes `f̃_i` on it.
* The operators `f̃_i`, `ẽ_i` are not the generators `F_i`, `E_i` (`kashiwaraF_ne_opF`,
  `kashiwaraE_ne_opE`).
* Uniqueness: `f̃_i` and `ẽ_i` are the only operators with these values (`eq_kashiwaraF`,
  `eq_kashiwaraE`), and `E_i` is the only operator with `E_i v_λ = 0` and the commutation
  relations with the `θ_j` (`eq_opE`).
* Weights: the vectors of weight `λ - ν` are combinations of vectors `θ_i^(m) • u` of strings
  whose heads `u` are weight vectors (`weightSpace_le_span_weightStrings`); hence `f̃_i` maps the
  weight `λ - ν` to the weight `λ - ν - α_i`, and `ẽ_i` maps it back and kills the weight spaces
  in which `α_i` does not occur (`kashiwaraF_mem_weightSpace`, `kashiwaraE_mem_weightSpace`,
  `kashiwaraE_eq_zero_of_mem_weightSpace`).
-/

namespace Crystal

open QuantumGroup

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {v : Kˣ} {E F T : Module.End K V}

/-- A vector `x` of negative weight with `F (E x) = 0` vanishes, when `F` is locally nilpotent. -/
theorem eq_zero_of_lower_raise_eq_zero_of_neg (hv : ∀ m : ℤ, m ≠ 0 → v ^ m ≠ 1)
    (hTF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x →
      T (F x) = ((v ^ (m - 2) : Kˣ) : K) • F x)
    (hEF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x → E (F x) - F (E x) = qInt v m • x)
    (hF : ∀ x : V, ∃ N : ℕ, (F ^ N) x = 0)
    {m : ℤ} (hm : m < 0) {x : V} (hx : T x = ((v ^ m : Kˣ) : K) • x) (hFE : F (E x) = 0) :
    x = 0 := by
  obtain ⟨N, hN⟩ := hF x
  induction N with
  | zero => simpa using hN
  | succ N ih =>
    apply ih
    have h := raise_pow_lower_succ hTF hEF hx N
    rw [hN, map_zero, pow_succ, Module.End.mul_apply, hFE, map_zero, zero_add] at h
    have hc : qInt v ((N : ℤ) + 1) * qInt v (m - N) ≠ 0 :=
      mul_ne_zero (qInt_ne_zero_of_not_root hv (by omega)) (qInt_ne_zero_of_not_root hv (by omega))
    exact (smul_eq_zero.mp h.symm).resolve_left hc

/-- If `F (E x) = 0` for a weight vector `x`, then `E x = 0`, when `E` and `F` are locally
nilpotent: the image of `E` contains no nonzero vector killed by `F`. -/
theorem raise_eq_zero_of_lower_raise_eq_zero (hv : ∀ m : ℤ, m ≠ 0 → v ^ m ≠ 1)
    (hTE : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x →
      T (E x) = ((v ^ (m + 2) : Kˣ) : K) • E x)
    (hTF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x →
      T (F x) = ((v ^ (m - 2) : Kˣ) : K) • F x)
    (hEF : ∀ (m : ℤ) (x : V), T x = ((v ^ m : Kˣ) : K) • x → E (F x) - F (E x) = qInt v m • x)
    (hE : ∀ x : V, ∃ N : ℕ, (E ^ N) x = 0) (hF : ∀ x : V, ∃ N : ℕ, (F ^ N) x = 0)
    {m : ℤ} {x : V} (hx : T x = ((v ^ m : Kˣ) : K) • x) (hFE : F (E x) = 0) : E x = 0 := by
  rcases lt_or_ge m 0 with hm | hm
  · rw [eq_zero_of_lower_raise_eq_zero_of_neg hv hTF hEF hF hm hx hFE, map_zero]
  · refine eq_zero_of_raise_eq_zero_of_neg (v := v⁻¹) (E := F) (F := E) (T := T) ?_ ?_ ?_ hE
      (m := -(m + 2)) (by omega) ?_ hFE
    · intro k hk h
      rw [inv_zpow'] at h
      exact hv (-k) (neg_ne_zero.mpr hk) h
    · intro k y hy
      rw [inv_zpow'] at hy ⊢
      have h := hTE (-k) y hy
      rwa [show -k + 2 = -(k - 2) by ring] at h
    · intro k y hy
      rw [inv_zpow'] at hy
      have h := hEF (-k) y hy
      rw [qInt_neg, neg_smul] at h
      rw [qInt_inv, ← neg_sub, h, neg_neg]
    · rw [inv_zpow', neg_neg]
      exact hTE m x hx

/-- When the string decomposition holds, the shift by `d` maps the string sum of a family
`(u_n)` to its string sum shifted by `d`. -/
theorem stringShift_comp_stringSum (w : Kˣ) (H : ℕ → Submodule K V) (f : Module.End K V)
    (hbij : Function.Bijective (stringSum w H f 0)) (d : ℤ) :
    stringShift w H f d ∘ₗ stringSum w H f 0 = stringSum w H f d := by
  refine LinearMap.ext fun x => ?_
  unfold stringShift
  rw [dif_pos hbij, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact congrArg _ ((LinearEquiv.ofBijective (stringSum w H f 0) hbij).symm_apply_apply x)

end Crystal

namespace QuantumGroup

/-- The quantum integers `[m]`, `m ≥ 2`, at a positive power of the indeterminate of `ℚ(q)` are
not `1`. -/
theorem qInt_X_pow_ne_one {d : ℕ} (hd : 0 < d) {m : ℕ} (hm : 2 ≤ m) :
    qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ d) (m : ℤ) ≠ 1 := by
  intro h
  have h1 := sub_inv_mul_qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ d) (m : ℤ)
  rw [h, mul_one, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val,
    Units.val_inv_eq_inv_val] at h1
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0] at h1
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  have hx : (RatFunc.X : RatFunc ℚ) ^ d ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have key : (((RatFunc.X : RatFunc ℚ) ^ d) ^ (r + 1) - 1) *
      (((RatFunc.X : RatFunc ℚ) ^ d) ^ (r + 3) + 1) = 0 := by
    generalize (RatFunc.X : RatFunc ℚ) ^ d = x at h1 hx
    field_simp at h1
    have key' : x * ((x ^ (r + 1) - 1) * (x ^ (r + 3) + 1)) = 0 := by
      linear_combination (-1 : RatFunc ℚ) * h1
    exact (mul_eq_zero.mp key').resolve_left hx
  rcases mul_eq_zero.mp key with h2 | h2
  · rw [sub_eq_zero, ← pow_mul] at h2
    exact LusztigFree.X_pow_ne_one (Nat.mul_ne_zero hd.ne' (Nat.succ_ne_zero r)) h2
  · have h3 : ((RatFunc.X : RatFunc ℚ) ^ d) ^ (r + 3) = -1 := eq_neg_of_add_eq_zero_left h2
    have h4 : (RatFunc.X : RatFunc ℚ) ^ (d * (r + 3) * 2) = 1 := by
      rw [pow_mul, pow_mul, h3]
      norm_num
    exact LusztigFree.X_pow_ne_one
      (Nat.mul_ne_zero (Nat.mul_ne_zero hd.ne' (by omega)) two_ne_zero) h4

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-! ### The string recipe of the definition -/

/-- In the module structure of `V(λ)` over the quantum group, the generator `E_i` acts by the
operator `opE C n i`. -/
theorem toEnd_E (i : I) :
    Uq.toEnd (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n) (Uq.E _ _ (RootDatum.rootLattice C) i) = opE C n i := by
  refine LinearMap.ext fun x => ?_
  change rep C n (RootDatum.rootLattice C) (rootWeight_root C n) _ x = _
  rw [rep_E]

/-- In the module structure of `V(λ)` over the quantum group, the generator `F_i` acts by the
operator `opF C n i`. -/
theorem toEnd_F (i : I) :
    Uq.toEnd (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n) (Uq.F _ _ (RootDatum.rootLattice C) i) = opF C n i := by
  refine LinearMap.ext fun x => ?_
  change rep C n (RootDatum.rootLattice C) (rootWeight_root C n) _ x = _
  rw [rep_F]

/-- In the module structure of `V(λ)` over the quantum group, the generator `K_i` of the simple
root `α_i` acts by the operator `opK C n i`. -/
theorem toEnd_K_root (i : I) :
    Uq.toEnd (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
        (IntegrableModule.RootForm C n)
        (Uq.K _ _ (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) = opK C n i := by
  refine LinearMap.ext fun x => ?_
  change rep C n (RootDatum.rootLattice C) (rootWeight_root C n) _ x = _
  rw [rep_K_root]

/-- The divided power `F_i^(m) = F_i ^ m / [m]_(q_i)!` of the operator `F_i` on `V(λ)`, for an
integer exponent `m`; it is zero when `m` is negative. -/
noncomputable def dividedF (i : I) (m : ℤ) : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n) :=
  Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
    (opF C n i) m

/-- The heads of the `i`-strings of `V(λ)` of length at least `m`: the span of the vectors `u`
with `E_i u = 0` on which `K_i` acts as `q_i ^ l` for some `l ≥ m`. -/
noncomputable def stringHead (i : I) (m : ℕ) : Submodule (RatFunc ℚ) (IntegrableModule.RootForm C n) :=
  Crystal.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
    (opE C n i) (opK C n i) m

/-- The linear map `(u_m) ↦ ∑ m, F_i^(m+d) u_m` from the direct sum of the spaces of heads of
`i`-strings of `V(λ)` to `V(λ)`. -/
noncomputable def stringSum (i : I) (d : ℤ) :
    (DirectSum ℕ fun m => stringHead C n i m) →ₗ[RatFunc ℚ] IntegrableModule.RootForm C n :=
  Crystal.stringSum (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
    (Crystal.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opE C n i) (opK C n i))
    (opF C n i) d

/-- The shift by `d` along the `i`-strings of `V(λ)`, for the operators `E_i`, `F_i`, `K_i`. -/
noncomputable def stringShift (i : I) (d : ℤ) : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n) :=
  Crystal.stringShift (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
    (Crystal.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opE C n i) (opK C n i))
    (opF C n i) d

/-- The divided power `F_i^(m)` on `V(λ)` is the one of the generic string construction. -/
theorem dividedF_eq (i : I) (m : ℤ) :
    dividedF C n i m =
      Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opF C n i) m :=
  rfl

/-- The shift along the strings of `V(λ)` is the one of the generic string construction. -/
theorem stringShift_eq (i : I) (d : ℤ) :
    stringShift C n i d =
      Crystal.stringShift (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (Crystal.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opE C n i) (opK C n i))
        (opF C n i) d :=
  rfl

/-- The shift along the `i`-strings of the module `V(λ)` over the quantum group is the shift of
the generic string construction for the operators `E_i`, `F_i`, `K_i` of `V(λ)`. -/
theorem uq_stringShift_eq (i : I) (d : ℤ) :
    Uq.stringShift (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i d =
      Crystal.stringShift (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (Crystal.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opE C n i) (opK C n i))
        (opF C n i) d := by
  rw [← toEnd_E C n i, ← toEnd_F C n i, ← toEnd_K_root C n i]
  rfl

/-- `f̃_i` is the shift by `1` of the generic string construction. -/
theorem kashiwaraF_eq (i : I) :
    kashiwaraF C n i =
      Crystal.stringShift (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (Crystal.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opE C n i) (opK C n i))
        (opF C n i) 1 :=
  uq_stringShift_eq C n i 1

/-- `ẽ_i` is the shift by `-1` of the generic string construction. -/
theorem kashiwaraE_eq (i : I) :
    kashiwaraE C n i =
      Crystal.stringShift (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (Crystal.stringHead (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opE C n i) (opK C n i))
        (opF C n i) (-1) :=
  uq_stringShift_eq C n i (-1)

/-- The operator `f̃` of the theory of quantum `sl₂`, for the operators `E_i`, `F_i`, `K_i` of
`V(λ)`, is Kashiwara's operator `f̃_i` of `V(λ)`. -/
theorem lowerTilde_eq (i : I) :
    Crystal.lowerTilde (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opE C n i) (opF C n i) (opK C n i) = kashiwaraF C n i :=
  (kashiwaraF_eq C n i).symm

/-- The operator `ẽ` of the theory of quantum `sl₂`, for the operators `E_i`, `F_i`, `K_i` of
`V(λ)`, is Kashiwara's operator `ẽ_i` of `V(λ)`. -/
theorem raiseTilde_eq (i : I) :
    Crystal.raiseTilde (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (opE C n i) (opF C n i) (opK C n i) = kashiwaraE C n i :=
  (kashiwaraE_eq C n i).symm

/-! ### Divided powers on `V(λ)` -/

/-- On `V(λ)` the divided power `F_i^(m)` of the operator `F_i` is the action of the divided
power `θ_i^(m)` of `f`. -/
theorem dividedPowerInt_opF_apply (i : I) (m : ℕ) (x : IntegrableModule.RootForm C n) :
    Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opF C n i) (m : ℤ) x =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) m • x := by
  rw [Crystal.dividedPowerInt_natCast, LinearMap.smul_apply, opF_pow_apply,
    dividedPower_eq_inv_smul, smul_assoc]

/-- The eigenvalue `q ^ (d_i l)` of `K_i` is the `l`-th power of the unit `q_i = q ^ d_i`. -/
theorem X_pow_mul_eq_val_zpow (i : I) (l : ℕ) :
    (RatFunc.X : RatFunc ℚ) ^ (C.d i * l) =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (l : ℤ) : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) := by
  rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_mk0, pow_mul]

/-! ### Values along a string -/

/-- `f̃_i` on a vector of a string: if `E_i u = 0` and `K_i u = q_i ^ l • u` with `m ≤ l`, then
`f̃_i (F_i^(m) u) = F_i^(m+1) u`. -/
theorem kashiwaraF_dividedPower_smul (i : I) {m l : ℕ} (hml : m ≤ l) {u : IntegrableModule.RootForm C n}
    (hE : opE C n i u = 0)
    (hK : opK C n i u = ((RatFunc.X : RatFunc ℚ) ^ (C.d i * l)) • u) :
    kashiwaraF C n i
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) m • u) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) (m + 1) • u := by
  rw [X_pow_mul_eq_val_zpow] at hK
  have h := stringShift_dividedPowerInt_apply C n i 1 hml hE hK
  rw [dividedPowerInt_opF_apply] at h
  have e : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [e, dividedPowerInt_opF_apply] at h
  rw [kashiwaraF_eq]
  exact h

/-- `ẽ_i` on a vector of a string: if `E_i u = 0` and `K_i u = q_i ^ l • u` with `m + 1 ≤ l`,
then `ẽ_i (F_i^(m+1) u) = F_i^(m) u`. -/
theorem kashiwaraE_dividedPower_succ_smul (i : I) {m l : ℕ} (hml : m + 1 ≤ l)
    {u : IntegrableModule.RootForm C n} (hE : opE C n i u = 0)
    (hK : opK C n i u = ((RatFunc.X : RatFunc ℚ) ^ (C.d i * l)) • u) :
    kashiwaraE C n i
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) (m + 1) • u) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) m • u := by
  rw [X_pow_mul_eq_val_zpow] at hK
  have h := stringShift_dividedPowerInt_apply C n i (-1) hml hE hK
  rw [dividedPowerInt_opF_apply] at h
  have e : ((m + 1 : ℕ) : ℤ) + -1 = (m : ℤ) := by push_cast; ring
  rw [e, dividedPowerInt_opF_apply] at h
  rw [kashiwaraE_eq]
  exact h

/-- `ẽ_i` kills the heads of the strings: the vectors `u` with `E_i u = 0` on which `K_i` acts as
`q_i ^ l`, `l ≥ 0`. -/
theorem kashiwaraE_apply_of_opE_eq_zero (i : I) {l : ℕ} {u : IntegrableModule.RootForm C n}
    (hE : opE C n i u = 0)
    (hK : opK C n i u = ((RatFunc.X : RatFunc ℚ) ^ (C.d i * l)) • u) :
    kashiwaraE C n i u = 0 := by
  rw [X_pow_mul_eq_val_zpow] at hK
  have h := stringShift_dividedPowerInt_apply C n i (-1) (Nat.zero_le l) hE hK
  rw [Nat.cast_zero, Crystal.dividedPowerInt_zero, Module.End.one_apply, zero_add,
    Crystal.dividedPowerInt_of_neg _ _ (by norm_num), LinearMap.zero_apply] at h
  rw [kashiwaraE_eq]
  exact h

/-- `f̃_i` on the heads of the strings: if `E_i u = 0` and `K_i u = q_i ^ l • u`, `l ≥ 0`, then
`f̃_i u = F_i u`. -/
theorem kashiwaraF_apply_of_opE_eq_zero (i : I) {l : ℕ} {u : IntegrableModule.RootForm C n}
    (hE : opE C n i u = 0)
    (hK : opK C n i u = ((RatFunc.X : RatFunc ℚ) ^ (C.d i * l)) • u) :
    kashiwaraF C n i u = LusztigAlgebraB.theta C i • u := by
  have h := kashiwaraF_dividedPower_smul C n i (Nat.zero_le l) hE hK
  rwa [dividedPower_zero, one_smul, zero_add, dividedPower_one] at h

/-! ### The string through the highest weight vector -/

/-- `ẽ_i v_λ = 0`. -/
theorem kashiwaraE_vector (i : I) : kashiwaraE C n i (vector C n) = 0 :=
  kashiwaraE_apply_of_opE_eq_zero C n i (opE_vector C n i) (opK_vector C n i)

/-- `f̃_i v_λ = θ_i • v_λ`. -/
theorem kashiwaraF_vector (i : I) :
    kashiwaraF C n i (vector C n) = LusztigAlgebraB.theta C i • vector C n :=
  kashiwaraF_apply_of_opE_eq_zero C n i (opE_vector C n i) (opK_vector C n i)

/-- The divided power `θ_i^(k)` kills `v_λ` for `k > n i = ⟨h_i, λ⟩`. -/
theorem dividedPower_theta_smul_vector_eq_zero (i : I) {k : ℕ} (hk : n i < k) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (LusztigAlgebraB.theta C i) k • vector C n = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hk
  have e : n i + r + 1 = r + (n i + 1) := by omega
  rw [dividedPower_eq_inv_smul, smul_assoc, e, pow_add, mul_smul, theta_pow_smul_vector,
    smul_zero, smul_zero]

/-- The divided power `θ_i^(k)` does not kill `v_λ` for `k ≤ n i = ⟨h_i, λ⟩`. -/
theorem dividedPower_theta_smul_vector_ne_zero (i : I) {k : ℕ} (hk : k ≤ n i) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (LusztigAlgebraB.theta C i) k • vector C n ≠ 0 := by
  intro h
  refine theta_pow_smul_vector_ne_zero C n i hk ?_
  rw [LusztigAlgebraB.theta_pow_eq_smul_dividedPower, smul_assoc, h, smul_zero]

/-- `f̃_i ^ k v_λ = θ_i^(k) • v_λ`, the divided power, for every `k`. -/
theorem kashiwaraF_pow_vector (i : I) (k : ℕ) :
    (kashiwaraF C n i ^ k) (vector C n) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) k • vector C n := by
  induction k with
  | zero => rw [pow_zero, Module.End.one_apply, dividedPower_zero, one_smul]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    rcases Nat.lt_or_ge (n i) k with hk | hk
    · rw [dividedPower_theta_smul_vector_eq_zero C n i hk, map_zero,
        dividedPower_theta_smul_vector_eq_zero C n i (Nat.lt_succ_of_lt hk)]
    · exact kashiwaraF_dividedPower_smul C n i hk (opE_vector C n i) (opK_vector C n i)

/-- The `i`-string through `v_λ` has length `n i`: `f̃_i ^ (n i + 1) v_λ = 0`. -/
theorem kashiwaraF_pow_vector_eq_zero (i : I) :
    (kashiwaraF C n i ^ (n i + 1)) (vector C n) = 0 := by
  rw [kashiwaraF_pow_vector, dividedPower_theta_smul_vector_eq_zero C n i (Nat.lt_succ_self _)]

/-- The `i`-string through `v_λ` has length `n i`: `f̃_i ^ k v_λ ≠ 0` for `k ≤ n i`. -/
theorem kashiwaraF_pow_vector_ne_zero (i : I) {k : ℕ} (hk : k ≤ n i) :
    (kashiwaraF C n i ^ k) (vector C n) ≠ 0 := by
  rw [kashiwaraF_pow_vector]
  exact dividedPower_theta_smul_vector_ne_zero C n i hk

/-- `ẽ_i` undoes `f̃_i` along the string through `v_λ`. -/
theorem kashiwaraE_kashiwaraF_pow_vector (i : I) {k : ℕ} (hk : k < n i) :
    kashiwaraE C n i ((kashiwaraF C n i ^ (k + 1)) (vector C n)) =
      (kashiwaraF C n i ^ k) (vector C n) := by
  rw [kashiwaraF_pow_vector, kashiwaraF_pow_vector]
  exact kashiwaraE_dividedPower_succ_smul C n i hk (opE_vector C n i) (opK_vector C n i)

/-! ### Vectors `θ_j • v_λ` with `j ≠ i` -/

/-- For `j ≠ i`, `E_i` kills `θ_j • v_λ`. -/
theorem opE_theta_smul_vector_of_ne {i j : I} (h : j ≠ i) :
    opE C n i (LusztigAlgebraB.theta C j • vector C n) = 0 := by
  rw [← opF_apply, opE_opF_of_ne C n h, opE_vector, map_zero]

/-- For `j ≠ i`, `K_i` acts on `θ_j • v_λ` as `q_i ^ (n i - a i j)`, and `-a i j ≥ 0`. -/
theorem opK_theta_smul_vector_of_ne {i j : I} (h : j ≠ i) :
    opK C n i (LusztigAlgebraB.theta C j • vector C n) =
      ((RatFunc.X : RatFunc ℚ) ^ (C.d i * (n i + (-C.cartan i j).toNat))) •
        (LusztigAlgebraB.theta C j • vector C n) := by
  have hmem := theta_smul_mem_weightSpace C n j (vector_mem_weightSpace C n)
  rw [opK_of_mem_weightSpace C n i hmem, zero_add,
    Finsupp.sum_single_index (by rw [Nat.cast_zero, zero_mul]), Nat.cast_one, one_mul]
  have hnonpos : C.cartan i j ≤ 0 := C.cartan_nonpos i j (Ne.symm h)
  have e : (C.d i : ℤ) * n i - C.pairing i j =
      ((C.d i * (n i + (-C.cartan i j).toNat) : ℕ) : ℤ) := by
    rw [CartanDatum.pairing]
    push_cast
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  rw [e, zpow_natCast]

/-- For `j ≠ i`, `f̃_i (θ_j • v_λ) = θ_i θ_j • v_λ`. -/
theorem kashiwaraF_theta_smul_vector_of_ne {i j : I} (h : j ≠ i) :
    kashiwaraF C n i (LusztigAlgebraB.theta C j • vector C n) =
      (LusztigAlgebraB.theta C i * LusztigAlgebraB.theta C j) • vector C n := by
  rw [kashiwaraF_apply_of_opE_eq_zero C n i (opE_theta_smul_vector_of_ne C n h)
    (opK_theta_smul_vector_of_ne C n h), mul_smul]

/-- For `j ≠ i`, `ẽ_i (θ_j • v_λ) = 0`. -/
theorem kashiwaraE_theta_smul_vector_of_ne {i j : I} (h : j ≠ i) :
    kashiwaraE C n i (LusztigAlgebraB.theta C j • vector C n) = 0 :=
  kashiwaraE_apply_of_opE_eq_zero C n i (opE_theta_smul_vector_of_ne C n h)
    (opK_theta_smul_vector_of_ne C n h)

/-! ### Kashiwara's operators are not the generators -/

/-- `f̃_i` is not the generator `F_i`: they differ on `F_i v_λ` when `n i ≥ 2`. -/
theorem kashiwaraF_ne_opF (i : I) (hn : 2 ≤ n i) : kashiwaraF C n i ≠ opF C n i := by
  intro h
  have h1 := kashiwaraF_dividedPower_smul C n i (m := 1) (by omega) (opE_vector C n i)
    (opK_vector C n i)
  rw [h, dividedPower_one, opF_apply, ← mul_smul, ← sq,
    LusztigAlgebraB.theta_pow_eq_smul_dividedPower C i 2, smul_assoc] at h1
  have h3 : (qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) 2 - 1) •
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) 2 • vector C n) = 0 := by
    rw [sub_smul, one_smul, h1, sub_self]
  rcases smul_eq_zero.mp h3 with h4 | h4
  · rw [qFactorial_two, sub_eq_zero, ← qInt_two] at h4
    exact qInt_two_X_pow_ne_one (C.d_pos i) h4
  · exact dividedPower_theta_smul_vector_ne_zero C n i hn h4

/-- `E_i F_i v_λ = [n i]_(q_i) v_λ`. -/
theorem opE_theta_smul_vector (i : I) :
    opE C n i (LusztigAlgebraB.theta C i • vector C n) =
      qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (n i) • vector C n := by
  have h := opE_opF_sub C n i (m := n i) (x := vector C n)
    (by rw [opK_vector, X_pow_mul_eq_val_zpow])
  rwa [opE_vector, map_zero, sub_zero, opF_apply] at h

/-- `ẽ_i` is not the generator `E_i`: they differ on `F_i v_λ` when `n i ≥ 2`. -/
theorem kashiwaraE_ne_opE (i : I) (hn : 2 ≤ n i) : kashiwaraE C n i ≠ opE C n i := by
  intro h
  have h1 := kashiwaraE_dividedPower_succ_smul C n i (m := 0) (by omega) (opE_vector C n i)
    (opK_vector C n i)
  rw [h, zero_add, dividedPower_one, dividedPower_zero, one_smul, opE_theta_smul_vector] at h1
  have h3 : (qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (n i) - 1) •
      vector C n = 0 := by
    rw [sub_smul, one_smul, h1, sub_self]
  rw [smul_vector_eq_zero_iff_of_field, sub_eq_zero] at h3
  exact qInt_X_pow_ne_one (C.d_pos i) hn h3

/-! ### The coefficient of the highest weight vector -/

/-- The coefficient of `v_λ` vanishes on the image of `f̃_i`. -/
theorem counit_kashiwaraF (i : I) (x : IntegrableModule.RootForm C n) :
    counit C n (kashiwaraF C n i x) = 0 := by
  refine Crystal.string_induction _ _ _ (stringSum_bijective C n i).2
    (P := fun x => counit C n (kashiwaraF C n i x) = 0) ?_ ?_ ?_ x
  · rw [map_zero, map_zero]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy, add_zero]
  · intro m u hu
    have e : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [kashiwaraF_eq, Crystal.stringShift_apply _ _ _ (stringSum_bijective C n i) 1 m hu, e,
      dividedPowerInt_opF_apply, dividedPower_eq_inv_smul, smul_assoc, map_smul, pow_succ',
      mul_smul, counit_theta_smul, smul_zero]

/-! ### The eigenvalue of `K_i` on a weight vector -/

/-- On a vector of weight `λ - μ` the operator `K_i` acts as `q_i ^ ⟨h_i, λ - μ⟩`, where
`⟨h_i, λ - μ⟩ = n i - ∑ j, μ j * a i j`. -/
theorem opK_eq_val_zpow_of_mem_weightSpace (i : I) {μ : I →₀ ℕ} {u : IntegrableModule.RootForm C n}
    (hu : u ∈ weightSpace C n μ) :
    opK C n i u =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^
        ((n i : ℤ) - μ.sum fun j k => (k : ℤ) * C.cartan i j) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • u := by
  rw [opK_of_mem_weightSpace C n i hu]
  congr 1
  rw [Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, Units.val_mk0, ← zpow_natCast,
    ← zpow_mul]
  congr 1
  rw [mul_sub, Finsupp.mul_sum]
  congr 1
  refine Finsupp.sum_congr fun j _ => ?_
  rw [CartanDatum.pairing]
  ring

/-! ### Strings whose heads are weight vectors -/

/-- The powers of `θ_i` shift the weight: `θ_i ^ m` maps the vectors of weight `λ - μ` to
vectors of weight `λ - μ - m α_i`. -/
theorem theta_pow_smul_mem_weightSpace (i : I) (m : ℕ) {μ : I →₀ ℕ} {u : IntegrableModule.RootForm C n}
    (hu : u ∈ weightSpace C n μ) :
    LusztigAlgebraB.theta C i ^ m • u ∈ weightSpace C n (μ + Finsupp.single i m) := by
  induction m with
  | zero => rwa [pow_zero, one_smul, Finsupp.single_zero, add_zero]
  | succ m ih =>
    rw [pow_succ', mul_smul, Finsupp.single_add, ← add_assoc]
    exact theta_smul_mem_weightSpace C n i ih

/-- The divided powers of `θ_i` shift the weight: `θ_i^(m)` maps the vectors of weight `λ - μ`
to vectors of weight `λ - μ - m α_i`. -/
theorem dividedPower_theta_smul_mem_weightSpace (i : I) (m : ℕ) {μ : I →₀ ℕ}
    {u : IntegrableModule.RootForm C n} (hu : u ∈ weightSpace C n μ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (LusztigAlgebraB.theta C i) m • u ∈ weightSpace C n (μ + Finsupp.single i m) := by
  rw [dividedPower_eq_inv_smul, smul_assoc]
  exact Submodule.smul_mem _ _ (theta_pow_smul_mem_weightSpace C n i m hu)

/-- `E_i (θ_i^(m+1) • u) = [l - m]_(q_i) θ_i^(m) • u` when `E_i u = 0` and `K_i u = q_i ^ l • u`. -/
theorem opE_dividedPower_succ_smul (i : I) {l : ℤ} {u : IntegrableModule.RootForm C n}
    (hK : opK C n i u =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ l : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) • u)
    (hE : opE C n i u = 0) (m : ℕ) :
    opE C n i (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) (m + 1) • u) =
      qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (l - m) •
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) m • u) := by
  have h := Crystal.raise_pow_lower_succ (opK_opF_of_eigen C n i)
    (fun m x hx => opE_opF_sub C n i hx) hK m
  rw [hE, map_zero, zero_add, opF_pow_apply, opF_pow_apply] at h
  rw [dividedPower_eq_inv_smul, dividedPower_eq_inv_smul, smul_assoc, smul_assoc, map_smul, h,
    smul_smul, smul_smul, qFactorial_succ]
  congr 1
  have h1 := qInt_X_pow_ne_zero (C.d_pos i) m
  have h2 := qFactorial_X_pow_ne_zero (C.d_pos i) m
  field_simp

/-- A nonzero vector `θ_i^(m) • u` of a string whose head `u` is a weight vector killed by
`E_i`: the operator `K_i` acts on `u` as `q_i ^ l` for a natural number `l ≥ m`. -/
theorem exists_opK_eq_of_dividedPower_smul_ne_zero (i : I) {μ : I →₀ ℕ}
    {u : IntegrableModule.RootForm C n} (hu : u ∈ weightSpace C n μ) (hE : opE C n i u = 0) {m : ℕ}
    (h : dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (LusztigAlgebraB.theta C i) m • u ≠ 0) :
    ∃ l : ℕ, m ≤ l ∧ opK C n i u = ((RatFunc.X : RatFunc ℚ) ^ (C.d i * l)) • u := by
  have hK := opK_eq_val_zpow_of_mem_weightSpace C n i hu
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact h (smul_zero _)
  have hL : 0 ≤ (n i : ℤ) - μ.sum fun j k => (k : ℤ) * C.cartan i j := by
    by_contra hneg
    exact hu0 (Crystal.eq_zero_of_raise_eq_zero_of_neg (LusztigAlgebraB.mk0_X_pow_zpow_ne_one C i)
      (opK_opF_of_eigen C n i) (fun m x hx => opE_opF_sub C n i hx) (exists_opF_pow_eq_zero C n i)
      (not_le.mp hneg) hK hE)
  obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le hL
  rw [hl] at hK
  refine ⟨l, ?_, ?_⟩
  · by_contra hml
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.mp hml)
    have h0 := Crystal.lower_pow_succ_eq_zero (LusztigAlgebraB.mk0_X_pow_zpow_ne_one C i)
      (opK_opF_of_eigen C n i) (fun m x hx => opE_opF_sub C n i hx) (exists_opF_pow_eq_zero C n i)
      hK hE
    apply h
    have e : l + r + 1 = r + (l + 1) := by omega
    rw [dividedPower_eq_inv_smul, smul_assoc, e, pow_add, mul_smul, ← opF_pow_apply C n i (l + 1),
      h0, smul_zero, smul_zero]
  · rw [hK, X_pow_mul_eq_val_zpow]

/-- The homogeneous strings of weight `λ - ν` along `F_i`: the vectors `θ_i^(m) • u` with `u` of
weight `λ - μ`, `μ + m α_i = ν`, and `E_i u = 0`. -/
def weightStrings (i : I) (ν : I →₀ ℕ) : Set (IntegrableModule.RootForm C n) :=
  {x | ∃ (m : ℕ) (μ : I →₀ ℕ) (u : IntegrableModule.RootForm C n), μ + Finsupp.single i m = ν ∧
    u ∈ weightSpace C n μ ∧ opE C n i u = 0 ∧
    x = dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (LusztigAlgebraB.theta C i) m • u}

/-- The homogeneous strings of weight `λ - ν` are vectors of weight `λ - ν`. -/
theorem span_weightStrings_le (i : I) (ν : I →₀ ℕ) :
    Submodule.span (RatFunc ℚ) (weightStrings C n i ν) ≤ weightSpace C n ν := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨m, μ, u, hμ, hu, -, rfl⟩
  have h := dividedPower_theta_smul_mem_weightSpace C n i m hu
  rwa [hμ] at h

/-- Every combination `y` of homogeneous strings of weight `λ - ν` differs from `E_i z`, for a
combination `z` of homogeneous strings of weight `λ - ν - α_i`, by a vector killed by `F_i`. -/
theorem exists_opF_sub_opE_eq_zero (i : I) (ν : I →₀ ℕ) {y : IntegrableModule.RootForm C n}
    (hy : y ∈ Submodule.span (RatFunc ℚ) (weightStrings C n i ν)) :
    ∃ z ∈ Submodule.span (RatFunc ℚ) (weightStrings C n i (ν + Finsupp.single i 1)),
      opF C n i (y - opE C n i z) = 0 := by
  refine Submodule.span_induction
    (p := fun y _ => ∃ z ∈ Submodule.span (RatFunc ℚ)
      (weightStrings C n i (ν + Finsupp.single i 1)), opF C n i (y - opE C n i z) = 0)
    ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨m, μ, u, hμ, hu, hE, rfl⟩
    have hK := opK_eq_val_zpow_of_mem_weightSpace C n i hu
    by_cases hlm : (n i : ℤ) - (μ.sum fun j k => (k : ℤ) * C.cartan i j) = m
    · refine ⟨0, zero_mem _, ?_⟩
      rw [hlm] at hK
      have h0 := Crystal.lower_pow_succ_eq_zero (LusztigAlgebraB.mk0_X_pow_zpow_ne_one C i)
        (opK_opF_of_eigen C n i) (fun m x hx => opE_opF_sub C n i hx)
        (exists_opF_pow_eq_zero C n i) hK hE
      rw [map_zero, sub_zero, dividedPower_eq_inv_smul, smul_assoc, map_smul,
        ← opF_pow_apply C n i m, ← Module.End.mul_apply, ← pow_succ', h0, smul_zero]
    · have hq : qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          ((n i : ℤ) - (μ.sum fun j k => (k : ℤ) * C.cartan i j) - m) ≠ 0 :=
        Crystal.qInt_ne_zero_of_not_root (LusztigAlgebraB.mk0_X_pow_zpow_ne_one C i)
          (sub_ne_zero.mpr hlm)
      refine ⟨(qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          ((n i : ℤ) - (μ.sum fun j k => (k : ℤ) * C.cartan i j) - m))⁻¹ •
          (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (LusztigAlgebraB.theta C i) (m + 1) • u),
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨m + 1, μ, u, ?_, hu, hE, rfl⟩), ?_⟩
      · rw [Finsupp.single_add, ← add_assoc, hμ]
      · rw [map_smul, opE_dividedPower_succ_smul C n i hK hE, smul_smul, inv_mul_cancel₀ hq,
          one_smul, sub_self, map_zero]
  · exact ⟨0, zero_mem _, by rw [map_zero, sub_zero, map_zero]⟩
  · rintro a b _ _ ⟨za, hza, ha⟩ ⟨zb, hzb, hb⟩
    refine ⟨za + zb, add_mem hza hzb, ?_⟩
    rw [map_add, add_sub_add_comm, map_add, ha, hb, add_zero]
  · rintro c b _ ⟨zb, hzb, hb⟩
    refine ⟨c • zb, Submodule.smul_mem _ c hzb, ?_⟩
    rw [map_smul, ← smul_sub, map_smul, hb, smul_zero]

/-- The string decomposition is homogeneous: the vectors of weight `λ - ν` are combinations of
the vectors `θ_i^(m) • u` with `u` of weight `λ - μ`, `μ + m α_i = ν`, and `E_i u = 0`. -/
theorem weightSpace_le_span_weightStrings (i : I) (ν : I →₀ ℕ) :
    weightSpace C n ν ≤ Submodule.span (RatFunc ℚ) (weightStrings C n i ν) := by
  suffices h : ∀ (k : ℕ) (ν : I →₀ ℕ), ν i = k →
      weightSpace C n ν ≤ Submodule.span (RatFunc ℚ) (weightStrings C n i ν) from h (ν i) ν rfl
  intro k
  induction k with
  | zero =>
    intro ν hν x hx
    refine Submodule.subset_span ⟨0, ν, x, by simp, hx,
      opE_eq_zero_of_mem_weightSpace C n i hx hν, ?_⟩
    rw [dividedPower_zero, one_smul]
  | succ k ih =>
    intro ν hν x hx
    have hν' : ν - Finsupp.single i 1 + Finsupp.single i 1 = ν :=
      Finsupp.sub_add_single_one_cancel (by omega)
    have hk : (ν - Finsupp.single i 1 : I →₀ ℕ) i = k := by
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
      omega
    rw [← hν'] at hx
    have hy := ih _ hk (opE_mem_weightSpace C n i hx)
    obtain ⟨z, hz, hzy⟩ := exists_opF_sub_opE_eq_zero C n i _ hy
    rw [hν'] at hz hx
    have hxz : x - z ∈ weightSpace C n ν := sub_mem hx (span_weightStrings_le C n i ν hz)
    have hE : opE C n i (x - z) = 0 :=
      Crystal.raise_eq_zero_of_lower_raise_eq_zero (LusztigAlgebraB.mk0_X_pow_zpow_ne_one C i)
        (opK_opE_of_eigen C n i) (opK_opF_of_eigen C n i) (fun m x hx => opE_opF_sub C n i hx)
        (exists_opE_pow_eq_zero C n i) (exists_opF_pow_eq_zero C n i)
        (opK_eq_val_zpow_of_mem_weightSpace C n i hxz) (by rw [map_sub]; exact hzy)
    have hxz' : x - z ∈ Submodule.span (RatFunc ℚ) (weightStrings C n i ν) := by
      refine Submodule.subset_span ⟨0, ν, x - z, by simp, hxz, hE, ?_⟩
      rw [dividedPower_zero, one_smul]
    have := add_mem hxz' hz
    rwa [sub_add_cancel] at this

/-! ### Kashiwara's operators and the weight spaces -/

/-- `f̃_i` maps the vectors of weight `λ - ν` to vectors of weight `λ - ν - α_i`. -/
theorem kashiwaraF_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n ν) :
    kashiwaraF C n i x ∈ weightSpace C n (ν + Finsupp.single i 1) := by
  refine Submodule.span_induction
    (p := fun x _ => kashiwaraF C n i x ∈ weightSpace C n (ν + Finsupp.single i 1)) ?_ ?_ ?_ ?_
    (weightSpace_le_span_weightStrings C n i ν hx)
  · rintro _ ⟨m, μ, u, hμ, hu, hE, rfl⟩
    by_cases h0 : dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) m • u = 0
    · rw [h0, map_zero]
      exact zero_mem _
    · obtain ⟨l, hml, hK⟩ := exists_opK_eq_of_dividedPower_smul_ne_zero C n i hu hE h0
      rw [kashiwaraF_dividedPower_smul C n i hml hE hK]
      have h := dividedPower_theta_smul_mem_weightSpace C n i (m + 1) hu
      rwa [Finsupp.single_add, ← add_assoc, hμ] at h
  · rw [map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro a b _ hb
    rw [map_smul]
    exact Submodule.smul_mem _ a hb

/-- `ẽ_i` maps the vectors of weight `λ - ν - α_i` to vectors of weight `λ - ν`. -/
theorem kashiwaraE_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n (ν + Finsupp.single i 1)) :
    kashiwaraE C n i x ∈ weightSpace C n ν := by
  refine Submodule.span_induction
    (p := fun x _ => kashiwaraE C n i x ∈ weightSpace C n ν) ?_ ?_ ?_ ?_
    (weightSpace_le_span_weightStrings C n i _ hx)
  · rintro _ ⟨m, μ, u, hμ, hu, hE, rfl⟩
    by_cases h0 : dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) m • u = 0
    · rw [h0, map_zero]
      exact zero_mem _
    · obtain ⟨l, hml, hK⟩ := exists_opK_eq_of_dividedPower_smul_ne_zero C n i hu hE h0
      rcases m with _ | m
      · rw [dividedPower_zero, one_smul, kashiwaraE_apply_of_opE_eq_zero C n i hE hK]
        exact zero_mem _
      · rw [kashiwaraE_dividedPower_succ_smul C n i hml hE hK]
        have h := dividedPower_theta_smul_mem_weightSpace C n i m hu
        rw [Finsupp.single_add, ← add_assoc] at hμ
        rwa [add_right_cancel hμ] at h
  · rw [map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro a b _ hb
    rw [map_smul]
    exact Submodule.smul_mem _ a hb

/-- `ẽ_i` kills the vectors of weight `λ - ν` when `α_i` does not occur in `ν`. -/
theorem kashiwaraE_eq_zero_of_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n ν) (hν : ν i = 0) : kashiwaraE C n i x = 0 := by
  have hE := opE_eq_zero_of_mem_weightSpace C n i hx hν
  by_cases h0 : x = 0
  · rw [h0, map_zero]
  · have h1 : dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) 0 • x ≠ 0 := by
      rwa [dividedPower_zero, one_smul]
    obtain ⟨l, -, hK⟩ := exists_opK_eq_of_dividedPower_smul_ne_zero C n i hx hE h1
    exact kashiwaraE_apply_of_opE_eq_zero C n i hE hK

/-! ### The string decomposition and uniqueness -/

/-- The string decomposition of `V(λ)` along `F_i`, for the string sum of the definition. -/
theorem stringSum_zero_bijective (i : I) : Function.Bijective (stringSum C n i 0) :=
  stringSum_bijective C n i

/-- `f̃_i` maps the string sum of a family `(u_m)` to its string sum shifted by one. -/
theorem kashiwaraF_comp_stringSum (i : I) :
    kashiwaraF C n i ∘ₗ stringSum C n i 0 = stringSum C n i 1 := by
  rw [kashiwaraF_eq]
  exact Crystal.stringShift_comp_stringSum _ _ _ (stringSum_bijective C n i) 1

/-- `ẽ_i` maps the string sum of a family `(u_m)` to its string sum shifted by minus one. -/
theorem kashiwaraE_comp_stringSum (i : I) :
    kashiwaraE C n i ∘ₗ stringSum C n i 0 = stringSum C n i (-1) := by
  rw [kashiwaraE_eq]
  exact Crystal.stringShift_comp_stringSum _ _ _ (stringSum_bijective C n i) (-1)

/-- An operator with the values `T (F_i^(m) u) = F_i^(m+d) u` on the vectors `u` killed by `E_i`
on which `K_i` acts as `q_i ^ l`, `l ≥ m`, is the shift by `d` along the `i`-strings. -/
theorem eq_stringShift (i : I) (d : ℤ) (T : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n))
    (hT : ∀ (m l : ℕ) (u : IntegrableModule.RootForm C n), m ≤ l → opE C n i u = 0 →
      opK C n i u = ((RatFunc.X : RatFunc ℚ) ^ (C.d i * l)) • u →
      T (Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opF C n i) m u) =
        Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opF C n i) (m + d) u) :
    T = stringShift C n i d := by
  refine Crystal.eq_stringShift _ _ _ (stringSum_bijective C n i) d T fun m u hu => ?_
  refine Submodule.iSup_induction _ (motive := fun u =>
    T (Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opF C n i) m u) =
      Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opF C n i) (m + d) u) hu ?_ ?_ ?_
  · intro l u hu
    by_cases hml : m ≤ l
    · rw [iSup_pos hml] at hu
      refine hT m l u hml (LinearMap.mem_ker.mp hu.1) ?_
      have h2 := Module.End.mem_eigenspace_iff.mp hu.2
      rw [h2, X_pow_mul_eq_val_zpow, zpow_natCast, ← Units.val_pow_eq_pow_val]
    · rw [iSup_neg hml, Submodule.mem_bot] at hu
      rw [hu, map_zero, map_zero, map_zero]
  · rw [map_zero, map_zero, map_zero]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy, map_add]

/-- `f̃_i` is the only linear operator with the values `f̃_i (θ_i^(m) • u) = θ_i^(m+1) • u` for
`u` killed by `E_i` on which `K_i` acts as `q_i ^ l`, `l ≥ m`. -/
theorem eq_kashiwaraF (i : I) (T : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n))
    (hT : ∀ (m l : ℕ) (u : IntegrableModule.RootForm C n), m ≤ l → opE C n i u = 0 →
      opK C n i u = ((RatFunc.X : RatFunc ℚ) ^ (C.d i * l)) • u →
      T (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) m • u) =
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) (m + 1) • u) :
    T = kashiwaraF C n i := by
  rw [kashiwaraF_eq]
  refine eq_stringShift C n i 1 T fun m l u hml hE hK => ?_
  have e : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [e, dividedPowerInt_opF_apply, dividedPowerInt_opF_apply]
  exact hT m l u hml hE hK

/-- `ẽ_i` is the only linear operator with the values `ẽ_i u = 0` and
`ẽ_i (θ_i^(m+1) • u) = θ_i^(m) • u` for `u` killed by `E_i` on which `K_i` acts as `q_i ^ l`,
`l ≥ m + 1`. -/
theorem eq_kashiwaraE (i : I) (T : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n))
    (hT0 : ∀ (l : ℕ) (u : IntegrableModule.RootForm C n), opE C n i u = 0 →
      opK C n i u = ((RatFunc.X : RatFunc ℚ) ^ (C.d i * l)) • u → T u = 0)
    (hT : ∀ (m l : ℕ) (u : IntegrableModule.RootForm C n), m + 1 ≤ l → opE C n i u = 0 →
      opK C n i u = ((RatFunc.X : RatFunc ℚ) ^ (C.d i * l)) • u →
      T (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) (m + 1) • u) =
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) m • u) :
    T = kashiwaraE C n i := by
  rw [kashiwaraE_eq]
  refine eq_stringShift C n i (-1) T fun m l u hml hE hK => ?_
  cases m with
  | zero =>
    rw [Nat.cast_zero, Crystal.dividedPowerInt_zero, Module.End.one_apply, zero_add,
      Crystal.dividedPowerInt_of_neg _ _ (by norm_num), LinearMap.zero_apply]
    exact hT0 l u hE hK
  | succ m =>
    have e : (((m + 1 : ℕ) : ℤ) + -1) = (m : ℤ) := by push_cast; ring
    rw [e, dividedPowerInt_opF_apply, dividedPowerInt_opF_apply]
    exact hT m l u hml hE hK

/-! ### Further values -/

/-- `f̃_i ^ 2 v_λ = θ_i ^ 2 / (q_i + q_i⁻¹) • v_λ`. -/
theorem kashiwaraF_pow_two_vector (i : I) :
    (kashiwaraF C n i ^ 2) (vector C n) =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i + ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ •
        LusztigAlgebraB.theta C i ^ 2 • vector C n := by
  rw [kashiwaraF_pow_vector, dividedPower_two, Units.val_inv_eq_inv_val,
    Units.val_pow_eq_pow_val, Units.val_mk0, smul_assoc]

/-- For `j ≠ i`, `f̃_i (f̃_j v_λ) = (θ_i θ_j) • v_λ`. -/
theorem kashiwaraF_kashiwaraF_vector_of_ne {i j : I} (h : j ≠ i) :
    kashiwaraF C n i (kashiwaraF C n j (vector C n)) =
      (LusztigAlgebraB.theta C i * LusztigAlgebraB.theta C j) • vector C n := by
  rw [kashiwaraF_vector, kashiwaraF_theta_smul_vector_of_ne C n h]

/-- For `j ≠ i`, the vector `(θ_i θ_j) • v_λ` is not zero when `n j ≥ 1` and
`⟨h_i, λ - α_j⟩ = n i - a i j ≥ 1`. -/
theorem theta_mul_theta_smul_vector_ne_zero {i j : I} (h : j ≠ i) (hj : 1 ≤ n j)
    (hi : 1 ≤ n i + (-C.cartan i j).toNat) :
    (LusztigAlgebraB.theta C i * LusztigAlgebraB.theta C j) • vector C n ≠ 0 := by
  intro h0
  have hK := opK_theta_smul_vector_of_ne C n h
  rw [X_pow_mul_eq_val_zpow] at hK
  have h1 := opE_opF_sub C n i hK
  rw [opE_theta_smul_vector_of_ne C n h, map_zero, sub_zero, opF_apply, ← mul_smul, h0,
    map_zero] at h1
  rcases smul_eq_zero.mp h1.symm with h2 | h2
  · exact Crystal.qInt_ne_zero_of_not_root (LusztigAlgebraB.mk0_X_pow_zpow_ne_one C i)
      (by omega) h2
  · exact theta_smul_vector_ne_zero C n hj h2

/-! ### The recipe in terms of weights, and the relations that determine `E_i` -/

/-- `f̃_i (θ_i^(m) • u) = θ_i^(m+1) • u` when `u` has weight `μ = λ - ν`, `E_i u = 0` and
`m ≤ ⟨h_i, μ⟩ = n i - ∑ j, ν j * a i j`. -/
theorem kashiwaraF_dividedPower_smul_of_mem_weightSpace (i : I) {ν : I →₀ ℕ} {m : ℕ}
    {u : IntegrableModule.RootForm C n} (hu : u ∈ weightSpace C n ν) (hE : opE C n i u = 0)
    (hm : (m : ℤ) ≤ (n i : ℤ) - ν.sum fun j k => (k : ℤ) * C.cartan i j) :
    kashiwaraF C n i
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) m • u) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) (m + 1) • u := by
  have hK := opK_eq_val_zpow_of_mem_weightSpace C n i hu
  obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le (le_trans (Int.natCast_nonneg m) hm)
  rw [hl] at hK hm
  rw [← X_pow_mul_eq_val_zpow] at hK
  exact kashiwaraF_dividedPower_smul C n i (Nat.cast_le.mp hm) hE hK

/-- `ẽ_i (θ_i^(m+1) • u) = θ_i^(m) • u` when `u` has weight `μ = λ - ν`, `E_i u = 0` and
`m + 1 ≤ ⟨h_i, μ⟩ = n i - ∑ j, ν j * a i j`. -/
theorem kashiwaraE_dividedPower_succ_smul_of_mem_weightSpace (i : I) {ν : I →₀ ℕ} {m : ℕ}
    {u : IntegrableModule.RootForm C n} (hu : u ∈ weightSpace C n ν) (hE : opE C n i u = 0)
    (hm : (m : ℤ) + 1 ≤ (n i : ℤ) - ν.sum fun j k => (k : ℤ) * C.cartan i j) :
    kashiwaraE C n i
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) (m + 1) • u) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) m • u := by
  have hK := opK_eq_val_zpow_of_mem_weightSpace C n i hu
  obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le
    (le_trans (by positivity : (0 : ℤ) ≤ (m : ℤ) + 1) hm)
  rw [hl] at hK hm
  rw [← X_pow_mul_eq_val_zpow] at hK
  exact kashiwaraE_dividedPower_succ_smul C n i (by exact_mod_cast hm) hE hK

/-- `ẽ_i u = 0` when `u` is a weight vector with `E_i u = 0`. -/
theorem kashiwaraE_apply_of_mem_weightSpace (i : I) {ν : I →₀ ℕ} {u : IntegrableModule.RootForm C n}
    (hu : u ∈ weightSpace C n ν) (hE : opE C n i u = 0) : kashiwaraE C n i u = 0 := by
  by_cases h0 : u = 0
  · rw [h0, map_zero]
  · have h1 : dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) 0 • u ≠ 0 := by
      rwa [dividedPower_zero, one_smul]
    obtain ⟨l, -, hK⟩ := exists_opK_eq_of_dividedPower_smul_ne_zero C n i hu hE h1
    exact kashiwaraE_apply_of_opE_eq_zero C n i hE hK

/-- `E_i θ_j = θ_j E_i` on `V(λ)` for `j ≠ i`. -/
theorem opE_theta_smul_of_ne {i j : I} (h : j ≠ i) (x : IntegrableModule.RootForm C n) :
    opE C n i (LusztigAlgebraB.theta C j • x) = LusztigAlgebraB.theta C j • opE C n i x := by
  rw [← opF_apply, ← opF_apply, opE_opF_of_ne C n h]

/-- `E_i θ_i - θ_i E_i = [⟨h_i, μ⟩]_(q_i)` on the vectors of weight `μ = λ - ν`, where
`⟨h_i, μ⟩ = n i - ∑ j, ν j * a i j`. -/
theorem opE_theta_smul_sub_of_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n ν) :
    opE C n i (LusztigAlgebraB.theta C i • x) - LusztigAlgebraB.theta C i • opE C n i x =
      qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        ((n i : ℤ) - ν.sum fun j k => (k : ℤ) * C.cartan i j) • x := by
  have h := opE_opF_sub C n i (opK_eq_val_zpow_of_mem_weightSpace C n i hx)
  rwa [opF_apply, opF_apply] at h

/-- The monomials `θ_{j₁} ⋯ θ_{jᵣ} • v_λ` span `V(λ)`: a property of vectors that holds for
them and is stable under sums and scalar multiples holds everywhere. -/
theorem induction_word_smul_vector {P : IntegrableModule.RootForm C n → Prop}
    (hw : ∀ w : List I, P (LusztigAlgebraB.mk C (LusztigFree.word w) • vector C n))
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (a : RatFunc ℚ) x, P x → P (a • x))
    (x : IntegrableModule.RootForm C n) : P x := by
  obtain ⟨Q, rfl⟩ := exists_smul_vector C n x
  induction Q using LusztigAlgebraB.induction_on with
  | h a =>
    induction a using LusztigFree.induction_word with
    | hw w => exact hw w
    | hadd a b ha hb =>
      rw [map_add, add_smul]
      exact hadd _ _ ha hb
    | hsmul c a ha =>
      rw [map_smul, smul_assoc]
      exact hsmul c _ ha

/-- The action of `E_i` on `V(λ)` is determined by the relations of the quantum group: it is
the only linear operator `E` with `E v_λ = 0`, `E θ_j = θ_j E` for `j ≠ i` and
`E θ_i - θ_i E = [⟨h_i, μ⟩]_(q_i)` on the vectors of weight `μ = λ - ν`, where
`⟨h_i, μ⟩ = n i - ∑ j, ν j * a i j`. -/
theorem eq_opE (i : I) (E : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n))
    (hv : E (vector C n) = 0)
    (hne : ∀ (j : I) (x : IntegrableModule.RootForm C n), j ≠ i →
      E (LusztigAlgebraB.theta C j • x) = LusztigAlgebraB.theta C j • E x)
    (hi : ∀ (ν : I →₀ ℕ) (x : IntegrableModule.RootForm C n), x ∈ weightSpace C n ν →
      E (LusztigAlgebraB.theta C i • x) - LusztigAlgebraB.theta C i • E x =
        qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          ((n i : ℤ) - ν.sum fun j k => (k : ℤ) * C.cartan i j) • x) :
    E = opE C n i := by
  refine LinearMap.ext fun x => ?_
  refine induction_word_smul_vector C n (P := fun x => E x = opE C n i x) ?_ ?_ ?_ x
  · intro w
    induction w with
    | nil => rw [LusztigFree.word_nil, map_one, one_smul, hv, opE_vector]
    | cons j w ih =>
      rw [LusztigFree.word_cons, map_mul, LusztigAlgebraB.mk_ι, mul_smul]
      have hy := smul_vector_mem_weightSpace C n (LusztigAlgebraB.mk_word_mem_weightSpace C w)
      by_cases hj : j = i
      · subst hj
        have h1 := hi _ _ hy
        have h2 := opE_opF_sub C n j (opK_eq_val_zpow_of_mem_weightSpace C n j hy)
        rw [opF_apply, opF_apply, ← ih] at h2
        exact sub_left_injective (h1.trans h2.symm)
      · rw [hne j _ hj, ih, ← opF_apply, ← opF_apply, opE_opF_of_ne C n hj]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]
  · intro a x hx
    rw [map_smul, map_smul, hx]

/-! ### A string that is not a monomial -/

/-- For `j ≠ i`, `ẽ_i ((θ_i θ_j) • v_λ) = θ_j • v_λ` when `⟨h_i, λ - α_j⟩ = n i - a i j ≥ 1`. -/
theorem kashiwaraE_theta_mul_theta_smul_vector {i j : I} (h : j ≠ i)
    (hi : 1 ≤ n i + (-C.cartan i j).toNat) :
    kashiwaraE C n i ((LusztigAlgebraB.theta C i * LusztigAlgebraB.theta C j) • vector C n) =
      LusztigAlgebraB.theta C j • vector C n := by
  have h1 := kashiwaraE_dividedPower_succ_smul C n i (m := 0) hi
    (opE_theta_smul_vector_of_ne C n h) (opK_theta_smul_vector_of_ne C n h)
  rwa [zero_add, dividedPower_one, dividedPower_zero, one_smul, ← mul_smul] at h1

/-- For `j ≠ i` with `n i = 1` and `a i j = -1`,
`ẽ_i ((θ_j θ_i) • v_λ) = (q_i + q_i⁻¹)⁻¹ • θ_j • v_λ`: the string decomposition of
`(θ_j θ_i) • v_λ` is `u + θ_i • ((q_i + q_i⁻¹)⁻¹ • θ_j • v_λ)` with `E_i u = 0`. -/
theorem kashiwaraE_theta_mul_theta_smul_vector' {i j : I} (h : j ≠ i) (hn : n i = 1)
    (ha : C.cartan i j = -1) :
    kashiwaraE C n i ((LusztigAlgebraB.theta C j * LusztigAlgebraB.theta C i) • vector C n) =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i + ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ •
        LusztigAlgebraB.theta C j • vector C n := by
  have h2 : qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) 2 ≠ 0 :=
    Crystal.qInt_ne_zero_of_not_root (LusztigAlgebraB.mk0_X_pow_zpow_ne_one C i) (by norm_num)
  have hK := opK_theta_smul_vector_of_ne C n h
  have hl : n i + (-C.cartan i j).toNat = 2 := by
    rw [hn, ha]
    rfl
  rw [hl] at hK
  -- the head `θ_j • v_λ` of a string of length two
  have hE := opE_theta_smul_vector_of_ne C n h
  have hs := kashiwaraE_dividedPower_succ_smul C n i (m := 0) (l := 2) (by norm_num) hE hK
  rw [zero_add, dividedPower_one, dividedPower_zero, one_smul] at hs
  -- `E_i` on the two monomials
  have hE1 : opE C n i (LusztigAlgebraB.theta C i • LusztigAlgebraB.theta C j • vector C n) =
      qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) 2 •
        LusztigAlgebraB.theta C j • vector C n := by
    have h3 := opE_opF_sub C n i (m := 2) (x := LusztigAlgebraB.theta C j • vector C n)
      (by rw [hK, X_pow_mul_eq_val_zpow]; rfl)
    rwa [hE, map_zero, sub_zero, opF_apply] at h3
  have hE2 : opE C n i (LusztigAlgebraB.theta C j • LusztigAlgebraB.theta C i • vector C n) =
      LusztigAlgebraB.theta C j • vector C n := by
    rw [← opF_apply, opE_opF_of_ne C n h, opE_theta_smul_vector, hn, opF_apply]
    have h1 : qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        ((1 : ℕ) : ℤ) = 1 := by
      rw [Nat.cast_one, qInt_one]
    rw [h1, one_smul]
  -- the head of weight `λ - α_i - α_j`
  have hu0 : LusztigAlgebraB.theta C j • LusztigAlgebraB.theta C i • vector C n -
      (qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) 2)⁻¹ •
        LusztigAlgebraB.theta C i • LusztigAlgebraB.theta C j • vector C n ∈
      weightSpace C n (Finsupp.single j 1 + Finsupp.single i 1) := by
    have hv := vector_mem_weightSpace C n
    have ha1 := theta_smul_mem_weightSpace C n j (theta_smul_mem_weightSpace C n i hv)
    have ha2 := theta_smul_mem_weightSpace C n i (theta_smul_mem_weightSpace C n j hv)
    rw [zero_add] at ha1 ha2
    rw [add_comm] at ha1
    exact sub_mem ha1 (Submodule.smul_mem _ _ ha2)
  have hEu0 : opE C n i (LusztigAlgebraB.theta C j • LusztigAlgebraB.theta C i • vector C n -
      (qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) 2)⁻¹ •
        LusztigAlgebraB.theta C i • LusztigAlgebraB.theta C j • vector C n) = 0 := by
    rw [map_sub, LinearMap.map_smul, hE1, hE2, smul_smul, inv_mul_cancel₀ h2, one_smul, sub_self]
  have hz := kashiwaraE_apply_of_mem_weightSpace C n i hu0 hEu0
  rw [map_sub, LinearMap.map_smul, hs, sub_eq_zero] at hz
  rw [mul_smul, hz, qInt_two, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mk0]

end IntegrableModule.RootForm

end QuantumGroup
