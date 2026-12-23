/-
The string components of the elements of the integral form of `f`.
-/
import Canon.Lemmas.Crystal.Global.FormIntegral

/-!
# String components and the forms of `f`

Let `f = QuantumGroup.LusztigAlgebraB C` and let `x = ∑ a, θ_i^(a) u_a`, `e'_i u_a = 0`, be the
string decomposition of an element of `f` along `θ_i`.  If `x` lies in the form of `f` generated
by the divided powers over a ring that contains `q` and `q⁻¹`, so do all components `u_a`: the
top component is `e'_i^M x` up to a power of `q`, and the other ones follow by induction.

## Main results

* `QuantumGroup.LusztigAlgebraB.exists_der_pow_eq_smul_kashiwaraE_pow`: `e'_i^M x` is a power of
  `q` times `ẽ_i^M x` when `ẽ_i^(M+1) x = 0`.
* `QuantumGroup.LusztigAlgebraB.stringComponent_mem_dividedPowerSubalgebra`: the string
  components of an element of a form of `f` lie in that form.
* `QuantumGroup.LusztigAlgebraB.exists_eq_sum_dividedPower_mul`: the decomposition
  `x = ∑ a, θ_i^(a) u_a`, `e'_i u_a = 0`, inside a form of `f`.
-/

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- For `e'_i u = 0`, `e'_i^k (θ_i^(a+k) u)` is a power of `q` times `θ_i^(a) u`. -/
theorem exists_der_pow_dividedPower_mul (i : I) (k a : ℕ) {u : LusztigAlgebraB C}
    (hu : der C i u = 0) :
    ∃ e : ℤ, (der C i ^ k)
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i)
          (a + k) * u) =
      (RatFunc.X : RatFunc ℚ) ^ e •
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i)
          a * u) := by
  induction k with
  | zero => exact ⟨0, by rw [pow_zero, Module.End.one_apply, add_zero, zpow_zero, one_smul]⟩
  | succ k ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨e + (C.d i : ℤ) * (-((a + k : ℕ) : ℤ)), ?_⟩
    rw [pow_succ, Module.End.mul_apply, ← add_assoc, der_dividedPower_succ_mul C i (a + k) hu,
      map_smul, he, smul_smul, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
      Units.val_mk0, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ RatFunc.X_ne_zero, add_comm e]

/-- For `e'_i u = 0` and `a < k`, `e'_i^k (θ_i^(a) u) = 0`. -/
theorem der_pow_dividedPower_mul_of_lt (i : I) {k a : ℕ} (h : a < k) {u : LusztigAlgebraB C}
    (hu : der C i u = 0) :
    (der C i ^ k)
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i)
        a * u) = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h
  obtain ⟨e, he⟩ := exists_der_pow_dividedPower_mul C i a 0 hu
  rw [zero_add] at he
  rw [show a + j + 1 = (j + 1) + a by omega, pow_add, Module.End.mul_apply, he, map_smul,
    dividedPower_theta_zero, one_mul, pow_succ, Module.End.mul_apply, hu, map_zero, smul_zero]

/-- If `ẽ_i^(M+1) x = 0`, then `e'_i^M x` is a power of `q` times `ẽ_i^M x`, the top component
of the string decomposition of `x`. -/
theorem exists_der_pow_eq_smul_kashiwaraE_pow (i : I) {M : ℕ} {x : LusztigAlgebraB C}
    (hM : (kashiwaraE C i ^ (M + 1)) x = 0) :
    ∃ e : ℤ, (der C i ^ M) x = (RatFunc.X : RatFunc ℚ) ^ e • (kashiwaraE C i ^ M) x := by
  have htop : stringComponent C i M x = (kashiwaraE C i ^ M) x := by
    unfold stringComponent
    rw [hM, map_zero, sub_zero]
  obtain ⟨e, he⟩ := exists_der_pow_dividedPower_mul C i M 0 (der_stringComponent C i M x)
  rw [zero_add, dividedPower_theta_zero, one_mul, htop] at he
  refine ⟨e, ?_⟩
  conv_lhs => rw [eq_sum_kashiwaraF_pow_stringComponent C i hM]
  rw [map_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add,
    kashiwaraF_pow_apply_of_der_eq_zero C i M (der_stringComponent C i M x), htop, he]
  intro a ha
  rw [kashiwaraF_pow_apply_of_der_eq_zero C i a (der_stringComponent C i a x)]
  exact der_pow_dividedPower_mul_of_lt C i (Finset.mem_range.mp ha) (der_stringComponent C i a x)

/-- The string components of a sum. -/
theorem stringComponent_add (i : I) (a : ℕ) (x y : LusztigAlgebraB C) :
    stringComponent C i a (x + y) = stringComponent C i a x + stringComponent C i a y := by
  unfold stringComponent
  rw [map_add, map_add, map_add]
  abel

/-- The string components of `f̃_i^M u`, `e'_i u = 0`: the component of length `M` is `u` and
the other ones vanish. -/
theorem stringComponent_kashiwaraF_pow (i : I) (a M : ℕ) {u : LusztigAlgebraB C}
    (hu : der C i u = 0) :
    stringComponent C i a ((kashiwaraF C i ^ M) u) = if a = M then u else 0 := by
  induction M generalizing a with
  | zero =>
    rw [pow_zero, Module.End.one_apply]
    rcases a with _ | a
    · rw [if_pos rfl]
      unfold stringComponent
      rw [pow_zero, Module.End.one_apply, zero_add, pow_one,
        kashiwaraE_apply_of_der_eq_zero C i hu, map_zero, sub_zero]
    · rw [if_neg (by omega)]
      unfold stringComponent
      rw [pow_succ, Module.End.mul_apply, kashiwaraE_apply_of_der_eq_zero C i hu, map_zero,
        pow_succ, Module.End.mul_apply, kashiwaraE_apply_of_der_eq_zero C i hu, map_zero,
        map_zero, sub_zero]
  | succ M ih =>
    rw [pow_succ', Module.End.mul_apply]
    rcases a with _ | a
    · rw [stringComponent_zero_kashiwaraF, if_neg (by omega)]
    · rw [stringComponent_succ_kashiwaraF, ih a]
      simp only [add_left_inj]

section Form

variable {R₀ : Type*} [CommRing R₀] {_ : Algebra R₀ (RatFunc ℚ)} (S : Subalgebra R₀ (RatFunc ℚ))

/-- Over a ring that contains `q` and `q⁻¹`, the form of `f` generated by the divided powers is
stable under the powers of `e'_i`. -/
theorem der_pow_mem_dividedPowerSubalgebra (hX : (RatFunc.X : RatFunc ℚ) ∈ S)
    (hX' : (RatFunc.X : RatFunc ℚ)⁻¹ ∈ S) (i : I) (k : ℕ) {x : LusztigAlgebraB C}
    (hx : x ∈ dividedPowerSubalgebra C S) : (der C i ^ k) x ∈ dividedPowerSubalgebra C S := by
  induction k with
  | zero => rwa [pow_zero, Module.End.one_apply]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact der_mem_dividedPowerSubalgebra C S hX hX' i ih

/-- Over a ring that contains `q` and `q⁻¹`, the string components of an element of the form of
`f` generated by the divided powers lie in that form. -/
theorem stringComponent_mem_dividedPowerSubalgebra (hX : (RatFunc.X : RatFunc ℚ) ∈ S)
    (hX' : (RatFunc.X : RatFunc ℚ)⁻¹ ∈ S) (i : I) (a : ℕ) {x : LusztigAlgebraB C}
    (hx : x ∈ dividedPowerSubalgebra C S) :
    stringComponent C i a x ∈ dividedPowerSubalgebra C S := by
  obtain ⟨M, hM⟩ := exists_kashiwaraE_pow_eq_zero C i x
  have hM' := hM M le_rfl
  clear hM
  induction M generalizing a x with
  | zero =>
    rw [pow_zero, Module.End.one_apply] at hM'
    subst hM'
    unfold stringComponent
    rw [map_zero, map_zero, map_zero, sub_zero]
    exact zero_mem _
  | succ M ih =>
    -- the top component
    obtain ⟨e, he⟩ := exists_der_pow_eq_smul_kashiwaraE_pow C i hM'
    have htop : (kashiwaraE C i ^ M) x ∈ dividedPowerSubalgebra C S := by
      have h1 : (kashiwaraE C i ^ M) x = (RatFunc.X : RatFunc ℚ) ^ (-e) • (der C i ^ M) x := by
        rw [he, smul_smul, ← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel, zpow_zero, one_smul]
      rw [h1]
      exact smul_mem_integralForm C S (X_zpow_mem_of_mem hX hX' _)
        (der_pow_mem_dividedPowerSubalgebra C S hX hX' i M hx)
    have hder : der C i ((kashiwaraE C i ^ M) x) = 0 := by
      have h1 : stringComponent C i M x = (kashiwaraE C i ^ M) x := by
        unfold stringComponent
        rw [hM', map_zero, sub_zero]
      rw [← h1]
      exact der_stringComponent C i M x
    -- peel it off
    have hx' : x - (kashiwaraF C i ^ M) ((kashiwaraE C i ^ M) x) ∈ dividedPowerSubalgebra C S := by
      rw [kashiwaraF_pow_apply_of_der_eq_zero C i M hder]
      exact sub_mem hx (mul_mem (dividedPower_theta_mem_integralForm C S i M) htop)
    have hM'' : (kashiwaraE C i ^ M) (x - (kashiwaraF C i ^ M) ((kashiwaraE C i ^ M) x)) = 0 := by
      rw [map_sub, kashiwaraE_pow_kashiwaraF_pow_apply, sub_self]
    have h2 := ih a hx' hM''
    have h3 : stringComponent C i a x =
        stringComponent C i a (x - (kashiwaraF C i ^ M) ((kashiwaraE C i ^ M) x)) +
          if a = M then (kashiwaraE C i ^ M) x else 0 := by
      rw [← stringComponent_kashiwaraF_pow C i a M hder, ← stringComponent_add, sub_add_cancel]
    rw [h3]
    refine add_mem h2 ?_
    split_ifs
    · exact htop
    · exact zero_mem _

/-- Over a ring that contains `q` and `q⁻¹`, every element of the form of `f` generated by the
divided powers is a sum `∑ a, θ_i^(a) u_a` with the `u_a` in that form and killed by `e'_i`. -/
theorem exists_eq_sum_dividedPower_mul (hX : (RatFunc.X : RatFunc ℚ) ∈ S)
    (hX' : (RatFunc.X : RatFunc ℚ)⁻¹ ∈ S) (i : I) {x : LusztigAlgebraB C}
    (hx : x ∈ dividedPowerSubalgebra C S) :
    ∃ (M : ℕ) (u : ℕ → LusztigAlgebraB C), (∀ a, der C i (u a) = 0) ∧
      (∀ a, u a ∈ dividedPowerSubalgebra C S) ∧
      x = ∑ a ∈ Finset.range M,
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) a *
          u a := by
  obtain ⟨M, hM⟩ := exists_kashiwaraE_pow_eq_zero C i x
  refine ⟨M, fun a => stringComponent C i a x, fun a => der_stringComponent C i a x,
    fun a => stringComponent_mem_dividedPowerSubalgebra C S hX hX' i a hx, ?_⟩
  conv_lhs => rw [eq_sum_kashiwaraF_pow_stringComponent C i (hM M le_rfl)]
  exact Finset.sum_congr rfl fun a _ =>
    kashiwaraF_pow_apply_of_der_eq_zero C i a (der_stringComponent C i a x)

end Form

end LusztigAlgebraB

end QuantumGroup
