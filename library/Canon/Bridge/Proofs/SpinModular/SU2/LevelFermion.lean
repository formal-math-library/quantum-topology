/-
The braiding classes of the parity grading of quantum `sl₂` at a level.
-/
import Canon.Bridge.Proofs.SpinModular.SU2.LevelCategory
import Canon.Bridge.Proofs.SpinModular.Grading

/-!
# The fermion of a level

At a level `k ≡ 2` modulo `4` the double braiding of the weight `k` with the weight `a` is
`(-1) ^ a`: the unit and the weight `k` are the braiding classes of the parity of weights, and
their twists are the values of their characters at the degree `-1`.

## Main results

* `Canon.Sl2Level.sMatrix_top`
* `Canon.Sl2Level.exists_isBraidingClass_parity`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.Sl2Level

attribute [local instance 10000] RibbonCategory.pivotalCategory

variable {k : ℕ}

/-- The weight `k` times the weight `a` is the weight `k - a`. -/
theorem fusionVector_top (a c : Fin (k + 1)) :
    fusionVector k k a c = if (c : ℕ) = k - a then 1 else 0 := by
  have ha : (a : ℕ) ≤ k := Nat.lt_succ_iff.1 a.2
  have hc : (c : ℕ) ≤ k := Nat.lt_succ_iff.1 c.2
  rw [fusionVector_eq_ite le_rfl ha hc]
  exact if_congr (by omega) rfl rfl

variable [∀ s : SimpleClass (Sl2Level k), HasScalarEnd_o ℂ s.rep]

omit [∀ s : SimpleClass (Sl2Level k), HasScalarEnd_o ℂ s.rep] in
/-- The twists of the weights `k`, `a` and `k - a` at `k ≡ 2` modulo `4`. -/
theorem twistValue_top_sub (hk : k % 4 = 2) {a : ℕ} (ha : a ≤ k) :
    twistValue k (k - a) = (-1) ^ a * (twistValue k k * twistValue k a) := by
  obtain ⟨m, hm⟩ : ∃ m, k = 4 * m + 2 := ⟨k / 4, by omega⟩
  have h2 : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (k + 1))
  have hneg : ((-1 : ℂ)) ^ a = Complex.exp ((a : ℂ) * (Real.pi * Complex.I)) := by
    rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  rw [hneg, twistValue, twistValue, twistValue, ← Complex.exp_add, ← Complex.exp_add,
    Complex.exp_eq_exp_iff_exists_int, Nat.cast_sub ha]
  refine ⟨-(a : ℤ), ?_⟩
  field_simp
  push_cast [hm]
  ring

omit [∀ s : SimpleClass (Sl2Level k), HasScalarEnd_o ℂ s.rep] in
/-- The row of the weight `k` in the S-matrix. -/
theorem sMatrix_top (hk : k % 4 = 2) (a : Fin (k + 1)) :
    sMatrix ℂ (Sl2Level k) (classEquiv k (Fin.last k)) (classEquiv k a) =
      (-1) ^ (a : ℕ) * qdim ℂ (classEquiv k (Fin.last k)).rep * qdim ℂ (classEquiv k a).rep := by
  classical
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := Sl2Level k)
  have ha : (a : ℕ) ≤ k := Nat.lt_succ_iff.1 a.2
  let c : Fin (k + 1) := ⟨k - a, by omega⟩
  set f := (classEquiv k (Fin.last k)).rep
  set X := (classEquiv k a).rep
  have hmult : ∀ d : Fin (k + 1), multiplicity ℂ (f ⊗ X) (classEquiv k d) =
      if d = c then 1 else 0 := fun d => by
    refine Nat.cast_injective (R := ℤ) ?_
    rw [multiplicity_classEquiv, Fin.val_last, fusionVector_top]
    rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact if_congr ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩ rfl rfl
  have hsingle : ∀ (d : SimpleClass (Sl2Level k)), d ≠ classEquiv k c →
      multiplicity ℂ (f ⊗ X) d = 0 := fun d hd => by
    obtain ⟨d, rfl⟩ := (classEquiv k).surjective d
    rw [hmult, if_neg fun h => hd (congrArg (classEquiv k) h)]
  have hb := twist_mul_twist_mul_hopfLinkScalar (k := ℂ) f X
  rw [Fintype.sum_eq_single (classEquiv k c) fun d hd => by rw [hsingle d hd]; simp, hmult,
    if_pos rfl, Nat.cast_one, one_mul] at hb
  have hdim : qdim ℂ (classEquiv k c).rep = qdim ℂ f * qdim ℂ X := by
    have h := (isDegree_parity k).sum_multiplicity_mul (1 : AddChar (Additive ℤˣ) ℂ)
      (classEquiv k (Fin.last k)) (classEquiv k a)
    rw [Fintype.sum_eq_single (classEquiv k c) fun d hd => by rw [hsingle d hd]; simp, hmult,
      if_pos rfl, Nat.cast_one, one_mul] at h
    simpa using h
  rw [hdim, twistScalar_rep_classEquiv, twistScalar_rep_classEquiv, twistScalar_rep_classEquiv,
    Fin.val_last, twistValue_top_sub hk ha] at hb
  refine mul_left_cancel₀ (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) :
    twistValue k k * twistValue k a ≠ 0) ?_
  rw [sMatrix, Matrix.of_apply]
  exact hb.trans (by ring)

/-- A character of the signs is `1` or `-1` at `-1`, and is determined by this value. -/
theorem addChar_sign_apply (χ : AddChar (Additive ℤˣ) ℂ) :
    (χ (Additive.ofMul (-1)) = 1 ∨ χ (Additive.ofMul (-1)) = -1) ∧
      ∀ n : ℕ, χ (Additive.ofMul ((-1) ^ n)) = χ (Additive.ofMul (-1)) ^ n := by
  refine ⟨mul_self_eq_one_iff.1 ?_, fun n => ?_⟩
  · rw [← AddChar.map_add_eq_mul, ← ofMul_mul]
    simp
  · rw [ofMul_pow, AddChar.map_nsmul_eq_pow]

/-- **The braiding classes of the parity of weights at `k ≡ 2` modulo `4`.** -/
theorem exists_isBraidingClass_parity (hk : k % 4 = 2) :
    ∃ J : AddChar (Additive ℤˣ) ℂ → SimpleClass (Sl2Level k),
      (∀ χ, SpinModular.IsBraidingClass (parity k) χ (J χ)) ∧ (∀ χ, parity k (J χ) = 0) ∧
        ∀ χ, twistScalar ℂ (J χ).rep = χ (Additive.ofMul (-1)) := by
  classical
  let J : AddChar (Additive ℤˣ) ℂ → SimpleClass (Sl2Level k) := fun χ =>
    if χ (Additive.ofMul (-1)) = 1 then classEquiv k 0 else classEquiv k (Fin.last k)
  refine ⟨J, fun χ s => ?_, fun χ => ?_, fun χ => ?_⟩
  · obtain ⟨a, rfl⟩ := (classEquiv k).surjective s
    rw [parity_classEquiv, (addChar_sign_apply χ).2]
    rcases (addChar_sign_apply χ).1 with h | h
    · rw [h, one_pow, one_mul, show J χ = unitClass ℂ (Sl2Level k) from
        (if_pos h).trans (classEquiv_zero k), sMatrix_unitClass_left, qdim_unitClass, one_mul]
    · rw [h, show J χ = classEquiv k (Fin.last k) from if_neg (by rw [h]; norm_num)]
      exact (sMatrix_top hk a).trans (by ring)
  · rcases (addChar_sign_apply χ).1 with h | h
    · simp [J, h]
    · simp only [J, h, show (-1 : ℂ) ≠ 1 by norm_num, if_false, parity_classEquiv, Fin.val_last]
      rw [Even.neg_one_pow (Nat.even_iff.2 (by omega)), ofMul_one]
  · rcases (addChar_sign_apply χ).1 with h | h
    · simp [J, h, twistScalar_rep_classEquiv, twistValue]
    · rw [h, show J χ = classEquiv k (Fin.last k) from if_neg (by rw [h]; norm_num),
        twistScalar_rep_classEquiv, Fin.val_last]
      exact (twistScalar_simpleObj (Fin.last k)).symm.trans (twistScalar_simpleObj_top hk)

end Canon.Sl2Level

end
