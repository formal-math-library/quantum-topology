import Canon.Lemmas.DAHA.TypeA.DeltaOperator

/-!
# The cyclic shift as a product

The operator `γ` of the double affine Hecke algebra of `GL_N` is `s_(N-1) ⋯ s_1 ∂_1`, where `s_i`
exchanges two neighbouring variables and `∂_1` replaces `X_1` by `q X_1`.

## Main statements

* `DAHA.TypeA.shift_eq_prod`
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ}

/-- The exchanges `s_k ⋯ s_1` carry the first exponent to the place `k + 1`. -/
theorem prod_simpleSwap_mon (a : Exponent n) {k : ℕ} (hk : k ≤ n) :
    (((List.ofFn simpleSwap).take k).reverse.prod : Laurent K n ≃ₐ[K] Laurent K n) (mon a) =
      mon fun j => if (j : ℕ) < k then a (finRotate (n + 1) j) else
        if (j : ℕ) = k then a 0 else a j := by
  induction k with
  | zero =>
    refine congrArg mon (funext fun j => ?_)
    obtain h | h := eq_or_ne (j : ℕ) 0
    · simp [Fin.val_eq_zero_iff.1 h]
    · simp [h]
  | succ k ih =>
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hk), Option.toList_some,
      List.reverse_append, List.prod_append, AlgEquiv.mul_apply, ih (Nat.le_of_succ_le hk)]
    simp only [List.reverse_singleton, List.prod_singleton, List.getElem_ofFn, simpleSwap_mon]
    refine congrArg mon (funext fun j => ?_)
    let i : Fin n := ⟨k, hk⟩
    let b : Exponent n := fun j => if (j : ℕ) < k then a (finRotate (n + 1) j) else
      if (j : ℕ) = k then a 0 else a j
    change b (Equiv.swap i.castSucc i.succ j) = _
    obtain rfl | h₁ := eq_or_ne j i.castSucc
    · have hr : finRotate (n + 1) i.castSucc = i.succ := by
        ext
        simp
      rw [Equiv.swap_apply_left, hr]
      simp [b, i]
    obtain rfl | h₂ := eq_or_ne j i.succ
    · rw [Equiv.swap_apply_right]
      simp [b, i]
    have h₁' : (j : ℕ) ≠ k := fun h => h₁ (Fin.ext h)
    have h₂' : (j : ℕ) ≠ k + 1 := fun h => h₂ (Fin.ext h)
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    simp only [b, h₁', h₂', if_false, Nat.lt_succ_iff_lt_or_eq, or_false]

/-- **The operator `γ` is `s_(N-1) ⋯ s_1 ∂_1`.** -/
theorem shift_eq_prod (q : Kˣ) (f : Laurent K n) :
    shift q f = ((List.ofFn simpleSwap).reverse.prod : Laurent K n ≃ₐ[K] Laurent K n)
      (scaleCoord q 0 f) := by
  suffices h : (shift q : Laurent K n ≃ₐ[K] Laurent K n).toAlgHom =
      ((List.ofFn (simpleSwap (K := K))).reverse.prod).toAlgHom.comp (scaleCoord q 0) from
    DFunLike.congr_fun h f
  refine AddMonoidAlgebra.algHom_ext (fun a => ?_) (Subsingleton.elim _ _)
  have h₁ : scaleCoord q 0 (mon a : Laurent K n) = ((q ^ a 0 : Kˣ) : K) • mon a := by
    simp [scaleCoord, mon, AddMonoidAlgebra.smul_single]
  have h₂ := prod_simpleSwap_mon (K := K) a le_rfl
  rw [List.take_of_length_le (by simp)] at h₂
  change shift q (mon a) = (List.ofFn simpleSwap).reverse.prod (scaleCoord q 0 (mon a))
  rw [h₁, map_smul, h₂, ← AlgEquiv.symm_symm (shift q), AlgEquiv.symm_apply_eq, ← scaledShift_one,
    map_smul, shift_mon, smul_smul, ← Units.val_mul]
  have h₃ : q ^ a 0 * shiftScalar q 1 (fun j : Fin (n + 1) => if (j : ℕ) < n then
      a (finRotate (n + 1) j) else if (j : ℕ) = n then a 0 else a j) = 1 := by
    simp [shiftScalar]
  rw [h₃, Units.val_one, one_smul]
  refine congrArg mon (funext fun j => ?_)
  obtain ⟨i, rfl⟩ := (finRotate (n + 1)).surjective j
  simp only [rotate, AddEquiv.coe_mk, Equiv.coe_fn_mk, Function.comp_apply,
    Equiv.symm_apply_apply]
  split_ifs with h h'
  · rfl
  · rw [show i = Fin.last n from Fin.ext h', finRotate_last]
  · omega

end DAHA.TypeA
