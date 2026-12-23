/-
The Macdonald operator as a sum of products of operators on Laurent polynomials.
-/
import Canon.DAHA.TypeA.Macdonald

/-!
# The operator `δ₁` in operators on Laurent polynomials

In `N = n + 1` variables, with the Demazure–Lusztig operators `T_i` and the operator
`γ = s_(N-1) ⋯ s_1 ∂_1`, the Macdonald operator is `v ^ n` times the sum of the products
`T_i ⋯ T_(N-1) γ T_1⁻¹ ⋯ T_(i-1)⁻¹` over `i = 1, …, N`
(`DAHA.TypeA.macdonaldOperator_eq_sum_operators`).
-/

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ}

/-- The word `t_0 ⋯ t_(k-1)` as the product of a list. -/
private theorem up_eq_prod {G : Type*} [Monoid G] (t : ℕ → G) {k : ℕ} (hk : k ≤ n) :
    Words.up t k = (((List.finRange n).take k).map fun j : Fin n => t j).prod := by
  induction k with
  | zero => simp [Words.up]
  | succ k ih =>
    rw [Words.up, ih (Nat.le_of_succ_le hk), List.take_succ_eq_append_getElem (by simpa using hk)]
    simp

/-- The inverse of `t_(k-1) ⋯ t_0` is the word in the inverse letters. -/
private theorem down_inv {G : Type*} [Group G] (t : ℕ → G) (k : ℕ) :
    (Words.down t k)⁻¹ = Words.up (fun j => (t j)⁻¹) k := by
  induction k with
  | zero => simp [Words.up, Words.down]
  | succ k ih => rw [Words.down, Words.up, mul_inv_rev, ih]

/-- **The operator `δ₁ = Y_1 + ⋯ + Y_N` on all Laurent polynomials**, `N = n + 1`: it is the sum
over `i` of `v ^ (N - 1) T_i ⋯ T_(N-1) γ T_1⁻¹ ⋯ T_(i-1)⁻¹`. -/
theorem macdonaldOperator_eq_sum_operators (n : ℕ) (q v : Kˣ) :
    macdonaldOperator n q v = ∑ i : Fin (n + 1), (v : K) ^ n •
      ((((List.finRange n).drop i).map (demazureLusztig v)).prod * (shift q).toLinearMap *
        (((List.finRange n).take i).map fun j => Ring.inverse (demazureLusztig v j)).prod :
          Module.End K (Laurent K n)) := by
  obtain ⟨-, hp, ht⟩ := polynomialRep_units n q 1 v
  rw [macdonaldOperator, Finset.sum_range, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Units.val_pow_eq_pow_val]
  congr 1
  have hi : (i : ℕ) ≤ n := Nat.le_of_lt_succ i.2
  have hval (j : Fin n) : (heckeUnit (n := n) v j).val = demazureLusztig v j := by
    simp [heckeUnit]
  have hw : (Words.up (heckeUnit (n := n) v) i)⁻¹ * Words.up (heckeUnit v) n =
      (((List.finRange n).drop i).map fun j : Fin n => heckeUnit v j).prod := by
    rw [up_eq_prod _ hi, up_eq_prod (n := n) _ le_rfl, inv_mul_eq_iff_eq_mul, ← List.prod_append,
      ← List.map_append, List.take_append_drop, List.take_of_length_le (by simp)]
  have h : Units.map (scaledRep n q 1 v : ScaledAlgebra n q 1 v →* Module.End K (Laurent K n))
      (deltaWord i) = (((List.finRange n).drop i).map fun j : Fin n => heckeUnit v j).prod *
        (shiftUnit q 1)⁻¹ *
          (((List.finRange n).take i).map fun j : Fin n => (heckeUnit (n := n) v j)⁻¹).prod := by
    rw [deltaWord, map_mul, map_mul, map_mul, map_inv, map_inv, map_inv, hp, Words.map_up,
      Words.map_up, Words.map_down, show _ ∘ tUnit = heckeUnit v from funext ht, hw, down_inv,
      up_eq_prod _ hi]
  refine (congrArg Units.val h).trans ?_
  have hs : (shiftUnit q 1)⁻¹.val = (shift (n := n) q).toLinearMap := by
    refine LinearMap.ext fun f => ?_
    change (scaledShift q 1).symm f = shift q f
    rw [scaledShift_one, AlgEquiv.symm_symm]
  have hl (l : List (Fin n)) (u : Fin n → (Module.End K (Laurent K n))ˣ) :
      (l.map u).prod.val = (l.map fun j => (u j).val).prod := by
    rw [← Units.coeHom_apply, map_list_prod, List.map_map]
    rfl
  rw [Units.val_mul, Units.val_mul, hs, hl, hl, ← funext hval]
  simp only [Ring.inverse_unit]

end DAHA.TypeA
