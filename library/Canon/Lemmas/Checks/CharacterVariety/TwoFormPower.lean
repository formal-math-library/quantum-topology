/-
The top power of an alternating 2-form and the determinant of its matrix of values.
-/
import Canon.Geometry.Manifold.Symplectic.CoadjointOrbit
import Canon.Lemmas.LinearAlgebra.SymplecticBasis
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise
import Mathlib.GroupTheory.Perm.Centralizer

/-!
# The Pfaffian of a 2-form

For an alternating 2-form `ω` and `2 m` vectors `v i` the determinant of the matrix `ω (v i, v j)`
is the square of the value of `ω ^ m / m!`, the wedge product of `m` copies of `ω` divided by `m!`.
So the density of the volume `ω ^ m / m!` of a symplectic form is the square root of the absolute
value of this determinant.

## Main results

* `Checks.TwoFormPower.pairSum_sq`: the square of the Pfaffian of a skew matrix.
* `Checks.TwoFormPower.wedgePow_eq_altSum`: the powers of a 2-form as signed sums.
* `Checks.TwoFormPower.sq_wedgePow`: the square of the top power.
-/

open Equiv Finset Manifold.WedgeAlgebra Matrix

namespace Checks.TwoFormPower

variable {m : ℕ}

/-- The permutation that exchanges the two members of each consecutive pair. -/
def partner (m : ℕ) : Perm (Fin (2 * m)) :=
  Function.Involutive.toPerm (fun i => ⟨4 * (i / 2) + 1 - i, by omega⟩) fun i =>
    Fin.ext (by simp only; omega)

/-- The value of the exchange of partners. -/
theorem coe_partner (i : Fin (2 * m)) : (partner m i : ℕ) = 4 * (i / 2) + 1 - i := rfl

/-- The number of permutations that keep the consecutive pairs. -/
theorem card_centralizer_partner (m : ℕ) :
    Nat.card (Subgroup.centralizer {partner m}) = 2 ^ m * m.factorial := by
  have h2 : partner m ^ 2 = 1 := Perm.ext fun x => Fin.ext (by
    rw [sq, Perm.mul_apply, coe_partner, coe_partner, Perm.one_apply]
    omega)
  have hs : (partner m).support = univ := eq_univ_of_forall fun x => Perm.mem_support.2 fun h => by
    have := congrArg Fin.val h
    rw [coe_partner] at this
    omega
  have hc := Perm.cycleType_of_pow_prime_eq_one h2
  set k := (partner m).cycleType.card
  have hk : k = m := by
    have h := (partner m).sum_cycleType
    rw [hc, hs, Multiset.sum_replicate, card_univ, Fintype.card_fin, smul_eq_mul] at h
    omega
  rw [Perm.nat_card_centralizer, hc, hk, Multiset.sum_replicate, Multiset.prod_replicate,
    Fintype.card_fin, smul_eq_mul, mul_comm m 2, Nat.sub_self, Nat.factorial_zero, one_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [Multiset.toFinset_replicate, if_neg hm.ne', prod_singleton, Multiset.count_replicate_self]

/-- A permutation keeps the consecutive pairs when it does so on the first members. -/
theorem mem_centralizer_partner {σ : Perm (Fin (2 * m))} :
    σ ∈ Subgroup.centralizer {partner m} ↔ ∀ i : Fin (2 * m / 2),
      σ ⟨2 * i + 1, by omega⟩ = partner m (σ ⟨2 * i, by omega⟩) := by
  rw [Subgroup.mem_centralizer_singleton_iff, Perm.ext_iff]
  refine ⟨fun h i => ?_, fun h x => ?_⟩
  · rw [← Perm.mul_apply, ← h, Perm.mul_apply]
    exact congrArg σ (Fin.ext (by rw [coe_partner]; simp only; omega))
  · have hx := h ⟨x / 2, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one (x : ℕ) with h0 | h0
    · have h1 : (⟨2 * (x / 2), by omega⟩ : Fin (2 * m)) = x := Fin.ext (by simp only; omega)
      have h2 : (⟨2 * (x / 2) + 1, by omega⟩ : Fin (2 * m)) = partner m x :=
        Fin.ext (by rw [coe_partner]; simp only; omega)
      rw [Perm.mul_apply, Perm.mul_apply, ← h2, hx, h1]
    · have h1 : (⟨2 * (x / 2), by omega⟩ : Fin (2 * m)) = partner m x :=
        Fin.ext (by rw [coe_partner]; simp only; omega)
      have h2 : (⟨2 * (x / 2) + 1, by omega⟩ : Fin (2 * m)) = x := Fin.ext (by simp only; omega)
      rw [h1, h2] at hx
      rw [Perm.mul_apply, Perm.mul_apply, hx]
      exact Fin.ext (by rw [coe_partner, coe_partner]; omega)

/-- The pair sum of the matrix of consecutive pairs. -/
theorem pairSum_pairsMatrix (m : ℕ) :
    pairSum (pairsMatrix ℝ (2 * m)) = 2 ^ m * m.factorial := by
  classical
  have key (σ : Perm (Fin (2 * m))) : ((Perm.sign σ : ℤ) : ℝ) *
      ∏ i : Fin (2 * m / 2), pairsMatrix ℝ (2 * m) (σ ⟨2 * i, by omega⟩) (σ ⟨2 * i + 1, by omega⟩) =
        if σ ∈ Subgroup.centralizer {partner m} then 1 else 0 := by
    have hne (a b : Fin (2 * m)) : pairsMatrix ℝ (2 * m) a b ≠ 0 ↔ b = partner m a := by
      rw [pairsMatrix_apply, Fin.ext_iff, coe_partner]
      split_ifs <;> simp <;> omega
    split_ifs with h
    · have h0 := term_pairsMatrix_nonneg σ (even_two_mul m)
      refine (pow_eq_one_iff_of_nonneg h0 two_ne_zero).1 ?_
      rw [mul_pow, ← prod_pow, prod_eq_one fun i _ => (sq _).trans
        (pairsMatrix_mul_self_of_ne_zero ((hne _ _).2 (mem_centralizer_partner.1 h i))), mul_one,
        ← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one]
    · obtain ⟨i, hi⟩ := not_forall.1 (mt mem_centralizer_partner.2 h)
      exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (not_not.1 (mt (hne _ _).1 hi)))
  rw [pairSum, sum_congr rfl fun σ _ => key σ, sum_boole, ← Fintype.card_subtype]
  exact_mod_cast Nat.card_eq_fintype_card.symm.trans (card_centralizer_partner m)

/-- The square of the pair sum of a skew matrix; the pair sum is `2 ^ m * m!` times the
Pfaffian. -/
theorem pairSum_sq {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} (hA : Aᵀ = -A) :
    pairSum A ^ 2 = (2 ^ m * m.factorial) ^ 2 * A.det := by
  by_cases h : A.det = 0
  · -- the shear along a vector of the kernel keeps `A` and changes the pair sum by its determinant
    obtain ⟨z, hz, hAz⟩ := exists_mulVec_eq_zero_iff.2 h
    have hzA : z ᵥ* A = 0 := by rw [← mulVec_transpose, hA, neg_mulVec, hAz, neg_zero]
    have h1 := pairSum_transpose_mul_mul (even_two_mul m) A (1 + vecMulVec z z)
    have h2 : (1 + vecMulVec z z)ᵀ * A * (1 + vecMulVec z z) = A := by
      rw [transpose_add, transpose_one, transpose_vecMulVec, add_mul, one_mul, vecMulVec_mul, hzA,
        vecMulVec_zero, add_zero, mul_add, mul_one, mul_vecMulVec, hAz, zero_vecMulVec, add_zero]
    rw [h2, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow] at h1
    have h3 : z ⬝ᵥ z * pairSum A = 0 := by linear_combination -h1
    rw [(mul_eq_zero.1 h3).resolve_left (mt dotProduct_self_eq_zero.1 hz), h, mul_zero, sq,
      mul_zero]
  · rw [← pairSum_pairsMatrix, mul_comm _ A.det]
    refine pairSum_sq_eq_det_mul A (fun v => ?_) h
    have h4 : v ⬝ᵥ Aᵀ *ᵥ v = v ⬝ᵥ A *ᵥ v := by
      rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]
    rw [hA, neg_mulVec, dotProduct_neg] at h4
    linarith

variable {M : Type*} [AddCommGroup M] [Module ℝ M] (ω : M [⋀^Fin 2]→ₗ[ℝ] ℝ)

/-- The power of a 2-form as a signed sum over the permutations of the arguments. -/
theorem wedgePow_eq_altSum : ∀ (j : ℕ) (v : Fin (2 * j) → M),
    ω.wedgePow j v = ((2 : ℝ) ^ j)⁻¹ *
      altSum (fun u => ∏ i : Fin j, ω ![u ⟨2 * i, by omega⟩, u ⟨2 * i + 1, by omega⟩]) v
  | 0, v => by simp [AlternatingMap.wedgePow, altSum]
  | j + 1, v => by
    have h := congrArg (LinearMap.mul' ℝ ℝ) (DFunLike.congr_fun
      (MultilinearMap.domCoprod_alternization_eq (ω.wedgePow j) ω) (v ∘ finSumFinEquiv))
    rw [AlternatingMap.smul_apply, map_nsmul, MultilinearMap.alternatization_apply, map_sum,
      Fintype.card_fin, Fintype.card_fin] at h
    change LinearMap.mul' ℝ ℝ ((ω.wedgePow j).domCoprod ω (v ∘ finSumFinEquiv)) = _
    have h1 : altSum (fun u => ω.wedgePow j (u ∘ Fin.castAdd 2) * ω (u ∘ Fin.natAdd (2 * j))) v =
        ((2 * j).factorial * 2) * LinearMap.mul' ℝ ℝ
          ((ω.wedgePow j).domCoprod ω (v ∘ finSumFinEquiv)) := by
      refine Eq.trans ?_ (h.trans (by simp [nsmul_eq_mul]))
      refine (Fintype.sum_equiv finSumFinEquiv.permCongr _ _ fun σ => ?_).symm
      rw [Perm.sign_permCongr, Units.smul_def, map_zsmul, zsmul_eq_mul]
      simp [Function.comp_def]
    have h2 (u : Fin 2 → M) : ω u = (2 : ℝ)⁻¹ * altSum ω u := by
      have h3 (σ : Perm (Fin 2)) : ((Perm.sign σ : ℤ) : ℝ) * ω (u ∘ σ) = ω u := by
        rw [ω.map_perm, Units.smul_def, zsmul_eq_mul, ← mul_assoc, sign_mul_sign, one_mul]
      simp [altSum, h3, Fintype.card_perm]
    have h3 := altSum_altSum_mul_altSum (fun u : Fin (2 * j) → M => ∏ i : Fin j,
      ω ![u ⟨2 * i, by omega⟩, u ⟨2 * i + 1, by omega⟩]) ω v
    have h4 : altSum (fun u => ω.wedgePow j (u ∘ Fin.castAdd 2) * ω (u ∘ Fin.natAdd (2 * j))) v =
        ((2 : ℝ) ^ (j + 1))⁻¹ * altSum (fun u => altSum (fun u : Fin (2 * j) → M => ∏ i : Fin j,
          ω ![u ⟨2 * i, by omega⟩, u ⟨2 * i + 1, by omega⟩]) (u ∘ Fin.castAdd 2) *
            altSum ω (u ∘ Fin.natAdd (2 * j))) v := by
      rw [altSum, altSum, mul_sum]
      refine sum_congr rfl fun σ _ => ?_
      rw [wedgePow_eq_altSum j, h2 (_ ∘ Fin.natAdd (2 * j)), pow_succ, mul_inv]
      ring
    rw [h3, h1, Nat.factorial_two, Nat.cast_mul, Nat.cast_ofNat, mul_left_comm] at h4
    refine (mul_left_cancel₀ (by positivity) h4).trans ?_
    congr 2
    funext u
    rw [Fin.prod_univ_castSucc]
    congr 2
    funext i
    fin_cases i <;> rfl

/-- **The Pfaffian**: for `2 m` vectors the square of `ω ^ m / m!` is the determinant of the matrix
of values of `ω`. -/
theorem sq_wedgePow (v : Fin (2 * m) → M) :
    (ω.wedgePow m v / m.factorial) ^ 2 = (of fun i j => ω ![v i, v j]).det := by
  have h : ω.wedgePow m v = ((2 : ℝ) ^ m)⁻¹ * pairSum (of fun i j => ω ![v i, v j]) := by
    rw [wedgePow_eq_altSum, altSum, pairSum]
    refine congrArg _ (sum_congr rfl fun σ _ => congrArg _ ?_)
    exact Fintype.prod_equiv (finCongr (by omega)) _ _ fun i => rfl
  have hA : (of fun i j => ω ![v i, v j])ᵀ = -of fun i j => ω ![v i, v j] := by
    ext i j
    have h := ω.map_swap ![v i, v j] (i := 0) (j := 1) (by decide)
    rwa [show ![v i, v j] ∘ Equiv.swap (0 : Fin 2) 1 = ![v j, v i] from by
      funext k; fin_cases k <;> rfl] at h
  rw [h, div_pow, mul_pow, pairSum_sq hA]
  field_simp

end Checks.TwoFormPower
