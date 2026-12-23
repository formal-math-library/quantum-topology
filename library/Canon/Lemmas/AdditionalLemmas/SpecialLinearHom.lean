import Canon.Skein.Cluster.FockGoncharov.Pinning

/-!
# Homomorphisms from `SL₂(K)` are injective once opposite unipotents are independent

Let `φ : SL₂(K) → G` send the upper unipotents into `U`, the lower ones into `V` and the diagonal
matrices into `H`, where `U ⊓ V = ⊥` and `U ⊓ H = ⊥`. If `φ` is injective on the diagonal matrices
and does not kill the Weyl element, then it is injective.
-/

open Matrix MatrixGroups Matrix.SpecialLinearGroup

namespace AdditionalLemmas.SpecialLinearHom

variable {K : Type*} [Field K]

/-- The Weyl element carries `x(-b)` to `y(b)`. -/
theorem lowerUnipotent_mul_weylElement (b : K) :
    lowerUnipotent b * weylElement = weylElement * upperUnipotent (-b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weylElement, Matrix.mul_apply, Fin.sum_univ_two]

/-- The antidiagonal part `x(-a/c) g x(-d/c)` of `g = (a b; c d)` carries `x(-s/c²)` to `y(s)`. -/
theorem lowerUnipotent_mul_antidiagonal {g : SL(2, K)} (hc : g 1 0 ≠ 0) (s : K) :
    lowerUnipotent s *
        (upperUnipotent (-(g 0 0 / g 1 0)) * g * upperUnipotent (-(g 1 1 / g 1 0))) =
      upperUnipotent (-(g 0 0 / g 1 0)) * g * upperUnipotent (-(g 1 1 / g 1 0)) *
        upperUnipotent (-(s / g 1 0 ^ 2)) := by
  have hdet := g.det_coe
  rw [det_fin_two] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [SpecialLinearGroup.coe_mul, coe_upperUnipotent, coe_lowerUnipotent, mul_apply,
      Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    field_simp <;> grind

/-- An upper triangular matrix is a diagonal one times an upper unipotent. -/
theorem eq_diagonalUnit_mul_upperUnipotent {g : SL(2, K)} (hc : g 1 0 = 0) :
    ∃ t : Kˣ, ∃ b : K, g = diagonalUnit t * upperUnipotent b := by
  have hdet := g.det_coe
  rw [det_fin_two, hc, mul_zero, sub_zero] at hdet
  refine ⟨Units.mkOfMulEqOne _ _ hdet, g 0 1 / g 0 0, ?_⟩
  have h0 : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; field_simp
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hc]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, Units.mkOfMulEqOne]

variable {G : Type*} [Group G] {φ : SL(2, K) →* G} {U V H : Subgroup G}

/-- A homomorphism from `SL₂(K)` is injective if it separates upper unipotents from lower ones and
from diagonal matrices, is injective on the diagonal matrices and keeps the Weyl element. -/
theorem injective_of_disjoint (hU : ∀ a, φ (upperUnipotent a) ∈ U)
    (hV : ∀ b, φ (lowerUnipotent b) ∈ V) (hH : ∀ t, φ (diagonalUnit t) ∈ H) (hUV : U ⊓ V = ⊥)
    (hUH : U ⊓ H = ⊥) (hd : ∀ t, φ (diagonalUnit t) = 1 → t = 1) (hw : φ weylElement ≠ 1) :
    Function.Injective φ := by
  have key : ∀ g, φ g = 1 → g 1 0 = 0 := fun g hg => by
    by_contra hc
    have hn : φ (upperUnipotent (-(g 0 0 / g 1 0)) * g * upperUnipotent (-(g 1 1 / g 1 0))) ∈ U := by
      rw [map_mul, map_mul, hg, mul_one]
      exact U.mul_mem (hU _) (hU _)
    have hy : ∀ s, φ (lowerUnipotent s) = 1 := fun s => by
      rw [← Subgroup.mem_bot, ← hUV]
      refine ⟨?_, hV s⟩
      have h := congrArg φ (lowerUnipotent_mul_antidiagonal hc s)
      rw [map_mul, map_mul _ _ (upperUnipotent (-(s / g 1 0 ^ 2)))] at h
      exact (U.mul_mem_cancel_right hn).1 (h ▸ U.mul_mem hn (hU _))
    have hx : φ (upperUnipotent (-1)) = 1 := by
      have h := congrArg φ (lowerUnipotent_mul_weylElement (1 : K))
      rw [map_mul, map_mul, hy, one_mul] at h
      exact mul_eq_left.1 h.symm
    exact hw (by rw [weylElement, map_mul, map_mul, hy, hx, one_mul, one_mul])
  refine (injective_iff_map_eq_one φ).2 fun g hg => ?_
  obtain ⟨t, b, rfl⟩ := eq_diagonalUnit_mul_upperUnipotent (key g hg)
  rw [map_mul] at hg
  have ht : φ (diagonalUnit t) = 1 := by
    rw [← Subgroup.mem_bot, ← hUH]
    exact ⟨eq_inv_of_mul_eq_one_left hg ▸ U.inv_mem (hU b), hH t⟩
  rw [ht, one_mul] at hg
  obtain rfl := hd t ht
  have hb : φ (lowerUnipotent (-b)) = 1 := by
    have h := congrArg φ (lowerUnipotent_mul_weylElement (-b))
    rw [map_mul, map_mul, neg_neg, hg, mul_one] at h
    exact mul_eq_right.1 h
  have hb0 : -b = 0 := by simpa using key _ hb
  rw [neg_eq_zero] at hb0
  subst hb0
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end AdditionalLemmas.SpecialLinearHom
