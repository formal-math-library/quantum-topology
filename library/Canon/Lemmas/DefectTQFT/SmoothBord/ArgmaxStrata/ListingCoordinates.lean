/-
Linear coordinates for a listing of linear functions.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.ArgmaxStrata.Cone

/-!
# Coordinates for a listing

A flag of faces of a simplex lists the vertices. The linear functions that belong to the vertices
then give coordinates: differences of consecutive functions. Their sign is that of the listing.

## Main definition

* `OrientedStratified.listingMatrix`: the change of coordinates.

## Main result

* `OrientedStratified.exists_listing_coordinates`
-/

open Finset SignedModel
open scoped InnerProductSpace

noncomputable section

namespace OrientedStratified

variable {n j : ℕ}

/-- The matrix that replaces the differences of `n + 2` numbers, taken with the first one and up to
the sign `s`, by those of which a flag of faces of a simplex has the coordinates: the last `j` but
one are differences of consecutive numbers, and the last one is that of the first and the last. -/
def listingMatrix (n j : ℕ) (s : ℤˣ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i i' =>
  if i' = i then if i + j < n then 1 else if i = Fin.last n then -sign s else sign s
  else if n ≤ i + j ∧ (i' : ℕ) = i + 1 then -sign s else 0

theorem det_listingMatrix (hj : j ≤ n) (s : ℤˣ) :
    (listingMatrix n j s).det = -sign (s ^ (j + 1)) := by
  rw [Matrix.det_of_isUpperTriangular fun i i' h => ?_]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [Fin.prod_univ_castSucc]
    have h1 (i : Fin (k + j)) : listingMatrix (k + j) j s i.castSucc i.castSucc =
        (fun i : ℕ => if i < k then (1 : ℝ) else sign s) i := by
      simp [listingMatrix, (Fin.castSucc_lt_last i).ne]
    rw [prod_congr rfl fun i _ => h1 i, Fin.prod_univ_eq_prod_range
      (fun i : ℕ => if i < k then (1 : ℝ) else sign s), prod_range_add]
    rw [prod_congr rfl fun i hi => if_pos (mem_range.1 hi)]
    simp [listingMatrix, sign, pow_succ]
  · simp only [id_eq] at h
    rw [listingMatrix, if_neg h.ne, if_neg]
    rintro ⟨-, h'⟩
    have := Fin.lt_def.1 h
    omega

/-- **Coordinates for a listing.** For a listing `τ` of linear functions there are linear
coordinates: at first differences with the first function, up to the sign `s`, then differences of
consecutive functions, and the difference of the first and the last one. -/
theorem exists_listing_coordinates (hj : j ≤ n) (s : ℤˣ) (p : Fin (n + 2) → Euc (n + 1))
    (τ : Equiv.Perm (Fin (n + 2))) : ∃ T : Euc (n + 1) →L[ℝ] Euc (n + 1),
      T.det = -(sign (s ^ (j + 1)) * sign τ.sign * (signedDiff s p).det) ∧
      (∀ y (i : Fin (n + 1)), i + j < n →
        T y i = sign s * (⟪p (τ i.succ), y⟫_ℝ - ⟪p (τ 0), y⟫_ℝ)) ∧
      (∀ y (i : Fin n), n ≤ i + j →
        T y i.castSucc = ⟪p (τ i.succ.castSucc), y⟫_ℝ - ⟪p (τ i.succ.succ), y⟫_ℝ) ∧
      ∀ y, T y (Fin.last n) = ⟪p (τ 0), y⟫_ℝ - ⟪p (τ (Fin.last (n + 1))), y⟫_ℝ := by
  let M := (Matrix.toEuclideanLin (listingMatrix n j s)).toContinuousLinearMap
  have hM (z : Euc (n + 1)) (i) : M z i = ∑ i', listingMatrix n j s i i' * z i' := rfl
  have hs : sign s * sign s = 1 := sign_mul_self s
  refine ⟨M ∘L signedDiff s (p ∘ τ), ?_, fun y i hi => ?_, fun y i hi => ?_, fun y => ?_⟩
  · have h1 : M.det = -sign (s ^ (j + 1)) := by
      change LinearMap.det (Matrix.toEuclideanLin _) = _
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, det_listingMatrix hj]
    have h2 : (M ∘L signedDiff s (p ∘ τ)).det = M.det * (signedDiff s (p ∘ τ)).det :=
      LinearMap.det_comp _ _
    rw [h2, h1, det_signedDiff, det_signedDiff, PL.det_simplexFrame_comp_perm, Units.smul_def,
      zsmul_eq_mul]
    simp only [sign]
    ring
  · rw [ContinuousLinearMap.comp_apply, hM, Fintype.sum_eq_single i fun i' hi' => ?_,
      signedDiff_apply, listingMatrix, if_pos rfl, if_pos hi, one_mul]
    · rfl
    · rw [listingMatrix, if_neg hi', if_neg fun h => hi.not_ge h.1, zero_mul]
  · have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ).ne
    rw [ContinuousLinearMap.comp_apply, hM, Fintype.sum_eq_add _ _ hne fun i' hi' => ?_,
      signedDiff_apply, signedDiff_apply, listingMatrix, listingMatrix, if_pos rfl,
      if_neg (by simpa using hi), if_neg (Fin.castSucc_lt_last i).ne, if_neg hne.symm,
      if_pos ⟨by simpa using hi, by simp⟩]
    · simp only [Function.comp_apply, Fin.succ_castSucc]
      linear_combination (⟪p (τ i.succ.castSucc), y⟫_ℝ - ⟪p (τ i.succ.succ), y⟫_ℝ) * hs
    · rw [listingMatrix, if_neg hi'.1,
        if_neg fun h => hi'.2 (Fin.ext (by simpa using h.2)), zero_mul]
  · rw [ContinuousLinearMap.comp_apply, hM, Fintype.sum_eq_single (Fin.last n) fun i' hi' => ?_,
      signedDiff_apply, listingMatrix, if_pos rfl, if_neg (by simp), if_pos rfl]
    · simp only [Function.comp_apply, Fin.succ_last]
      linear_combination (⟪p (τ 0), y⟫_ℝ - ⟪p (τ (Fin.last (n + 1))), y⟫_ℝ) * hs
    · rw [listingMatrix, if_neg hi', if_neg fun h => ?_, zero_mul]
      have := i'.2
      simp at h
      omega

end OrientedStratified

end
