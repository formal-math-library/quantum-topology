import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.GroupTheory.Perm.Fin

noncomputable section

namespace FlatConnection.SUnModuli.CheckPfaffianSquare

open Matrix

/-- `2 i < 2 m` for `i < m`, the index `2 i` of the Pfaffian sum. -/
theorem two_mul_lt {m : ℕ} (i : Fin m) : 2 * (i : ℕ) < 2 * m := by omega

/-- `2 i + 1 < 2 m` for `i < m`, the index `2 i + 1` of the Pfaffian sum. -/
theorem two_mul_add_one_lt {m : ℕ} (i : Fin m) : 2 * (i : ℕ) + 1 < 2 * m := by omega

/-- For a real antisymmetric `A` (`Aᵀ = -A`) the quadratic form `v ↦ v ⬝ A v` vanishes. -/
theorem dotProduct_mulVec_self_of_transpose_eq_neg {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (hA : Aᵀ = -A) (v : n → ℝ) : v ⬝ᵥ (A *ᵥ v) = 0 := by
  have h : v ⬝ᵥ (Aᵀ *ᵥ v) = v ⬝ᵥ (A *ᵥ v) := by
    rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]
  rw [hA, neg_mulVec, dotProduct_neg] at h
  linarith

/-- For a real antisymmetric `A` and every real `s`, `1 + s A` is invertible:
`v ⬝ (1 + s A) v = v ⬝ v`. -/
theorem det_one_add_smul_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : Aᵀ = -A) (s : ℝ) : (1 + s • A).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hAv⟩ := exists_mulVec_eq_zero_iff.mpr h
  have h0 : v ⬝ᵥ ((1 + s • A) *ᵥ v) = v ⬝ᵥ v := by
    rw [add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_mulVec_self_of_transpose_eq_neg A hA v, smul_zero, add_zero]
  rw [hAv, dotProduct_zero] at h0
  exact hv (dotProduct_self_eq_zero.mp h0.symm)

/-- For a real antisymmetric `A` and every real `s`, `0 < det (1 + s A)`: the determinant never
vanishes on the line `s ↦ 1 + s A` and is `1` at `s = 0`. -/
theorem det_one_add_smul_pos {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : Aᵀ = -A) (s : ℝ) : 0 < (1 + s • A).det := by
  set f : ℝ → ℝ := fun s => (1 + s • A).det with hf
  have hcont : Continuous f :=
    (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  have hne : ∀ s, f s ≠ 0 := fun s => det_one_add_smul_ne_zero A hA s
  have h0 : f 0 = 1 := by simp [hf]
  by_contra hle'
  have hle : f s ≤ 0 := not_lt.mp hle'
  rcases le_total 0 s with hs | hs
  · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hs hcont.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (f s) (f 0) from ⟨hle, by rw [h0]; norm_num⟩)
    exact hne c hc
  · obtain ⟨c, _, hc⟩ := intermediate_value_Icc hs hcont.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (f s) (f 0) from ⟨hle, by rw [h0]; norm_num⟩)
    exact hne c hc

/-- A real antisymmetric matrix (`Aᵀ = -A`) has nonnegative determinant: `0 ≤ det A`.
This is the sign half of the Pfaffian square identity
`(Σ_σ sign σ · ∏_{i<m} A(σ(2i), σ(2i+1)))² = (2^m · m!)² · det A`, proved here in every size
without that identity. So the chart density `√det Ω(eᵢ, eⱼ)` of `LiouvilleMeasure` is the square
root of a nonnegative number wherever `Ω` is antisymmetric.
Catalogue: qt-def-l-inner-product-on-holomorphic-sections. -/
theorem det_nonneg_of_transpose_eq_neg {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : Aᵀ = -A) : 0 ≤ A.det := by
  set g : ℝ → ℝ := fun t => (t • (1 : Matrix n n ℝ) + A).det with hg
  have hcont : Continuous g :=
    ((continuous_id.smul continuous_const).add continuous_const).matrix_det
  have hpos : ∀ t : ℝ, 0 < t → 0 < g t := by
    intro t ht
    have : t • (1 : Matrix n n ℝ) + A = t • (1 + t⁻¹ • A) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    simp only [hg, this, det_smul]
    exact mul_pos (pow_pos ht _) (det_one_add_smul_pos A hA _)
  have hlim : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 0)) :=
    hcont.continuousWithinAt.tendsto
  have h0 : g 0 = A.det := by simp [hg]
  rw [← h0]
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => (hpos t ht).le)

/-- The Pfaffian square identity in size `2` (`m = 1`): for a real `A` of
size `2` with `Aᵀ = -A`, `(Σ_σ sign σ · ∏_{i<1} A(σ(2i), σ(2i+1)))² = (2¹ · 1!)² · det A`.
Catalogue: qt-def-l-inner-product-on-holomorphic-sections. -/
theorem sq_sum_perm_eq_det_one (A : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ) (hA : Aᵀ = -A) :
    (∑ σ : Equiv.Perm (Fin (2 * 1)), (Equiv.Perm.sign σ : ℝ) *
      ∏ i : Fin 1, A (σ ⟨2 * i, two_mul_lt i⟩) (σ ⟨2 * i + 1, two_mul_add_one_lt i⟩)) ^ 2 =
      (2 ^ 1 * (Nat.factorial 1 : ℝ)) ^ 2 * A.det := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have h10 : A 1 0 = -A 0 1 := by
    have := congrFun (congrFun hA 0) 1
    simpa [transpose_apply] using this
  have h00 : A 0 0 = 0 := by
    have := congrFun (congrFun hA 0) 0
    rw [transpose_apply, Matrix.neg_apply] at this
    linarith
  have h11 : A 1 1 = 0 := by
    have := congrFun (congrFun hA 1) 1
    rw [transpose_apply, Matrix.neg_apply] at this
    linarith
  change (∑ σ : Equiv.Perm (Fin 2), (Equiv.Perm.sign σ : ℝ) *
      ∏ i : Fin 1, A (σ ⟨2 * i, two_mul_lt i⟩) (σ ⟨2 * i + 1, two_mul_add_one_lt i⟩)) ^ 2 =
      (2 ^ 1 * (Nat.factorial 1 : ℝ)) ^ 2 * A.det
  rw [huniv, Finset.sum_pair (by decide), det_fin_two]
  simp [h10, h00, h11]
  ring

/-- The Pfaffian square identity in size `0` (`m = 0`): the sum has the one term `1`, and `det` of
the empty matrix is `1`.
Catalogue: qt-def-l-inner-product-on-holomorphic-sections. -/
theorem sq_sum_perm_eq_det_zero (A : Matrix (Fin (2 * 0)) (Fin (2 * 0)) ℝ) (_hA : Aᵀ = -A) :
    (∑ σ : Equiv.Perm (Fin (2 * 0)), (Equiv.Perm.sign σ : ℝ) *
      ∏ i : Fin 0, A (σ ⟨2 * i, two_mul_lt i⟩) (σ ⟨2 * i + 1, two_mul_add_one_lt i⟩)) ^ 2 =
      (2 ^ 0 * (Nat.factorial 0 : ℝ)) ^ 2 * A.det := by
  have : Subsingleton (Equiv.Perm (Fin (2 * 0))) :=
    ⟨fun σ τ => Equiv.ext fun x => x.elim0⟩
  rw [Fintype.sum_subsingleton _ 1]
  simp

/-- A sum over the permutations of `Fin 4`, regrouped by `Equiv.Perm.decomposeFin`. -/
theorem sum_perm_fin_four (f : Equiv.Perm (Fin 4) → ℝ) :
    ∑ σ, f σ = ∑ p : Fin 4, ∑ q : Fin 3, ∑ r : Fin 2,
      f (Equiv.Perm.decomposeFin.symm (p, Equiv.Perm.decomposeFin.symm (q,
        Equiv.Perm.decomposeFin.symm (r, 1)))) := by
  have : Subsingleton (Equiv.Perm (Fin 1)) :=
    ⟨fun σ τ => Equiv.ext fun x => Subsingleton.elim _ _⟩
  rw [← (Equiv.Perm.decomposeFin (n := 3)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← (Equiv.Perm.decomposeFin (n := 2)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← (Equiv.Perm.decomposeFin (n := 1)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_subsingleton _ 1]

/-- `decomposeFin.symm (p, e)` at `2`, in size `4`. -/
theorem decomposeFin_symm_four_two (p : Fin 4) (e : Equiv.Perm (Fin 3)) :
    Equiv.Perm.decomposeFin.symm (p, e) 2 = Equiv.swap 0 p (e 1).succ := by
  rw [show (2 : Fin 4) = (1 : Fin 3).succ from rfl, Equiv.Perm.decomposeFin_symm_apply_succ]

/-- `decomposeFin.symm (p, e)` at `3`, in size `4`. -/
theorem decomposeFin_symm_four_three (p : Fin 4) (e : Equiv.Perm (Fin 3)) :
    Equiv.Perm.decomposeFin.symm (p, e) 3 = Equiv.swap 0 p (e 2).succ := by
  rw [show (3 : Fin 4) = (2 : Fin 3).succ from rfl, Equiv.Perm.decomposeFin_symm_apply_succ]

/-- `decomposeFin.symm (p, e)` at `2`, in size `3`. -/
theorem decomposeFin_symm_three_two (p : Fin 3) (e : Equiv.Perm (Fin 2)) :
    Equiv.Perm.decomposeFin.symm (p, e) 2 = Equiv.swap 0 p (e 1).succ := by
  rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, Equiv.Perm.decomposeFin_symm_apply_succ]

/-- The Pfaffian square identity in size `4` (`m = 2`): for a real `A` of
size `4` with `Aᵀ = -A`, `(Σ_σ sign σ · ∏_{i<2} A(σ(2i), σ(2i+1)))² = (2² · 2!)² · det A`.
The sum is `8 (A₀₁A₂₃ − A₀₂A₁₃ + A₀₃A₁₂)` and `det A = (A₀₁A₂₃ − A₀₂A₁₃ + A₀₃A₁₂)²`.
Catalogue: qt-def-l-inner-product-on-holomorphic-sections. -/
theorem sq_sum_perm_eq_det_two (A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ) (hA : Aᵀ = -A) :
    (∑ σ : Equiv.Perm (Fin (2 * 2)), (Equiv.Perm.sign σ : ℝ) *
      ∏ i : Fin 2, A (σ ⟨2 * i, two_mul_lt i⟩) (σ ⟨2 * i + 1, two_mul_add_one_lt i⟩)) ^ 2 =
      (2 ^ 2 * (Nat.factorial 2 : ℝ)) ^ 2 * A.det := by
  have hA' : ∀ i j, A j i = -A i j := fun i j => by
    have := congrFun (congrFun hA i) j
    rwa [transpose_apply, Matrix.neg_apply] at this
  have hd : ∀ i, A i i = 0 := fun i => by linarith [hA' i i]
  have hprod : ∀ σ : Equiv.Perm (Fin 4), ∏ i : Fin 2,
      A (σ ⟨2 * i, two_mul_lt i⟩) (σ ⟨2 * i + 1, two_mul_add_one_lt i⟩) =
      A (σ 0) (σ 1) * A (σ 2) (σ 3) := fun σ => by
    rw [Fin.prod_univ_two]
    rfl
  have hS : (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
      ∏ i : Fin 2, A (σ ⟨2 * i, two_mul_lt i⟩) (σ ⟨2 * i + 1, two_mul_add_one_lt i⟩)) =
      8 * (A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2) := by
    simp only [hprod]
    rw [sum_perm_fin_four]
    simp [Fin.sum_univ_succ, Equiv.Perm.decomposeFin.symm_sign,
      Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_one,
      decomposeFin_symm_four_two, decomposeFin_symm_four_three, decomposeFin_symm_three_two,
      Equiv.swap_apply_def, show (2 : Fin 3).succ = 3 from rfl]
    rw [hA' 0 1, hA' 0 2, hA' 0 3, hA' 1 2, hA' 1 3, hA' 2 3]
    ring
  change (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) *
      ∏ i : Fin 2, A (σ ⟨2 * i, two_mul_lt i⟩) (σ ⟨2 * i + 1, two_mul_add_one_lt i⟩)) ^ 2 =
      (2 ^ 2 * (Nat.factorial 2 : ℝ)) ^ 2 * A.det
  rw [hS]
  have hdet : A.det = (A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2) ^ 2 := by
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, det_fin_three, Fin.succAbove]
    rw [hA' 0 1, hA' 0 2, hA' 0 3, hA' 1 2, hA' 1 3, hA' 2 3, hd 0, hd 1, hd 2, hd 3]
    ring
  rw [hdet]
  norm_num
  ring

/-- The Pfaffian square identity, for `m ≤ 2` only: for a real `A` of size `2m` with
`Aᵀ = -A`, `(Σ_σ sign σ · ∏_{i<m} A(σ(2i), σ(2i+1)))² = (2^m · m!)² · det A`.
Catalogue: qt-def-l-inner-product-on-holomorphic-sections. -/
theorem sq_sum_perm_eq_det_of_le_two {m : ℕ} (hm : m ≤ 2)
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) (hA : Aᵀ = -A) :
    (∑ σ : Equiv.Perm (Fin (2 * m)), (Equiv.Perm.sign σ : ℝ) *
      ∏ i : Fin m, A (σ ⟨2 * i, two_mul_lt i⟩) (σ ⟨2 * i + 1, two_mul_add_one_lt i⟩)) ^ 2 =
      (2 ^ m * (Nat.factorial m : ℝ)) ^ 2 * A.det := by
  interval_cases m
  · exact sq_sum_perm_eq_det_zero A hA
  · exact sq_sum_perm_eq_det_one A hA
  · exact sq_sum_perm_eq_det_two A hA

/-- A real antisymmetric matrix (`Aᵀ = -A`) of odd size has determinant `0`:
`det A = det Aᵀ = det (-A) = (-1)ⁿ det A = -det A`. In odd `dim E` there is no `m` with
`dim E = 2m`, and an antisymmetric `Ω` gives `LiouvilleMeasure` the chart density `√0 = 0`.
Catalogue: qt-def-l-inner-product-on-holomorphic-sections. -/
theorem det_eq_zero_of_transpose_eq_neg_of_odd {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : Aᵀ = -A) (hn : Odd (Fintype.card n)) : A.det = 0 := by
  have h : A.det = -A.det :=
    calc A.det = Aᵀ.det := (det_transpose A).symm
      _ = (-A).det := by rw [hA]
      _ = -A.det := by rw [det_neg, hn.neg_one_pow, neg_one_mul]
  linarith

end FlatConnection.SUnModuli.CheckPfaffianSquare
