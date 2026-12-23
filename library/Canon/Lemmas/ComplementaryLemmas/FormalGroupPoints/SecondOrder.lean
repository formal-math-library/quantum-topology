import Canon.Lemmas.ComplementaryLemmas.FormalGroupPoints.Conjugates

/-!
# Addition under a formal group law up to second order

Every formal group law is `F(X, Y) = X + Y + XY·G(X, Y)`. Hence `x +_F y` and `x + y` differ by an
element of every closed ideal that contains `xy`.
-/

open Finsupp MvPowerSeries

namespace ComplementaryLemmas.FormalGroup

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [UniformSpace B]
  [IsUniformAddGroup B] [IsTopologicalRing B] [IsLinearTopology B B] [CompleteSpace B] [T2Space B]
  (F : FormalGroup A)

/-- The only term of `F(X, Y)` without `Y` is `X`. -/
theorem coeff_single_zero {n : ℕ} (hn : n ≠ 1) : F.toPowerSeries.coeff (single 0 n) = 0 := by
  have h := congrArg (PowerSeries.coeff n) F.Xzero_eq_X
  rw [PowerSeries.coeff_X, if_neg hn, PowerSeries.coeff, coeff_subst,
    finsum_eq_single _ (single 0 n)] at h
  · simpa using h
  · intro d hd
    by_cases hd₁ : d 1 = 0
    · have hd₀ : n ≠ d 0 := by
        rintro rfl
        exact hd (by ext i; fin_cases i <;> simp [hd₁])
      simp [hd₁, PowerSeries.coeff_X_pow, hd₀]
    · simp [hd₁]
  · exact HasSubst.X_zero

/-- The only term of `F(X, Y)` without `X` is `Y`. -/
theorem coeff_single_one {n : ℕ} (hn : n ≠ 1) : F.toPowerSeries.coeff (single 1 n) = 0 := by
  have h := congrArg (PowerSeries.coeff n) F.zeroX_eq_X
  rw [PowerSeries.coeff_X, if_neg hn, PowerSeries.coeff, coeff_subst,
    finsum_eq_single _ (single 1 n)] at h
  · simpa using h
  · intro d hd
    by_cases hd₁ : d 0 = 0
    · have hd₀ : n ≠ d 1 := by
        rintro rfl
        exact hd (by ext i; fin_cases i <;> simp [hd₁])
      simp [hd₁, PowerSeries.coeff_X_pow, hd₀]
    · simp [hd₁]
  · exact HasSubst.zero_X

/-- `x +_F y` and `x + y` differ by an element of every closed ideal that contains `x y`. -/
theorem evalAdd_sub_add_mem {J : Ideal B} (hJ : IsClosed (J : Set B)) {x y : B}
    (hx : IsTopologicallyNilpotent x) (hy : IsTopologicallyNilpotent y) (hxy : x * y ∈ J) :
    F.evalAdd x y - (x + y) ∈ J := by
  classical
  let _ : UniformSpace A := ⊥
  have : DiscreteUniformity A := ⟨rfl⟩
  have ha := hasEval_pair hx hy
  have h : F.evalAdd x y - (x + y) =
      eval₂ (algebraMap A B) ![x, y] (F.toPowerSeries - (X 0 + X 1)) := by
    rw [evalAdd_eq F hx hy, ← coe_eval₂Hom continuous_of_discreteTopology ha, map_sub, map_add,
      coe_eval₂Hom, eval₂_X, eval₂_X]
    rfl
  rw [h, eval₂_eq_tsum continuous_of_discreteTopology ha]
  refine tsum_mem hJ fun d => ?_
  rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_two]
  by_cases h0 : d 0 = 0
  · have hd : d = single 1 (d 1) := by ext i; fin_cases i <;> simp [h0]
    have hz : (F.toPowerSeries - (X 0 + X 1)).coeff d = 0 := by
      by_cases h1 : d 1 = 1
      · rw [hd, h1]
        simp [F.lin_coeff_Y, coeff_index_single_X]
      · rw [hd, map_sub, coeff_single_one F h1, map_add, coeff_X, coeff_X, if_neg, if_neg]
        · simp
        · intro e
          exact h1 (by simpa using congrArg (· 1) e)
        · intro e
          simpa using congrArg (· 0) e
    rw [hz, map_zero, zero_mul]
    exact J.zero_mem
  by_cases h1 : d 1 = 0
  · have hd : d = single 0 (d 0) := by ext i; fin_cases i <;> simp [h1]
    have hz : (F.toPowerSeries - (X 0 + X 1)).coeff d = 0 := by
      by_cases h0' : d 0 = 1
      · rw [hd, h0']
        simp [F.lin_coeff_X, coeff_index_single_X]
      · rw [hd, map_sub, coeff_single_zero F h0', map_add, coeff_X, coeff_X, if_neg, if_neg]
        · simp
        · intro e
          simpa using congrArg (· 1) e
        · intro e
          exact h0' (by simpa using congrArg (· 0) e)
    rw [hz, map_zero, zero_mul]
    exact J.zero_mem
  refine J.mul_mem_left _ ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h1
  have e : (![x, y] 0) ^ d 0 * (![x, y] 1) ^ d 1 = x ^ m * y ^ n * (x * y) := by
    rw [hm, hn, pow_succ, pow_succ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [e]
  exact J.mul_mem_left _ hxy

/-- The sum under `F` and the sum of finitely many elements differ by an element of every closed
ideal that contains their products. -/
theorem foldr_evalAdd_sub_sum_mem {J : Ideal B} (hJ : IsClosed (J : Set B)) {ι : Type*} {f : ι → B}
    (hf : ∀ i, IsTopologicallyNilpotent (f i)) (hfJ : ∀ i j, f i * f j ∈ J) (l : List ι) :
    l.foldr (fun i y => F.evalAdd (f i) y) 0 - (l.map f).sum ∈ J := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hs : f i * (l.map f).sum ∈ J := by
      rw [← List.sum_map_mul_left]
      exact J.toAddSubmonoid.list_sum_mem fun z hz => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hz
        exact hfJ i j
    have hm : f i * l.foldr (fun i y => F.evalAdd (f i) y) 0 ∈ J := by
      rw [← sub_add_cancel (l.foldr (fun i y => F.evalAdd (f i) y) 0) (l.map f).sum, mul_add]
      exact J.add_mem (J.mul_mem_left _ ih) hs
    have h := J.add_mem (evalAdd_sub_add_mem F hJ (hf i) (isTopologicallyNilpotent_foldr F hf l) hm)
      ih
    rwa [sub_add_eq_sub_sub, sub_add_sub_cancel, sub_sub] at h

end ComplementaryLemmas.FormalGroup
