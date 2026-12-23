import Canon.Geometry.Hyperbolic.ThickThin


namespace ThickThin.ProductsNotClosed

open Matrix Hyperboloid

theorem exists_generator_sq_not_mem :
    ∃ g : GL (Fin 3) ℝ, (g : Matrix (Fin 3) (Fin 3) ℝ) = !![1, 0, 0; 0, 0, -1; 0, 1, 0] ∧
      ∀ (Γ : Subgroup (GL (Fin 3) ℝ)) (hΓ : Γ ≤ lorentzGroup 2), g ∈ Γ →
        g ∈ {k : GL (Fin 3) ℝ | k ∈ Γ ∧
          hyperbolicDist ![1, 0, 0] ((k : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![1, 0, 0]) ≤ √2 ∧
          IsDerivNearOne (k : Matrix (Fin 3) (Fin 3) ℝ) ![1, 0, 0] (√2)} ∧
        g * g ∉ {k : GL (Fin 3) ℝ | k ∈ Γ ∧
          hyperbolicDist ![1, 0, 0] ((k : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![1, 0, 0]) ≤ √2 ∧
          IsDerivNearOne (k : Matrix (Fin 3) (Fin 3) ℝ) ![1, 0, 0] (√2)} ∧
        ∀ hx : (![1, 0, 0] : Fin 3 → ℝ) ∈ upperSheet 2,
          g * g ∈ nearIdentitySubgroup' Γ hΓ (√2) ![1, 0, 0] hx := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, -1; 0, 1, 0]
  let N : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 1; 0, -1, 0]
  let y : Fin 3 → ℝ := ![1, 0, 0]
  have hMN : M * N = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, N, Matrix.mul_apply, Fin.sum_univ_three]
  have hNM : N * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, N, Matrix.mul_apply, Fin.sum_univ_three]
  have form3 : ∀ v w : Fin 3 → ℝ,
      minkowskiForm (n := 2) v w = -(v 0 * w 0) + (v 1 * w 1 + v 2 * w 2) := by
    intro v w
    simp [minkowskiForm, Fin.sum_univ_two]
  have hMv : ∀ v : Fin 3 → ℝ, M *ᵥ v = ![v 0, -v 2, v 1] := by
    intro v
    ext i
    fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hMMv : ∀ v : Fin 3 → ℝ, (M * M) *ᵥ v = ![v 0, -v 1, -v 2] := by
    intro v
    rw [← Matrix.mulVec_mulVec, hMv, hMv]
    ext i
    fin_cases i <;> simp
  have hMy : M *ᵥ y = y := by
    rw [hMv]
    ext i
    fin_cases i <;> simp [y]
  have hMMy : (M * M) *ᵥ y = y := by
    rw [hMMv]
    ext i
    fin_cases i <;> simp [y]
  have hperp : ∀ v : Fin 3 → ℝ, minkowskiForm y v = 0 → v 0 = 0 := by
    intro v hv
    rw [form3] at hv
    simpa [y] using hv
  have hpt : ∀ w : Fin 3 → ℝ, w 0 = 0 → parallelTransport y y w = w := by
    intro w hw
    have h0 : minkowskiForm y w = 0 := by
      rw [form3]
      simp [y, hw]
    rw [parallelTransport, h0, zero_div, zero_smul, add_zero]
  have hsq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdist : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, A *ᵥ y = y → hyperbolicDist y (A *ᵥ y) ≤ √2 := by
    intro A hA
    rw [hA, hyperbolicDist, form3]
    simp [y]
  have hdM : IsDerivNearOne M y (√2) := by
    intro v hv
    have hv0 := hperp v hv
    rw [hMy, hMv, hpt _ (by simp [hv0]), form3, form3, form3, hsq]
    simp [y, hv0]
    nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
  have hndMM : ¬IsDerivNearOne (M * M) y (√2) := by
    intro hd
    have h := hd ![0, 1, 0] (by rw [form3]; simp [y])
    rw [hMMy, hMMv, hpt _ (by simp), form3, form3, form3, hsq] at h
    norm_num [y, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
  let g : GL (Fin 3) ℝ := ⟨M, N, hMN, hNM⟩
  have hg : (g : Matrix (Fin 3) (Fin 3) ℝ) = M := rfl
  have hgg : ((g * g : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) = M * M := rfl
  refine ⟨g, rfl, fun Γ _ hΓ => ?_⟩
  have hmem : g ∈ {k : GL (Fin 3) ℝ | k ∈ Γ ∧
      hyperbolicDist y ((k : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ y) ≤ √2 ∧
      IsDerivNearOne (k : Matrix (Fin 3) (Fin 3) ℝ) y (√2)} :=
    ⟨hΓ, hg ▸ hdist M hMy, hg ▸ hdM⟩
  refine ⟨hmem, fun h => hndMM (hgg ▸ h.2.2), fun hx => ?_⟩
  exact Subgroup.mul_mem _ (Subgroup.subset_closure hmem) (Subgroup.subset_closure hmem)

end ThickThin.ProductsNotClosed
