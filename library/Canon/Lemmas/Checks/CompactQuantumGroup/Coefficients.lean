import Canon.Lemmas.StandardForms.CompactQuantumGroup.Decomposition.FiniteMultiplier

/-!
# Finite-dimensional corepresentations as matrices

Bichon, De Rijdt and Vaes work with multipliers: a unitary `v` in the multiplier algebra of
`K(H) ⊗ A` corepresents `(A, Δ)` when `(id ⊗ Δ) v = v₁₂ v₁₃`.

* `Checks.CompactQuantumGroup.isUnitaryCorepresentation_iff_matrix`: in an orthonormal basis of a
  finite-dimensional `H` these are the unitary matrices with `Δ v_ij = ∑ k, v_ik ⊗ v_kj`, which is
  `CompactMatrixQuantumGroup.IsUnitaryCorepMatrix`.
-/

noncomputable section

open MultiplierAlgebra CStarMinTensor CompactMatrixQuantumGroup QuantumCorep
open StandardForms.CompactQuantumGroup
open scoped InnerProductSpace

universe u

namespace Checks.CompactQuantumGroup

variable {A H : Type u} [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}

/-- A multiplier of `K(H) ⊗ A` is determined by its coefficients. -/
theorem eq_of_coeff {e : H} (he : ‖e‖ = 1) {v w : 𝓜(ℂ, compactTensor H A)}
    (h : ∀ ξ η, coeff e v ξ η = coeff e w ξ η) : v = w := by
  refine DoubleCentralizer.ext_fst fun x ↦ congrFun (congrArg DFunLike.coe
    (compactTensor_clm_ext (S := v.fst) (T := w.fst) fun p q a ↦ ?_)) x
  rw [rankOneTmul_eq_mul he, v.fst_mul_right, w.fst_mul_right]
  congr 1
  exact eq_of_entry he fun y z ↦ by rw [entry_fst_col he, entry_fst_col he, h]

/-- In an orthonormal basis of a finite-dimensional Hilbert space, the unitary corepresentations
are the multipliers whose coefficients on the basis form a unitary corepresentation matrix. -/
theorem isUnitaryCorepresentation_iff_matrix {m : ℕ} (b : OrthonormalBasis (Fin m) ℂ H)
    (v : 𝓜(ℂ, compactTensor H A)) :
    IsUnitaryCorepresentation Δ v ↔ ∃ w : Matrix (Fin m) (Fin m) A,
      IsUnitaryCorepMatrix Δ w ∧ ∀ i j, IsMatrixCoefficient v (b i) (b j) (w i j) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · have hH : Subsingleton H := b.toBasis.repr.toEquiv.subsingleton
    have h1 : (v : 𝓜(ℂ, compactTensor H A)) =
        ((matrixElement b (1 : Matrix (Fin 0) (Fin 0) A) : compactTensor H A) :
          𝓜(ℂ, compactTensor H A)) := by
      refine DoubleCentralizer.ext_fst fun x ↦ congrFun (congrArg DFunLike.coe
        (compactTensor_clm_ext fun p q a ↦ ?_)) x
      rw [show rankOneTmul p q a = 0 from Subtype.ext (by
        rw [coe_rankOneTmul, Subsingleton.elim p 0]; simp [tmul]), map_zero, map_zero]
    have hw : IsUnitaryCorepMatrix Δ (1 : Matrix (Fin 0) (Fin 0) A) :=
      ⟨one_mem _, fun i ↦ i.elim0⟩
    exact ⟨fun _ ↦ ⟨1, hw, fun i ↦ i.elim0⟩,
      fun _ ↦ h1 ▸ isUnitaryCorepresentation_matrixElement b hw⟩
  have he : ‖b ⟨0, hm⟩‖ = 1 := b.norm_eq_one _
  set e := b ⟨0, hm⟩
  constructor
  · intro hv
    have h0 (x : H) (hx : ∀ k, ⟪b k, x⟫_ℂ = 0) : x = 0 := by
      rw [← b.sum_repr' x]
      simp [hx]
    have hcol (x : H) (hx : ∀ k, ⟪b k, x⟫_ℂ = 0) (k : Fin m) : coeff e v x (b k) = 0 := by
      simp [h0 x hx]
    have hrow (x : H) (hx : ∀ k, ⟪b k, x⟫_ℂ = 0) (k : Fin m) : coeff e v (b k) x = 0 := by
      simp [h0 x hx]
    exact ⟨Matrix.of fun k l ↦ coeff e v (b k) (b l),
      ⟨coeffMatrix_mem_unitary he b.orthonormal hcol hrow hv.1,
        comul_coeff he b.orthonormal hcol hv⟩, fun i j ↦ isMatrixCoefficient_coeff he _ _⟩
  · rintro ⟨w, hw, hvw⟩
    have h : v = (matrixElement b w : compactTensor H A) := eq_of_coeff he fun ξ η ↦
      sesquilinear_ext b (fun k l ↦ by
        rw [coeff_matrixElement b he, ← eq_coeff_of_isMatrixCoefficient he (hvw k l)]) ξ η
    exact h ▸ isUnitaryCorepresentation_matrixElement b hw

end Checks.CompactQuantumGroup

end
