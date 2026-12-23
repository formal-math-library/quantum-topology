import Canon.AlgebraicTopology.ComplexOriented.ComplexCobordism

noncomputable section

open CategoryTheory Opposite TopPair SequentialPrespectrum

namespace HT.Witnesses.AlgebraicTopology.ComplexOriented.ComplexCobordism

namespace ThomStages

open Topology unitInterval Matrix OnePoint

section Block

variable {𝕜 : Type} [CommRing 𝕜] {k : ℕ} (P : Matrix (Fin k) (Fin k) 𝕜) (c : 𝕜)

theorem blockExtend_castSucc_castSucc (i j : Fin k) :
    blockExtend P c i.castSucc j.castSucc = P i j := by
  simp [blockExtend, finSumFinEquiv_symm_apply_castSucc]

theorem blockExtend_castSucc_last (i : Fin k) : blockExtend P c i.castSucc (Fin.last k) = 0 := by
  simp [blockExtend, finSumFinEquiv_symm_apply_castSucc, finSumFinEquiv_symm_last]

theorem blockExtend_last_castSucc (j : Fin k) : blockExtend P c (Fin.last k) j.castSucc = 0 := by
  simp [blockExtend, finSumFinEquiv_symm_apply_castSucc, finSumFinEquiv_symm_last]

theorem blockExtend_last_last : blockExtend P c (Fin.last k) (Fin.last k) = c := by
  simp [blockExtend, finSumFinEquiv_symm_last]

/-- `(P ⊕ c)(v, x) = (P v, c x)`. -/
theorem blockExtend_mulVec_snoc (v : Fin k → 𝕜) (x : 𝕜) :
    blockExtend P c *ᵥ Fin.snoc (α := fun _ => 𝕜) v x =
      Fin.snoc (α := fun _ => 𝕜) (P *ᵥ v) (c * x) := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    simp [mulVec, dotProduct, Fin.sum_univ_castSucc, blockExtend_last_castSucc,
      blockExtend_last_last]
  | cast i =>
    simp [mulVec, dotProduct, Fin.sum_univ_castSucc, blockExtend_castSucc_castSucc,
      blockExtend_castSucc_last]

theorem trace_blockExtend : (blockExtend P c).trace = P.trace + c := by
  simp [Matrix.trace, Fin.sum_univ_castSucc, blockExtend_castSucc_castSucc, blockExtend_last_last]

end Block

/-- `0 ∈ Gr₀(𝕜⁰)`: the zero-dimensional stage is nonempty. -/
theorem zero_mem_grassmannian (𝕜 : Type) [RCLike 𝕜] :
    (0 : Matrix (Fin 0) (Fin 0) 𝕜) ∈ grassmannian 𝕜 0 0 :=
  ⟨Matrix.isHermitian_zero, mul_zero 0, Matrix.rank_zero⟩

section Grassmannian

variable {𝕜 : Type} [RCLike 𝕜] {k : ℕ}

/-- For an idempotent matrix, the rank is the trace. -/
theorem rank_eq_trace_of_idem {P : Matrix (Fin k) (Fin k) 𝕜} (h : P * P = P) :
    (P.rank : 𝕜) = P.trace := by
  have hP : IsIdempotentElem P.mulVecLin := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, h]
  rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_apply',
    ((LinearMap.isProj_range_iff_isIdempotentElem _).2 hP).trace, Matrix.rank]

/-- `P ∈ Gr_n(𝕜ᵏ)`, `c ∈ {0, 1}` ⟹ `P ⊕ c` is a Hermitian idempotent. -/
theorem blockExtend_herm_idem {P : Matrix (Fin k) (Fin k) 𝕜} {n : ℕ}
    (hP : P ∈ SequentialPrespectrum.grassmannian 𝕜 n k) {c : 𝕜} (hc : star c = c)
    (hcc : c * c = c) :
    (blockExtend P c).IsHermitian ∧ blockExtend P c * blockExtend P c = blockExtend P c := by
  refine ⟨?_, ?_⟩
  · ext i j
    rw [conjTranspose_apply]
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp [blockExtend_last_last, hc]
      | cast j => simp [blockExtend_last_castSucc, blockExtend_castSucc_last]
    | cast i =>
      induction j using Fin.lastCases with
      | last => simp [blockExtend_last_castSucc, blockExtend_castSucc_last]
      | cast j =>
        rw [blockExtend_castSucc_castSucc, blockExtend_castSucc_castSucc]
        exact congrFun (congrFun hP.1 i) j
  · ext i j
    rw [mul_apply, Fin.sum_univ_castSucc]
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp [blockExtend_last_last, blockExtend_last_castSucc,
          blockExtend_castSucc_last, hcc]
      | cast j => simp [blockExtend_last_castSucc, blockExtend_last_last]
    | cast i =>
      induction j using Fin.lastCases with
      | last => simp [blockExtend_castSucc_last, blockExtend_last_last]
      | cast j =>
        simp only [blockExtend_castSucc_castSucc, blockExtend_castSucc_last, zero_mul, add_zero]
        exact congrFun (congrFun hP.2.1 i) j

theorem blockExtend_zero_mem {P : Matrix (Fin k) (Fin k) 𝕜} {n : ℕ}
    (hP : P ∈ SequentialPrespectrum.grassmannian 𝕜 n k) :
    blockExtend P 0 ∈ SequentialPrespectrum.grassmannian 𝕜 n (k + 1) := by
  obtain ⟨h1, h2⟩ := blockExtend_herm_idem hP (star_zero _) (mul_zero _)
  refine ⟨h1, h2, Nat.cast_injective (R := 𝕜) ?_⟩
  rw [rank_eq_trace_of_idem h2, trace_blockExtend, ← rank_eq_trace_of_idem hP.2.1, hP.2.2,
    add_zero]

theorem blockExtend_one_mem {P : Matrix (Fin k) (Fin k) 𝕜} {n : ℕ}
    (hP : P ∈ SequentialPrespectrum.grassmannian 𝕜 n k) :
    blockExtend P 1 ∈ SequentialPrespectrum.grassmannian 𝕜 (n + 1) (k + 1) := by
  obtain ⟨h1, h2⟩ := blockExtend_herm_idem hP (star_one _) (mul_one _)
  refine ⟨h1, h2, Nat.cast_injective (R := 𝕜) ?_⟩
  rw [rank_eq_trace_of_idem h2, trace_blockExtend, ← rank_eq_trace_of_idem hP.2.1, hP.2.2,
    Nat.cast_succ]

end Grassmannian

end ThomStages

end HT.Witnesses.AlgebraicTopology.ComplexOriented.ComplexCobordism

