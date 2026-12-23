import Canon.AlgebraicTopology.OrthogonalSpace.Clifford

open OrthogonalSpace OrthogonalSpace.IsometricEmbedding InnerProductSpace

namespace MonoidValuedOrthogonalSpace.PinAgreement2

/-- Composites of coordinate embeddings are coordinate embeddings.
See more: Schwede, Global homotopy theory, Construction 2.3.1 (p. 134).
Catalogue: ht-def-pin-group. -/
theorem ofEmbedding_comp_ofEmbedding {n m k : ℕ} (σ : Fin n ↪ Fin m) (τ : Fin m ↪ Fin k) :
    (ofEmbedding τ).comp (ofEmbedding σ) = ofEmbedding (σ.trans τ) := by
  apply Subtype.ext
  ext i j
  simp only [IsometricEmbedding.comp, ofEmbedding, Matrix.mul_apply, Matrix.of_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Function.Embedding.trans_apply]

/-- Two coordinate embeddings along the same injection of indices agree.
See more: Schwede, Global homotopy theory, Construction 2.3.1 (p. 134).
Catalogue: ht-def-pin-group. -/
theorem ofEmbedding_congr {n m : ℕ} {σ τ : Fin n ↪ Fin m} (h : ∀ j, (σ j : ℕ) = τ j) :
    ofEmbedding σ = ofEmbedding τ :=
  congrArg ofEmbedding (Function.Embedding.ext fun j => Fin.ext (h j))

/-- For any monoid-valued orthogonal space `M`, the components
`(x, y) ↦ M(inl)(x) · M(inr)(y)` of Construction 2.3.1 are jointly continuous.
See more: Schwede, Global homotopy theory, Construction 2.3.1 (p. 134).
Catalogue: ht-def-pin-group. -/
theorem mul_continuous (M : MonoidValuedOrthogonalSpace.{0}) (n m : ℕ) :
    Continuous fun p : M.obj n × M.obj m => M.map (inl n m) p.1 * M.map (inr n m) p.2 :=
  ((M.continuous_map n (n + m)).comp (continuous_const.prodMk continuous_fst)).mul
    ((M.continuous_map m (n + m)).comp (continuous_const.prodMk continuous_snd))

/-- For any monoid-valued orthogonal space `M`, the components of Construction 2.3.1 are
associative up to the coordinate reindexing `α : ℝ^{n+(m+k)} ≅ ℝ^{(n+m)+k}`.
See more: Schwede, Global homotopy theory, Construction 2.3.1 (p. 134).
Catalogue: ht-def-pin-group. -/
theorem mul_assoc_reindex (M : MonoidValuedOrthogonalSpace.{0}) (n m k : ℕ) (x : M.obj n)
    (y : M.obj m) (z : M.obj k) :
    M.map (inl (n + m) k) (M.map (inl n m) x * M.map (inr n m) y) * M.map (inr (n + m) k) z =
      M.map (ofEmbedding (finCongr (Nat.add_assoc n m k).symm).toEmbedding)
        (M.map (inl n (m + k)) x *
          M.map (inr n (m + k)) (M.map (inl m k) y * M.map (inr m k) z)) := by
  have h1 : (inl (n + m) k).comp (inl n m) =
      (ofEmbedding (finCongr (Nat.add_assoc n m k).symm).toEmbedding).comp (inl n (m + k)) := by
    simp only [inl, ofEmbedding_comp_ofEmbedding]
    exact ofEmbedding_congr fun j => rfl
  have h2 : (inl (n + m) k).comp (inr n m) =
      (ofEmbedding (finCongr (Nat.add_assoc n m k).symm).toEmbedding).comp
        ((inr n (m + k)).comp (inl m k)) := by
    simp only [inl, inr, ofEmbedding_comp_ofEmbedding]
    exact ofEmbedding_congr fun j => rfl
  have h3 : inr (n + m) k =
      (ofEmbedding (finCongr (Nat.add_assoc n m k).symm).toEmbedding).comp
        ((inr n (m + k)).comp (inr m k)) := by
    simp only [inr, ofEmbedding_comp_ofEmbedding]
    exact ofEmbedding_congr fun j => by
      simp only [Function.Embedding.trans_apply, Fin.natAddEmb_apply, Equiv.coe_toEmbedding,
        finCongr_apply, Fin.val_cast, Fin.val_natAdd, Nat.add_assoc]
  simp only [map_mul, ← M.map_comp]
  rw [h1, h2, h3, mul_assoc]

/-- For any monoid-valued orthogonal space `M`, the components of Construction 2.3.1 form a
bimorphism: for isometric embeddings `A : ℝⁿ → ℝ^{n'}`, `B : ℝᵐ → ℝ^{m'}` and their block sum
`A ⊕ B : ℝ^{n+m} → ℝ^{n'+m'}`, `M(A ⊕ B)(μ_{n,m}(x, y)) = μ_{n',m'}(M(A)(x), M(B)(y))`.
See more: Schwede, Global homotopy theory, Construction 2.3.1 (p. 134).
Catalogue: ht-def-pin-group. -/
theorem mul_natural (M : MonoidValuedOrthogonalSpace.{0}) {n n' m m' : ℕ}
    (A : IsometricEmbedding n n') (B : IsometricEmbedding m m') :
    ∃ s : IsometricEmbedding (n + m) (n' + m'),
      s.1 = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A.1 0 0 B.1) ∧
      ∀ (x : M.obj n) (y : M.obj m), M.map s (M.map (inl n m) x * M.map (inr n m) y) =
        M.map (inl n' m') (M.map A x) * M.map (inr n' m') (M.map B y) := by
  have hs : Matrix.conjTranspose
      (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A.1 0 0 B.1)) *
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A.1 0 0 B.1) = 1 := by
    rw [Matrix.conjTranspose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp only [A.2, B.2, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
  have hne : ∀ (a : Fin m') (b : Fin n'), Fin.natAdd n' a ≠ Fin.castAdd m' b := fun a b h => by
    have := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  have hne' : ∀ (a : Fin n') (b : Fin m'), Fin.castAdd m' a ≠ Fin.natAdd n' b :=
    fun a b h => hne b a h.symm
  have hl : IsometricEmbedding.comp ⟨_, hs⟩ (inl n m) = (inl n' m').comp A := by
    apply Subtype.ext
    ext i j
    induction i using Fin.addCases with
    | left i =>
      simp only [IsometricEmbedding.comp, inl, ofEmbedding, Matrix.mul_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Fin.castAddEmb_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        Fin.castAdd_inj]
      change (∑ b : Fin (n + m), Matrix.fromBlocks A.1 0 0 B.1
        (finSumFinEquiv.symm (Fin.castAdd m' i)) (finSumFinEquiv.symm b) *
          (if b = Fin.castAdd m j then (1 : ℝ) else 0)) = A.1 i j
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁]
    | right i =>
      simp only [IsometricEmbedding.comp, inl, ofEmbedding, Matrix.mul_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Fin.castAddEmb_apply,
        zero_mul, hne, if_false, Finset.sum_const_zero]
      change (∑ b : Fin (n + m), Matrix.fromBlocks A.1 0 0 B.1
        (finSumFinEquiv.symm (Fin.natAdd n' i)) (finSumFinEquiv.symm b) *
          (if b = Fin.castAdd m j then (1 : ℝ) else 0)) = 0
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
  have hr : IsometricEmbedding.comp ⟨_, hs⟩ (inr n m) = (inr n' m').comp B := by
    apply Subtype.ext
    ext i j
    induction i using Fin.addCases with
    | left i =>
      simp only [IsometricEmbedding.comp, inr, ofEmbedding, Matrix.mul_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Fin.natAddEmb_apply,
        mul_ite, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, hne', if_false, Finset.sum_const_zero,
        finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    | right i =>
      simp only [IsometricEmbedding.comp, inr, ofEmbedding, Matrix.mul_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Fin.natAddEmb_apply,
        mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Fin.natAdd_inj,
        finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₂]
  refine ⟨⟨_, hs⟩, rfl, fun x y => ?_⟩
  rw [map_mul, ← M.map_comp, ← M.map_comp, hl, hr, M.map_comp, M.map_comp]

end MonoidValuedOrthogonalSpace.PinAgreement2
