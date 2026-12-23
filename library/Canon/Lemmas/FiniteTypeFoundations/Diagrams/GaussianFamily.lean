import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GaussianProduct
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingSum
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.SmallPairings

/-!
# Gaussian integration of a product of finitely many series along separate sets of colours

The product of `n` series, the `i`th one Gaussian along the `i`th copy of a set of colours, is
Gaussian along all the copies with the block diagonal matrix, and its integral is the product of
the integrals.

## Main results

* `FiniteTypeFoundations.isGaussianAlong_prod`, `FiniteTypeFoundations.gaussianIntegralAlong_prod`.
-/

open Matrix

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

variable {C C₁ S : Type} [Fintype S] [DecidableEq S] {L : Matrix S S ℚ}

/-- The pairing of two empty diagrams is the empty diagram. -/
theorem JacobiSeries.pairing_one_one {C' U : Type} :
    JacobiSeries.pairing ℚ C C' U 1 1 = 1 := by
  classical
  have h : JacobiSeries.pairing ℚ C Empty U 1 1 = 1 := by
    refine GradedCompletion.ext fun n => ?_
    rw [JacobiSeries.component_pairing]
    simp only [GradedCompletion.component_one]
    rw [Finset.sum_eq_single 0 (fun i _ hi => by simp [hi]) (by simp),
      Finset.sum_eq_single 0 (fun j _ hj => by simp [hj]) (by simp)]
    simp only [if_true, SmallPairings.pairing_one_one]
    rw [DiagramSpace.one_def, DiagramSpace.degreeProj_of]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [if_neg hn, if_neg fun e => hn (by simpa using e.symm)]
  have h' := JacobiSeries.pairing_recolour_free (k := ℚ) (S := U) (id : C → C)
    (Empty.elim : Empty → C') 1 1
  rwa [h, Sum.map_id_id, JacobiSeries.recolour_id_apply, map_one (JacobiSeries.recolour ℚ _),
    map_one (JacobiSeries.recolour ℚ _)] at h'

section Empty

variable {E : Type} [Fintype E] [DecidableEq E] [IsEmpty E]

omit [DecidableEq E] in
/-- The exponential of the struts on no colours is the empty diagram. -/
theorem expStruts_of_isEmpty (M : Matrix E E ℚ) : JacobiSeries.expStruts ℚ M = 1 := by
  rw [JacobiSeries.expStruts, show (⟨_, DiagramSpace.strutsOfMatrix_mem_degreePart M⟩ :
      DiagramSpace.degreePart ℚ E 1) = 0 from Subtype.ext (by simp [DiagramSpace.strutsOfMatrix]),
    map_zero, GradedCompletion.exp_zero]

omit [DecidableEq E] in
/-- The empty diagram is Gaussian along no colours. -/
theorem isGaussianAlong_one_of_isEmpty (M : Matrix E E ℚ) :
    IsGaussianAlong M (1 : JacobiSeries ℚ (C ⊕ E)) :=
  ⟨Matrix.IsSymm.ext fun i => isEmptyElim i, by
    rw [gaussianRemainder, expStruts_of_isEmpty, map_one, one_mul]
    exact JacobiSeries.one_mem_substantial _⟩

/-- Its integral is the empty diagram. -/
theorem gaussianIntegralAlong_one_of_isEmpty (M : Matrix E E ℚ) :
    gaussianIntegralAlong M (1 : JacobiSeries ℚ (C ⊕ E)) = 1 := by
  rw [gaussianIntegralAlong, gaussianRemainder, expStruts_of_isEmpty, expStruts_of_isEmpty,
    map_one, map_one, one_mul, JacobiSeries.pairing_one_one, map_one]

end Empty

variable {n : ℕ}

/-- The copies of a set of colours, the last one apart. -/
def copiesEquiv (S : Type) (n : ℕ) : S ⊕ (S × Fin n) ≃ S × Fin (n + 1) where
  toFun := Sum.elim (fun s => (s, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (Sum.inl p.1) (fun i => Sum.inr (p.1, i)) p.2
  left_inv := by rintro (s | ⟨s, i⟩) <;> simp
  right_inv := by
    rintro ⟨s, i⟩
    induction i using Fin.cases <;> simp

omit [Fintype S] [DecidableEq S] in
/-- The block diagonal matrix with the first block apart. -/
theorem blockDiagonal_submatrix_copiesEquiv :
    (blockDiagonal fun _ : Fin (n + 1) => L).submatrix (copiesEquiv S n) (copiesEquiv S n) =
      fromBlocks L 0 0 (blockDiagonal fun _ : Fin n => L) := by
  ext i j
  rcases i with s | ⟨s, i⟩ <;> rcases j with t | ⟨t, j⟩ <;>
    simp [copiesEquiv, blockDiagonal_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

omit [Fintype S] [DecidableEq S] in
/-- The product with the first factor apart. -/
theorem prod_recolour_succ (u : Fin (n + 1) → C₁ → C) (G : Fin (n + 1) → JacobiSeries ℚ (C₁ ⊕ S)) :
    ∏ i, JacobiSeries.recolour ℚ (Sum.map (u i) fun s => (s, i)) (G i) =
      JacobiSeries.recolour ℚ (Sum.map id (copiesEquiv S n))
        (JacobiSeries.recolour ℚ (Sum.map (u 0) Sum.inl) (G 0) *
          JacobiSeries.recolour ℚ (Sum.map id Sum.inr)
            (∏ i : Fin n, JacobiSeries.recolour ℚ (Sum.map (u i.succ) fun s => (s, i)) (G i.succ))) :=
    by
  rw [Fin.prod_univ_succ, map_mul, map_prod, map_prod]
  simp only [JacobiSeries.recolour_recolour_apply, Sum.map_comp_map]
  rfl

omit [DecidableEq S] in
/-- **A product of Gaussians along separate copies is Gaussian along all of them.** -/
theorem isGaussianAlong_prod : ∀ {n : ℕ} (u : Fin n → C₁ → C)
    (G : Fin n → JacobiSeries ℚ (C₁ ⊕ S)), (∀ i, IsGaussianAlong L (G i)) →
      IsGaussianAlong (blockDiagonal fun _ : Fin n => L)
        (∏ i, JacobiSeries.recolour ℚ (Sum.map (u i) fun s => (s, i)) (G i))
  | 0, u, G, _ => by
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    exact isGaussianAlong_one_of_isEmpty _
  | n + 1, u, G, h => by
    rw [prod_recolour_succ]
    refine IsGaussianAlong.recolour id (copiesEquiv S n) ?_
    rw [blockDiagonal_submatrix_copiesEquiv]
    exact IsGaussianAlong.mul (u 0) id (h 0) (isGaussianAlong_prod _ _ fun i => h i.succ)

/-- **The integral of a product along separate copies is the product of the integrals.** -/
theorem gaussianIntegralAlong_prod (hL : L.det ≠ 0) : ∀ {n : ℕ} (u : Fin n → C₁ → C)
    (G : Fin n → JacobiSeries ℚ (C₁ ⊕ S)), (∀ i, IsGaussianAlong L (G i)) →
      gaussianIntegralAlong (blockDiagonal fun _ : Fin n => L)
          (∏ i, JacobiSeries.recolour ℚ (Sum.map (u i) fun s => (s, i)) (G i)) =
        ∏ i, JacobiSeries.recolour ℚ (u i) (gaussianIntegralAlong L (G i))
  | 0, u, G, _ => by
    rw [Finset.univ_eq_empty, Finset.prod_empty, Finset.prod_empty]
    exact gaussianIntegralAlong_one_of_isEmpty _
  | n + 1, u, G, h => by
    have hP := isGaussianAlong_prod (fun i : Fin n => u i.succ) _ fun i => h i.succ
    have hdet : (blockDiagonal fun _ : Fin n => L).det ≠ 0 := by
      rw [det_blockDiagonal]
      exact Finset.prod_ne_zero_iff.mpr fun _ _ => hL
    rw [prod_recolour_succ, gaussianIntegralAlong_recolour id (copiesEquiv S n)
        (by rw [blockDiagonal_submatrix_copiesEquiv]; exact IsGaussianAlong.mul (u 0) id (h 0) hP),
      blockDiagonal_submatrix_copiesEquiv, gaussianIntegralAlong_mul (u 0) id (h 0) hP hL hdet,
      JacobiSeries.recolour_id_apply, JacobiSeries.recolour_id_apply, Fin.prod_univ_succ,
      gaussianIntegralAlong_prod hL _ _ fun i => h i.succ]

end FiniteTypeFoundations

end
