/-
Compatible contractions of tensor products of weighted algebras.
-/
import Canon.Lemmas.FieldTheory.WeightedAlgebra.AdjoinContractions
import Canon.Lemmas.FieldTheory.WeightedAlgebra.ScaleField

/-!
# Contractions and translation ghosts of tensor products

If contractions of a weighted algebra are compatible with constants and derivations that generate
the translations, so are those of its tensor product with the exterior algebra on `θ` and `ξ`.

## Main results

* `BVTheory.WeightedAlgebra.TranslationGhosts.IsCompatible.adjoin`,
  `BVTheory.WeightedAlgebra.TranslationGhosts.IsCompatible.double`: the tensor products.
-/

noncomputable section

namespace BVTheory.WeightedAlgebra

variable {n : ℕ} {A : WeightedAlgebra (n + 1)}

namespace TranslationGhosts

variable {G : A.TranslationGhosts} {K : A.Contractions}

/-- Products with the constants commute with the derivations. -/
theorem ghostMatrix_mul_matrix (i j : Fin (n + 1)) :
    G.ghostMatrix i * G.matrix j = G.matrix j * G.ghostMatrix i := by
  ext a c
  have h1 : ∑ b, G.ghost i b * ∑ e, A.mul b c e * G.der j e a =
      ∑ b, (G.ghost i b * ∑ e, G.der j b e * A.mul e c a +
        G.ghost i b * ∑ e, G.der j c e * A.mul b e a) := Finset.sum_congr rfl fun b _ => by
    by_cases h : G.ghost i b = 0
    · simp [h]
    · rw [G.der_mul, parity, G.degree_ghost i b h, zpow_zero, _root_.one_mul, mul_add]
  have h2 : ∑ b, G.ghost i b * ∑ e, G.der j b e * A.mul e c a = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← _root_.mul_assoc, ← Finset.sum_mul, G.der_ghost, zero_mul, Finset.sum_const_zero]
  rw [Finset.sum_add_distrib, h2, zero_add] at h1
  have h3 : ∑ b, G.ghost i b * ∑ e, A.mul b c e * G.der j e a =
      -(G.matrix j * G.ghostMatrix i) a c := by
    simp only [Matrix.mul_apply, ghostMatrix, matrix, Matrix.of_apply, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => by
      ring)
  have h4 : ∑ b, G.ghost i b * ∑ e, G.der j c e * A.mul b e a =
      -(G.ghostMatrix i * G.matrix j) a c := by
    simp only [Matrix.mul_apply, ghostMatrix, matrix, Matrix.of_apply, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => by
      ring)
  exact neg_injective (h4.symm.trans (h1.symm.trans h3))

/-- The derivation for the new coordinate. -/
theorem matrix_adjoin_last : G.adjoin.matrix (Fin.last _) = -K.adjoin.matrix (Fin.last _) := by
  ext a b
  rw [Matrix.neg_apply, K.matrix_adjoin_last, tensorMatrix_thetaDeriv_apply]
  refine congrArg Neg.neg ((?_ : G.adjoinDer (Fin.last _) (finProdFinEquiv.symm b)
    (finProdFinEquiv.symm a) = _))
  simp only [adjoinDer, Fin.snoc_last]
  exact ite_congr (propext eq_comm) (fun h => congrArg (A.parity · * _) h.symm) fun _ => rfl

/-- The derivations for the old coordinates. -/
theorem matrix_adjoin_castSucc (i : Fin (n + 1)) :
    G.adjoin.matrix i.castSucc = A.tensorMatrix (G.matrix i) 1 := by
  ext a b
  change -G.adjoinDer i.castSucc (finProdFinEquiv.symm b) (finProdFinEquiv.symm a) =
    G.matrix i _ _ * (1 : Matrix (Fin 4) (Fin 4) ℝ) _ _
  rw [Matrix.one_apply]
  by_cases h : (finProdFinEquiv.symm a).2 = (finProdFinEquiv.symm b).2 <;>
    simp [adjoinDer, matrix, h, eq_comm]

/-- There is no constant for the new coordinate. -/
theorem ghostMatrix_adjoin_last : G.adjoin.ghostMatrix (Fin.last _) = 0 := by
  ext a b
  change ∑ g, G.adjoinGhost (Fin.last _) (finProdFinEquiv.symm g) * _ = 0
  simp [adjoinGhost]

/-- The products with the constants for the old coordinates. -/
theorem ghostMatrix_adjoin_castSucc (i : Fin (n + 1)) :
    G.adjoin.ghostMatrix i.castSucc = A.tensorMatrix (G.ghostMatrix i) 1 := by
  have h : ∀ κ μ, extMul 0 κ μ = if μ = κ then 1 else 0 := by decide
  ext a b
  refine (A.sum_adjoin fun g => G.adjoinGhost i.castSucc g * A.adjoinMul g (finProdFinEquiv.symm b)
    (finProdFinEquiv.symm a)).trans ?_
  change _ = G.ghostMatrix i _ _ * (1 : Matrix (Fin 4) (Fin 4) ℝ) _ _
  simp only [adjoinGhost, Fin.snoc_castSucc]
  rw [A.sum_adjoinElement_mul, h, Matrix.one_apply]
  simp [extDegree, ghostMatrix]

/-- The contraction for the new coordinate. -/
theorem contraction_adjoin_last :
    K.adjoin.matrix (Fin.last _) = -G.adjoin.matrix (Fin.last _) := by
  rw [matrix_adjoin_last (K := K), neg_neg]

/-- **Compatibility for one more coordinate.** -/
theorem IsCompatible.adjoin (h : G.IsCompatible K) : G.adjoin.IsCompatible K.adjoin where
  matrix_anticomm i j := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [matrix_adjoin_last (K := K), neg_mul, mul_neg, ← neg_add, K.adjoin.matrix_anticomm,
        neg_zero]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [contraction_adjoin_last (G := G), neg_mul, mul_neg, ← neg_add, matrix_mul_matrix,
        neg_zero]
    · rw [matrix_adjoin_castSucc, K.matrix_adjoin_castSucc, tensorMatrix_mul, tensorMatrix_mul,
        tensorMatrix_add_left, h.matrix_anticomm, tensorMatrix_zero_left]
  ghostMatrix_comm i j := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [ghostMatrix_adjoin_last, zero_mul, mul_zero]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [contraction_adjoin_last (G := G), mul_neg, neg_mul, ghostMatrix_mul_matrix]
    · rw [ghostMatrix_adjoin_castSucc, K.matrix_adjoin_castSucc, tensorMatrix_mul, tensorMatrix_mul,
        h.ghostMatrix_comm]
  sum_der_counit i b := by
    refine (A.sum_adjoin fun a => G.adjoinDer i (finProdFinEquiv.symm b) a *
      A.adjoinElement A.counit 3 a).trans ?_
    refine Fin.lastCases ?_ (fun i => ?_) i
    · have h0 : ∀ κ, extDer κ 3 = 0 := by decide
      simp [adjoinDer, adjoinElement, h0]
    · by_cases hb : (finProdFinEquiv.symm b).2 = 3 <;>
        simp [adjoinDer, adjoinElement, hb, h.sum_der_counit]

/-- **Compatibility on the tensor product** with an exterior algebra. -/
theorem IsCompatible.double (h : G.IsCompatible K) : G.double.IsCompatible K.double where
  matrix_anticomm i j := by
    have := h.adjoin.matrix_anticomm i.castSucc j.castSucc
    rwa [K.matrix_adjoin_castSucc] at this
  ghostMatrix_comm i j := by
    have := h.adjoin.ghostMatrix_comm i.castSucc j.castSucc
    rwa [K.matrix_adjoin_castSucc] at this
  sum_der_counit i := h.adjoin.sum_der_counit i.castSucc

end TranslationGhosts

end BVTheory.WeightedAlgebra
