/-
Gram matrices of metabolic abstract Seifert forms.
-/
import Canon.Knot.AlgebraicConcordanceGroup
import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.Inertia.Isotropic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Gram matrices of metabolic forms

A metabolic abstract Seifert form on `ℤ ^ n` has a Gram matrix with a vanishing block of half the
size.  Hence an invariant of unimodular congruence classes of square integer matrices that is
additive on block sums and vanishes on such matrices is constant on concordance classes; the
signature of the symmetrised matrix is one of them.

## Main results

* `AbstractSeifertForm.exists_blocks_of_isMetabolic`: the block form of a metabolic form.
* `AbstractSeifertForm.toMatrix'_add`: the Gram matrix of an orthogonal sum.
* `AbstractSeifertForm.signature_eq_zero_of_isMetabolic`: the signature of a metabolic form.
-/

open Module Matrix LinearMap.BilinForm

namespace AbstractSeifertForm

/-- The Gram matrix of an orthogonal sum on coordinates is the block sum of the Gram matrices. -/
theorem toMatrix'_add (U V : AbstractSeifertForm) :
    LinearMap.BilinForm.toMatrix' (add U V).form =
      (fromBlocks (LinearMap.BilinForm.toMatrix' U.form) 0 0
        (LinearMap.BilinForm.toMatrix' V.form)).reindex finSumFinEquiv finSumFinEquiv := by
  have key : ∀ (u : Fin U.rank → ℤ) (v : Fin V.rank → ℤ),
      splitEquiv U.rank V.rank (Fin.append u v) = (u, v) := fun u v =>
    Prod.ext (funext fun i => Fin.append_left u v i) (funext fun i => Fin.append_right u v i)
  have hl : ∀ a : Fin U.rank, splitEquiv U.rank V.rank (Pi.single (Fin.castAdd V.rank a) 1) =
      (Pi.single a 1, 0) := fun a => by
    rw [← key]
    congr 1
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Pi.single_apply, Fin.ext_iff]
    omega
  have hr : ∀ a : Fin V.rank, splitEquiv U.rank V.rank (Pi.single (Fin.natAdd U.rank a) 1) =
      (0, Pi.single a 1) := fun a => by
    rw [← key]
    congr 1
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Pi.single_apply, Fin.ext_iff]
    omega
  ext (i : Fin (U.rank + V.rank)) (j : Fin (U.rank + V.rank))
  refine (LinearMap.BilinForm.toMatrix'_apply _ _ _).trans ?_
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
    refine Fin.addCases (fun b => ?_) (fun b => ?_) j <;>
    simp [hl, hr, LinearMap.BilinForm.toMatrix'_apply]

/-- The skew part of the Gram matrix of an abstract Seifert form has unit determinant. -/
theorem isUnit_det_skew_toMatrix' (U : AbstractSeifertForm) :
    IsUnit (LinearMap.BilinForm.toMatrix' U.form -
      (LinearMap.BilinForm.toMatrix' U.form)ᵀ).det := by
  obtain ⟨n, b, hb⟩ := U.isSeifertForm
  have hn : n = U.rank := by simpa using (Module.finrank_eq_card_basis b).symm
  subst hn
  have hQ : IsUnit ((Pi.basisFun ℤ (Fin U.rank)).toMatrix b).det :=
    Matrix.isUnit_det_of_right_inverse ((Pi.basisFun ℤ _).toMatrix_mul_toMatrix_flip b)
  rw [← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix (Pi.basisFun ℤ (Fin U.rank)) b,
    det_mul, det_mul, det_transpose] at hb
  have h' := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hb)
  convert h' using 2
  ext i j
  simp [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.toMatrix'_apply]

/-- The symmetrised Gram matrix of an abstract Seifert form has nonzero determinant. -/
theorem det_symm_toMatrix'_ne_zero (U : AbstractSeifertForm) :
    (LinearMap.BilinForm.toMatrix' U.form + (LinearMap.BilinForm.toMatrix' U.form)ᵀ).det ≠ 0 := by
  intro h0
  set A := LinearMap.BilinForm.toMatrix' U.form
  let q : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  have key : (A + Aᵀ).map q = (A - Aᵀ).map q := by
    ext i j
    simp [q, CharTwo.sub_eq_add]
  have h1 := congrArg Matrix.det key
  rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_det,
    h0, map_zero] at h1
  exact (U.isUnit_det_skew_toMatrix'.map q).ne_zero h1.symm

/-- **Block form of a metabolic form.**  After renaming the rows and columns, a unimodular change
of basis turns the Gram matrix of a metabolic abstract Seifert form into a matrix `[[0, B],
[C, D]]` in which `B - Cᵀ` is unimodular. -/
theorem exists_blocks_of_isMetabolic (U : AbstractSeifertForm) (h : U.form.IsMetabolic) :
    ∃ (k : ℕ) (e : Fin U.rank ≃ Fin k ⊕ Fin k) (P : Matrix (Fin U.rank) (Fin U.rank) ℤ)
      (B C D : Matrix (Fin k) (Fin k) ℤ), IsUnit P.det ∧ IsUnit (B - Cᵀ).det ∧
      (P * LinearMap.BilinForm.toMatrix' U.form * Pᵀ).reindex e e = fromBlocks 0 B C D := by
  obtain ⟨M₁, M₂, hc, ⟨f⟩, h0⟩ := h
  let b₁ := Module.finBasis ℤ M₁
  let b := (b₁.prod (b₁.map f)).map (Submodule.prodEquivOfIsCompl M₁ M₂ hc)
  set S := Pi.basisFun ℤ (Fin U.rank)
  let e : Fin U.rank ≃ Fin (finrank ℤ M₁) ⊕ Fin (finrank ℤ M₁) := (b.indexEquiv S).symm
  let b' := b.reindex e.symm
  set A := LinearMap.BilinForm.toMatrix' U.form
  set G := LinearMap.BilinForm.toMatrix b U.form with hG
  have hP : IsUnit (S.toMatrix b')ᵀ.det := by
    rw [det_transpose]
    exact Matrix.isUnit_det_of_right_inverse (S.toMatrix_mul_toMatrix_flip b')
  have hA : ((S.toMatrix b')ᵀ * A * (S.toMatrix b')ᵀᵀ).reindex e e = G := by
    rw [transpose_transpose]
    have h1 : A = LinearMap.BilinForm.toMatrix S U.form := by
      ext i j
      simp [A, S, LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.toMatrix'_apply]
    rw [h1, LinearMap.BilinForm.toMatrix_mul_basis_toMatrix]
    ext i j
    simp [G, b', LinearMap.BilinForm.toMatrix_apply, Basis.reindex_apply]
  have hblock : G = fromBlocks 0 G.toBlocks₁₂ G.toBlocks₂₁ G.toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks G]
    congr 1
    ext i j
    simp only [toBlocks₁₁, of_apply, Matrix.zero_apply, hG, LinearMap.BilinForm.toMatrix_apply]
    refine h0 _ ?_ _ ?_ <;> simp [b]
  refine ⟨_, e, _, _, _, _, hP, ?_, hA.trans hblock⟩
  -- the skew part of `G` is invertible and its upper left block vanishes
  have hG1 : IsUnit (G - Gᵀ).det := by
    rw [← hA]
    set P := (S.toMatrix b')ᵀ
    have h2 : (P * A * Pᵀ).reindex e e - ((P * A * Pᵀ).reindex e e)ᵀ =
        (P * (A - Aᵀ) * Pᵀ).reindex e e := by
      have h3 : (P * A * Pᵀ)ᵀ = P * Aᵀ * Pᵀ := by
        simp [Matrix.mul_assoc, transpose_mul]
      rw [Matrix.mul_sub, Matrix.sub_mul, ← h3]
      rfl
    rw [h2, det_reindex_self, det_mul, det_mul]
    exact (hP.mul U.isUnit_det_skew_toMatrix').mul (by rwa [det_transpose])
  have hX := Matrix.mul_nonsing_inv _ hG1
  set X := (G - Gᵀ)⁻¹
  rw [hblock, ← fromBlocks_toBlocks X, ← fromBlocks_one, fromBlocks_transpose, sub_eq_add_neg,
    fromBlocks_neg, fromBlocks_add, fromBlocks_multiply, fromBlocks_inj] at hX
  have h11 := hX.1
  simp only [transpose_zero, neg_zero, add_zero, Matrix.zero_mul, zero_add,
    ← sub_eq_add_neg] at h11
  exact Matrix.isUnit_det_of_right_inverse h11

/-- The signature of the symmetrised Gram matrix of a metabolic form is zero. -/
theorem signature_eq_zero_of_isMetabolic (U : AbstractSeifertForm) (h : U.form.IsMetabolic) :
    ((LinearMap.BilinForm.toMatrix' U.form + (LinearMap.BilinForm.toMatrix' U.form)ᵀ).map
      (Int.cast : ℤ → ℝ)).signature = 0 := by
  obtain ⟨k, e, P, B, C, D, hP, -, hblock⟩ := U.exists_blocks_of_isMetabolic h
  set A := LinearMap.BilinForm.toMatrix' U.form with hA
  let c : ℤ →+* ℝ := Int.castRingHom ℝ
  let S := (A + Aᵀ).map c
  have hS : S.IsHermitian := by
    ext i j
    simp [S, add_comm]
  have hdet : S.det ≠ 0 := by
    rw [show S = c.mapMatrix (A + Aᵀ) from rfl, ← RingHom.map_det]
    exact fun h0 => U.det_symm_toMatrix'_ne_zero (Int.cast_injective (h0.trans (map_zero c).symm))
  let Q := (P.map c)ᵀ
  have hQ : IsUnit Q.det := by
    rw [det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hP.map c
  let T := (fromBlocks 0 B C D + (fromBlocks 0 B C D)ᵀ).map c
  have hZ : (P * (A + Aᵀ) * Pᵀ).reindex e e = fromBlocks 0 B C D + (fromBlocks 0 B C D)ᵀ := by
    have h3 : (P * A * Pᵀ)ᵀ = P * Aᵀ * Pᵀ := by simp [Matrix.mul_assoc, transpose_mul]
    rw [Matrix.mul_add, Matrix.add_mul, ← h3, ← hblock]
    rfl
  have hT : (Qᵀ * S * Q).reindex e e = T := by
    simp only [T, ← hZ, S, Q, transpose_transpose, reindex_apply, ← submatrix_map]
    rw [← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul]
  have hT' : T.IsHermitian := by
    ext i j
    simp [T, add_comm]
  show S.signature = 0
  rw [← hS.signature_congr Q hQ, ← signature_submatrix_equiv e.symm (Qᵀ * S * Q)]
  change ((Qᵀ * S * Q).reindex e e).signature = 0
  rw [hT]
  let l : (Fin k → ℝ) →ₗ[ℝ] (Fin k ⊕ Fin k → ℝ) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin k) (Fin k) ℝ ℝ).symm.toLinearMap ∘ₗ
      LinearMap.inl ℝ (Fin k → ℝ) (Fin k → ℝ)
  refine hT'.signature_eq_zero_of_isotropic ?_ (LinearMap.range l) ?_ ?_
  · rw [← hT, det_reindex_self, det_mul, det_mul, det_transpose]
    exact mul_ne_zero (mul_ne_zero hQ.ne_zero hdet) hQ.ne_zero
  · rintro _ ⟨x, rfl⟩
    have hl : l x = Sum.elim x 0 := by
      funext i
      rcases i with i | i <;> simp [l]
    rw [hl]
    simp [T, fromBlocks_map, fromBlocks_transpose, fromBlocks_add, fromBlocks_mulVec]
  · rw [LinearMap.finrank_range_of_inj, finrank_fintype_fun_eq_card]
    · simp [two_mul]
    · intro x y h
      funext i
      simpa [l] using congrFun h (Sum.inl i)

end AbstractSeifertForm
