import Canon.Lemmas.Inertia.Isotropic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The signature of the linking matrix of a composite

The surgery link of a composite of two bottom-top tangles consists of the two links and of a
middle part. Eliminating the two links leaves a matrix with the blocks `U, -1, -1, 0`, which has
as many positive as negative eigenvalues as the middle has pairs of components.

## Main results

* `FiniteTypeFoundations.inertia_fromBlocks_schur`: the inertia by completing the square.
* `FiniteTypeFoundations.inertia_middle`, `FiniteTypeFoundations.inertia_composite`.
-/

open Matrix

namespace FiniteTypeFoundations

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Completing the square adds the inertia of the Schur complement. -/
theorem inertia_fromBlocks_schur {A : Matrix m m ℝ} (hA : A.IsHermitian) (hdet : IsUnit A.det)
    (C : Matrix m n ℝ) {D : Matrix n n ℝ} (hD : D.IsHermitian) :
    (fromBlocks A C Cᵀ D).posInertia = A.posInertia + (D - Cᵀ * A⁻¹ * C).posInertia ∧
      (fromBlocks A C Cᵀ D).negInertia = A.negInertia + (D - Cᵀ * A⁻¹ * C).negInertia := by
  have hAt : Aᵀ = A := by rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at hA
  have hB : (fromBlocks A C Cᵀ D).IsHermitian :=
    hA.fromBlocks (conjTranspose_eq_transpose_of_trivial C) hD
  set P : Matrix (m ⊕ n) (m ⊕ n) ℝ := fromBlocks 1 (-(A⁻¹ * C)) 0 1 with hP
  have hPdet : IsUnit P.det := by
    rw [hP, det_fromBlocks_zero₂₁, det_one, det_one, one_mul]
    exact isUnit_one
  have hcongr : Pᵀ * fromBlocks A C Cᵀ D * P = fromBlocks A 0 0 (D - Cᵀ * A⁻¹ * C) := by
    rw [hP, fromBlocks_transpose, transpose_one, transpose_zero, transpose_neg, transpose_mul,
      transpose_nonsing_inv, hAt, fromBlocks_multiply, fromBlocks_multiply]
    have h1 : A * (A⁻¹ * C) = C := by rw [← Matrix.mul_assoc, mul_nonsing_inv A hdet, Matrix.one_mul]
    have h2 : Cᵀ * A⁻¹ * A = Cᵀ := by rw [Matrix.mul_assoc, nonsing_inv_mul A hdet, Matrix.mul_one]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.mul_one, Matrix.mul_zero,
      Matrix.neg_mul, Matrix.mul_neg, transpose_one, h1, h2, neg_add_cancel]
    congr 1
    rw [neg_zero, zero_add, neg_add_eq_sub]
  rw [← hB.posInertia_congr P hPdet, ← hB.negInertia_congr P hPdet, hcongr,
    posInertia_fromBlocks_zero, negInertia_fromBlocks_zero]
  exact ⟨rfl, rfl⟩

/-- The middle of a composite has as many positive as negative eigenvalues as it has pairs. -/
theorem inertia_middle {U : Matrix n n ℝ} (hU : U.IsHermitian) :
    (fromBlocks U (-1) (-1) (0 : Matrix n n ℝ)).posInertia = Fintype.card n ∧
      (fromBlocks U (-1) (-1) (0 : Matrix n n ℝ)).negInertia = Fintype.card n := by
  set B : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks U (-1) (-1) 0 with hBdef
  have hB : B.IsHermitian :=
    hU.fromBlocks (by rw [conjTranspose_neg, conjTranspose_one]) isHermitian_zero
  have hunit : IsUnit B := by
    refine IsUnit.of_mul_eq_one (fromBlocks 0 (-1) (-1) (-U)) ?_
    rw [hBdef, fromBlocks_multiply]
    simp [← fromBlocks_one]
  have hdet : B.det ≠ 0 := ((isUnit_iff_isUnit_det B).mp hunit).ne_zero
  set f : (n → ℝ) →ₗ[ℝ] (n ⊕ n → ℝ) :=
    { toFun := fun y => Sum.elim 0 y
      map_add' := fun a b => by ext (i | i) <;> simp
      map_smul' := fun r a => by ext (i | i) <;> simp } with hf
  have hinj : Function.Injective f := fun a b h => funext fun i => congrFun h (Sum.inr i)
  have hrank : Module.finrank ℝ (LinearMap.range f) = Fintype.card n := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]
  have hiso : ∀ v ∈ LinearMap.range f, v ⬝ᵥ B *ᵥ v = 0 := by
    rintro _ ⟨y, rfl⟩
    simp [hf, hBdef, fromBlocks_mulVec]
  have hp := hB.posInertia_add_finrank_le_of_isotropic _ hiso
  have hn := hB.neg.posInertia_add_finrank_le_of_isotropic (LinearMap.range f) fun v hv => by
    rw [neg_mulVec, dotProduct_neg, hiso v hv, neg_zero]
  rw [← negInertia_eq_posInertia_neg] at hn
  have hsum := posInertia_add_negInertia_eq_card_of_det_ne_zero hB hdet
  rw [hrank, Fintype.card_sum] at hp hn
  rw [Fintype.card_sum] at hsum
  constructor <;> omega

variable {k l g : Type*} [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l] [Fintype g]
  [DecidableEq g]

/-- **The surgery link of a composite adds one positive and one negative eigenvalue for every
pair in the middle**, when the linking numbers of the middle components on the side of `K` vanish
after the surgery on `K`. -/
theorem inertia_composite {L : Matrix l l ℝ} {K : Matrix k k ℝ} (hL : L.IsHermitian)
    (hK : K.IsHermitian) (hLdet : IsUnit L.det) (hKdet : IsUnit K.det) (Cl : Matrix l g ℝ)
    (Ck : Matrix k g ℝ) {U G : Matrix g g ℝ} (hU : U.IsHermitian)
    (hG : G = Ckᵀ * K⁻¹ * Ck) :
    let B := fromBlocks (fromBlocks L 0 0 K) (fromBlocks Cl 0 0 Ck) (fromBlocks Cl 0 0 Ck)ᵀ
      (fromBlocks U (-1) (-1) G)
    B.posInertia = L.posInertia + K.posInertia + Fintype.card g ∧
      B.negInertia = L.negInertia + K.negInertia + Fintype.card g := by
  intro B
  have hA : (fromBlocks L 0 0 K).IsHermitian := hL.fromBlocks (by simp) hK
  have hAdet : IsUnit (fromBlocks L 0 0 K).det := by
    rw [det_fromBlocks_zero₁₂]
    exact hLdet.mul hKdet
  have hGh : G.IsHermitian := by
    rw [hG, ← conjTranspose_eq_transpose_of_trivial]
    exact isHermitian_conjTranspose_mul_mul _ hK.inv
  have hM : (fromBlocks U (-1) (-1) G).IsHermitian :=
    hU.fromBlocks (by rw [conjTranspose_neg, conjTranspose_one]) hGh
  have hinv : (fromBlocks L 0 0 K)⁻¹ = fromBlocks L⁻¹ 0 0 K⁻¹ := by
    refine inv_eq_left_inv ?_
    rw [fromBlocks_multiply]
    simp [nonsing_inv_mul L hLdet, nonsing_inv_mul K hKdet, ← fromBlocks_one]
  have hschur : fromBlocks U (-1) (-1) G -
      (fromBlocks Cl 0 0 Ck)ᵀ * (fromBlocks L 0 0 K)⁻¹ * fromBlocks Cl 0 0 Ck =
        fromBlocks (U - Clᵀ * L⁻¹ * Cl) (-1) (-1) 0 := by
    rw [hinv, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, sub_eq_add_neg,
      fromBlocks_neg, fromBlocks_add, hG]
    simp [sub_eq_add_neg]
  have hU' : (U - Clᵀ * L⁻¹ * Cl).IsHermitian := by
    refine hU.sub ?_
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact isHermitian_conjTranspose_mul_mul _ hL.inv
  obtain ⟨hp, hn⟩ := inertia_fromBlocks_schur hA hAdet (fromBlocks Cl 0 0 Ck) hM
  rw [hschur, (inertia_middle hU').1, posInertia_fromBlocks_zero] at hp
  rw [hschur, (inertia_middle hU').2, negInertia_fromBlocks_zero] at hn
  exact ⟨hp, hn⟩

end FiniteTypeFoundations
