/-
The polar decomposition of almost complex structures on 4-dimensional Euclidean spaces.
-/
import Canon.Lemmas.InstantonFloer.OrthogonalPart
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Order

/-!
# The orthogonal part of an almost complex structure

For a metric on `ℝ⁴` the orthogonal part of an endomorphism, its self-dual part divided by the
length of this, is an orthogonal almost complex structure which induces the standard orientation, as
soon as the self-dual part is not zero.  For an almost complex structure that induces the
orientation it is the isometry in the polar decomposition.

## Main results

* `SingularInstanton.IsPositive.det_nonneg`: the orientation that an almost complex structure
  induces does not depend on the vector with which it is measured.
* `SingularInstanton.selfDualEnd_conj`: the self-dual part does not depend on the basis.
* `SingularInstanton.orthogonalPart_isometry`: the orthogonal part is an orthogonal almost complex
  structure.
* `SingularInstanton.exists_polar`: the polar decomposition.
-/

open scoped Quaternion MatrixOrder
open Matrix

noncomputable section

namespace SingularInstanton

/-! ### Changes of the basis -/

/-- The Pfaffian of a 2-form is its square on a basis of the standard orientation. -/
theorem pfaffian_mul_det' {ω : Matrix (Fin 4) (Fin 4) ℝ} (h : ωᵀ = -ω) (a b c d : Fin 4 → ℝ) :
    pfaffian ω * (Matrix.of ![a, b, c, d]).det =
      (a ⬝ᵥ ω *ᵥ b) * (c ⬝ᵥ ω *ᵥ d) - (a ⬝ᵥ ω *ᵥ c) * (b ⬝ᵥ ω *ᵥ d) +
        (a ⬝ᵥ ω *ᵥ d) * (b ⬝ᵥ ω *ᵥ c) := by
  have hs (i j) : ω j i = -ω i j := congrFun (congrFun h i) j
  have h0 (i) : ω i i = 0 := by linarith [hs i i]
  have e1 : Fin.succAbove (1 : Fin 4) 2 = 3 := rfl
  have e2 : Fin.succAbove (2 : Fin 4) 2 = 3 := rfl
  have e3 : Fin.succAbove (3 : Fin 4) 2 = 2 := rfl
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, pfaffian, h0, Matrix.mulVec, dotProduct,
    hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3, e1, e2, e3]
  ring

/-- The Pfaffian of a 2-form in another basis. -/
theorem pfaffian_conj {ω : Matrix (Fin 4) (Fin 4) ℝ} (h : ωᵀ = -ω) (E : Matrix (Fin 4) (Fin 4) ℝ) :
    pfaffian (Eᵀ * ω * E) = pfaffian ω * E.det := by
  have h1 (i j) : (Eᵀ * ω * E) i j = E.col i ⬝ᵥ ω *ᵥ E.col j := Matrix.mul_mul_apply _ _ _ _ _
  have h2 : Matrix.of ![E.col 0, E.col 1, E.col 2, E.col 3] = Eᵀ := by
    ext i j
    fin_cases i <;> rfl
  have h3 := pfaffian_mul_det' h (E.col 0) (E.col 1) (E.col 2) (E.col 3)
  rw [h2, det_transpose] at h3
  rw [h3, pfaffian]
  simp only [h1]

/-- The pairing of a 2-form with the dual of another one. -/
theorem trace_dualMatrix_mul {β η : Matrix (Fin 4) (Fin 4) ℝ} (hβ : βᵀ = -β) (hη : ηᵀ = -η) :
    (dualMatrix β * η).trace = -2 * (pfaffian (β + η) - pfaffian β - pfaffian η) := by
  have hs (i j) : β j i = -β i j := congrFun (congrFun hβ i) j
  have ht (i j) : η j i = -η i j := congrFun (congrFun hη i) j
  simp [Matrix.trace, Fin.sum_univ_four, dualMatrix, pfaffian, Matrix.vecMul, dotProduct, hs 0 1,
    hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3, ht 0 1, ht 0 2, ht 0 3, ht 1 2, ht 1 3, ht 2 3]
  ring

/-- The dual of a 2-form is skew. -/
theorem transpose_dualMatrix {β : Matrix (Fin 4) (Fin 4) ℝ} (hβ : βᵀ = -β) :
    (dualMatrix β)ᵀ = -dualMatrix β := by
  have hs (i j) : β j i = -β i j := congrFun (congrFun hβ i) j
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dualMatrix, hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3]

/-- The dual of a 2-form in another basis. -/
theorem mul_dualMatrix_mul {β : Matrix (Fin 4) (Fin 4) ℝ} (h : βᵀ = -β)
    (E : Matrix (Fin 4) (Fin 4) ℝ) :
    E * dualMatrix (Eᵀ * β * E) * Eᵀ = E.det • dualMatrix β := by
  have hE {η : Matrix (Fin 4) (Fin 4) ℝ} (hη : ηᵀ = -η) : (Eᵀ * η * E)ᵀ = -(Eᵀ * η * E) := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hη]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  set K := E * dualMatrix (Eᵀ * β * E) * Eᵀ - E.det • dualMatrix β with hK
  have h1 : Kᵀ = -K := by
    rw [hK, transpose_sub, transpose_smul, transpose_dualMatrix h, transpose_mul, transpose_mul,
      transpose_transpose, transpose_dualMatrix (hE h)]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, smul_neg]
    abel
  have h2 {η : Matrix (Fin 4) (Fin 4) ℝ} (hη : ηᵀ = -η) : (K * η).trace = 0 := by
    have h3 : (E * dualMatrix (Eᵀ * β * E) * Eᵀ * η).trace =
        (dualMatrix (Eᵀ * β * E) * (Eᵀ * η * E)).trace := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
    rw [hK, Matrix.sub_mul, trace_sub, h3, trace_dualMatrix_mul (hE h) (hE hη), Matrix.smul_mul,
      trace_smul, trace_dualMatrix_mul h hη, pfaffian_conj h, pfaffian_conj hη,
      show Eᵀ * β * E + Eᵀ * η * E = Eᵀ * (β + η) * E by rw [Matrix.mul_add, Matrix.add_mul],
      pfaffian_conj (by rw [transpose_add, h, hη, neg_add]), smul_eq_mul]
    ring
  have h3 : K = 0 := by
    refine (trace_conjTranspose_mul_self_eq_zero_iff (A := K)).1 ?_
    rw [conjTranspose_eq_transpose_of_trivial, h1, Matrix.neg_mul, trace_neg, h2 h1, neg_zero]
  exact sub_eq_zero.1 h3

/-- A positive definite quadratic form on `ℝ⁴` has an orthonormal basis which induces the standard
orientation. -/
theorem exists_orthonormal {G : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.PosDef) :
    ∃ N : Matrix (Fin 4) (Fin 4) ℝ, 0 < N.det ∧ Nᵀ * G * N = 1 := by
  have h1 : CFC.sqrt G⁻¹ * CFC.sqrt G⁻¹ = G⁻¹ := CFC.sqrt_mul_sqrt_self _ hG.inv.posSemidef.nonneg
  have h2 : (CFC.sqrt G⁻¹).PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have h3 : 0 < (CFC.sqrt G⁻¹).det := by
    refine lt_of_le_of_ne h2.det_nonneg fun h0 => ?_
    have := congrArg det h1
    rw [det_mul, ← h0, zero_mul] at this
    exact hG.inv.det_pos.ne this
  refine ⟨CFC.sqrt G⁻¹, h3, ?_⟩
  rw [isHermitian_iff_isSymm.1 h2.1]
  have h4 : IsUnit (CFC.sqrt G⁻¹).det := h3.ne'.isUnit
  have h5 : G = (CFC.sqrt G⁻¹)⁻¹ * (CFC.sqrt G⁻¹)⁻¹ := by
    rw [← Matrix.mul_inv_rev, h1, nonsing_inv_nonsing_inv _ hG.det_pos.ne'.isUnit]
  nth_rw 2 [h5]
  rw [mul_nonsing_inv_cancel_left _ _ h4, nonsing_inv_mul _ h4]

/-- **The self-dual part of an endomorphism** does not depend on the basis, as long as this induces
the standard orientation. -/
theorem selfDualEnd_conj (G A : Matrix (Fin 4) (Fin 4) ℝ) {E : Matrix (Fin 4) (Fin 4) ℝ}
    (hE : 0 < E.det) : selfDualEnd (Eᵀ * G * E) (E⁻¹ * A * E) = E⁻¹ * selfDualEnd G A * E := by
  have hu : IsUnit E.det := hE.ne'.isUnit
  have hut : IsUnit Eᵀ.det := by rwa [det_transpose]
  have h1 : Eᵀ * G * E * (E⁻¹ * A * E) - (Eᵀ * G * E * (E⁻¹ * A * E))ᵀ =
      Eᵀ * (G * A - (G * A)ᵀ) * E := by
    have h2 : Eᵀ * G * E * (E⁻¹ * A * E) = Eᵀ * (G * A) * E := by
      simp only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hu]
    rw [h2, transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc Eᵀ (G * A)ᵀ,
      Matrix.mul_sub, Matrix.sub_mul]
  rw [selfDualEnd, h1, selfDualEnd]
  have h2 : (G * A - (G * A)ᵀ)ᵀ = -(G * A - (G * A)ᵀ) := by
    rw [transpose_sub, transpose_transpose, neg_sub]
  generalize G * A - (G * A)ᵀ = Ω at h2
  have h3 := mul_dualMatrix_mul h2 E
  generalize dualMatrix (Eᵀ * Ω * E) = D at h3
  have h4 : D * Eᵀ = E.det • (E⁻¹ * dualMatrix Ω) := by
    rw [← Matrix.mul_smul, ← h3, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hu]
  have h5 : (Real.sqrt (Eᵀ * G * E).det)⁻¹ = E.det⁻¹ * (Real.sqrt G.det)⁻¹ := by
    rw [det_mul, det_mul, det_transpose, mul_right_comm, Real.sqrt_mul (mul_self_nonneg _),
      Real.sqrt_mul_self hE.le, mul_inv]
  have h6 : D * (Eᵀ * G * E) = E.det • (E⁻¹ * (dualMatrix Ω * G) * E) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h4, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_assoc E⁻¹]
  have h7 : (Eᵀ * G * E)⁻¹ * (Eᵀ * Ω * E) = E⁻¹ * (G⁻¹ * Ω) * E := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hut]
  rw [h5, h6, h7, smul_smul, mul_right_comm, inv_mul_cancel₀ hE.ne', one_mul, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-! ### The orientation that an almost complex structure induces -/

/-- The metric `1 + AᵀA` is positive definite. -/
theorem posDef_one_add (A : Matrix (Fin 4) (Fin 4) ℝ) : (1 + Aᵀ * A).PosDef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self A)

/-- An almost complex structure `A` is an isometry of the metric `1 + AᵀA`. -/
theorem transpose_mul_one_add_mul {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A * A = -1) :
    Aᵀ * (1 + Aᵀ * A) * A = 1 + Aᵀ * A := by
  have hA' : Aᵀ * Aᵀ = -1 := by rw [← transpose_mul, hA, transpose_neg, transpose_one]
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, ← Matrix.mul_assoc, hA']
  simp only [Matrix.neg_mul, Matrix.one_mul, hA, neg_neg]
  exact add_comm _ _

/-- **The orientation that an almost complex structure induces** does not depend on the vector: if
no basis `(∂/∂t, A ∂/∂t, w, A w)` is negative, no basis `(v, A v, w, A w)` is. -/
theorem IsPositive.det_nonneg {A : Matrix (Fin 4) (Fin 4) ℝ} (hp : IsPositive A) (hA : A * A = -1)
    (v w : Fin 4 → ℝ) : 0 ≤ (Matrix.of ![v, A *ᵥ v, w, A *ᵥ w]).det := by
  have hG := posDef_one_add A
  have ho := transpose_mul_one_add_mul hA
  generalize 1 + Aᵀ * A = G at hG ho
  have h1 := transpose_mul_eq_neg hG hA ho
  have h2 := pfaffian_pos hG hA hp ho
  have h3 := pfaffian_mul_det' h1 v (A *ᵥ v) w (A *ᵥ w)
  have hs (a b : Fin 4 → ℝ) : a ⬝ᵥ G *ᵥ b = b ⬝ᵥ G *ᵥ a := by
    rw [dotProduct_mulVec, ← mulVec_transpose, isHermitian_iff_isSymm.1 hG.1, dotProduct_comm]
  have h4 (a b : Fin 4 → ℝ) : a ⬝ᵥ (G * A) *ᵥ (A *ᵥ b) = -(a ⬝ᵥ G *ᵥ b) := by
    rw [mulVec_mulVec, Matrix.mul_assoc, hA, Matrix.mul_neg, Matrix.mul_one, neg_mulVec,
      dotProduct_neg]
  have h5 (a b : Fin 4 → ℝ) : A *ᵥ a ⬝ᵥ G *ᵥ b = -(a ⬝ᵥ G *ᵥ (A *ᵥ b)) := by
    rw [hs, mulVec_mulVec, mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, h1, neg_mulVec,
      neg_dotProduct, dotProduct_comm]
  have h6 (a : Fin 4 → ℝ) : a ⬝ᵥ G *ᵥ (A *ᵥ a) = 0 := by linarith [h5 a a, hs (A *ᵥ a) a]
  have h7 (a b : Fin 4 → ℝ) : A *ᵥ a ⬝ᵥ (G * A) *ᵥ b = a ⬝ᵥ G *ᵥ b := by
    rw [← mulVec_mulVec, h5, mulVec_mulVec b A A, hA, neg_mulVec, one_mulVec, mulVec_neg,
      dotProduct_neg, neg_neg]
  have h8 : A *ᵥ w ⬝ᵥ G *ᵥ (A *ᵥ w) = w ⬝ᵥ G *ᵥ w := by rw [mulVec_mulVec, h7]
  rw [h4, h4, h4, h4, h7, ← mulVec_mulVec w, h5 v w] at h3
  set a := v ⬝ᵥ G *ᵥ w
  set b := v ⬝ᵥ G *ᵥ (A *ᵥ w)
  rcases eq_or_ne w 0 with rfl | hw
  · rw [mulVec_zero]
    exact (det_eq_zero_of_row_eq_zero 2 fun _ => rfl).ge
  have h9 : 0 < w ⬝ᵥ G *ᵥ w := hG.dotProduct_mulVec_pos hw
  -- the square of the part of `v` orthogonal to `w` and `A w`
  have h10 : 0 ≤ ((w ⬝ᵥ G *ᵥ w) • v - a • w - b • A *ᵥ w) ⬝ᵥ
      G *ᵥ ((w ⬝ᵥ G *ᵥ w) • v - a • w - b • A *ᵥ w) := hG.posSemidef.dotProduct_mulVec_nonneg _
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, h8, h6, hs w v, hs (A *ᵥ w) v, hs (A *ᵥ w) w] at h10
  have h11 : 0 ≤ (w ⬝ᵥ G *ᵥ w) *
      (pfaffian (G * A) * (Matrix.of ![v, A *ᵥ v, w, A *ᵥ w]).det) := by
    rw [h3]
    change 0 ≤ _ at h10
    nlinarith
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h11 h9) h2

/-- The square of an endomorphism in another basis. -/
theorem conj_mul_conj {E A B : Matrix (Fin 4) (Fin 4) ℝ} (hE : 0 < E.det) :
    E⁻¹ * A * E * (E⁻¹ * B * E) = E⁻¹ * (A * B) * E := by
  simp only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hE.ne'.isUnit]

/-- An almost complex structure in another basis. -/
theorem conj_mul_self {E J : Matrix (Fin 4) (Fin 4) ℝ} (hE : 0 < E.det) (hJ : J * J = -1) :
    E⁻¹ * J * E * (E⁻¹ * J * E) = -1 := by
  rw [conj_mul_conj hE, hJ, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one,
    nonsing_inv_mul _ hE.ne'.isUnit]

/-- An almost complex structure induces the standard orientation in each basis that does. -/
theorem IsPositive.conj {E J : Matrix (Fin 4) (Fin 4) ℝ} (hp : IsPositive J) (hE : 0 < E.det)
    (hJ : J * J = -1) : IsPositive (E⁻¹ * J * E) := fun w => by
  have h1 (w : Fin 4 → ℝ) : E *ᵥ ((E⁻¹ * J * E) *ᵥ w) = J *ᵥ (E *ᵥ w) := by
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ hE.ne'.isUnit]
  have h2 (v w : Fin 4 → ℝ) : Matrix.of ![v, (E⁻¹ * J * E) *ᵥ v, w, (E⁻¹ * J * E) *ᵥ w] * Eᵀ =
      Matrix.of ![E *ᵥ v, J *ᵥ (E *ᵥ v), E *ᵥ w, J *ᵥ (E *ᵥ w)] := by
    rw [← h1, ← h1]
    generalize (E⁻¹ * J * E) *ᵥ v = a
    generalize (E⁻¹ * J * E) *ᵥ w = b
    have h4 (j) (v : Fin 4 → ℝ) : ∑ k, v k * E j k = (E *ᵥ v) j :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    ext i j
    fin_cases i <;> simp [Matrix.mul_apply, h4]
  have h3 := congrArg det (h2 (Pi.single 0 1) w)
  rw [det_mul, det_transpose] at h3
  exact nonneg_of_mul_nonneg_left (h3 ▸ hp.det_nonneg hJ _ _) hE

/-! ### The orthogonal part -/

/-- The self-dual part for the standard metric: its square is a negative multiple of the identity,
and it induces the orientation. -/
theorem selfDualEnd_one_properties (A : Matrix (Fin 4) (Fin 4) ℝ) :
    ∃ q : ℝ, 0 ≤ q ∧ selfDualEnd 1 A * selfDualEnd 1 A = -q • 1 ∧
      (q = 0 → selfDualEnd 1 A = 0) ∧ (selfDualEnd 1 A)ᵀ = -selfDualEnd 1 A ∧
      ∀ r : ℝ, IsPositive (r • selfDualEnd 1 A) := by
  obtain ⟨x, y, z, h⟩ : ∃ x y z : ℝ, selfDualEnd 1 A =
      !![0, x, y, z; -x, 0, z, -y; -y, -z, 0, x; -z, y, -x, 0] := by
    refine ⟨A 0 1 - A 1 0 + (A 2 3 - A 3 2), A 0 2 - A 2 0 + (A 3 1 - A 1 3),
      A 0 3 - A 3 0 + (A 1 2 - A 2 1), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [selfDualEnd, dualMatrix] <;> ring
  rw [h]
  refine ⟨x ^ 2 + y ^ 2 + z ^ 2, by positivity, ?_, fun h0 => ?_, ?_, fun r w => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  · obtain rfl : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    obtain rfl : y = 0 := by nlinarith [sq_nonneg y, sq_nonneg z]
    obtain rfl : z = 0 := by nlinarith [sq_nonneg z]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have h1 : (Matrix.of ![Pi.single 0 1,
        (r • !![0, x, y, z; -x, 0, z, -y; -y, -z, 0, x; -z, y, -x, 0]) *ᵥ Pi.single 0 1, w,
        (r • !![0, x, y, z; -x, 0, z, -y; -y, -z, 0, x; -z, y, -x, 0]) *ᵥ w]).det =
        r ^ 2 * ((y * w 3 - z * w 2) ^ 2 + (z * w 1 - x * w 3) ^ 2 + (x * w 2 - y * w 1) ^ 2) := by
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, dotProduct]
      ring
    rw [h1]
    positivity

/-- The self-dual part of an endomorphism in an orthonormal basis. -/
theorem selfDualEnd_eq_conj {G N : Matrix (Fin 4) (Fin 4) ℝ} (hN : 0 < N.det)
    (h : Nᵀ * G * N = 1) (A : Matrix (Fin 4) (Fin 4) ℝ) :
    selfDualEnd G A = N * selfDualEnd 1 (N⁻¹ * A * N) * N⁻¹ := by
  have hu : IsUnit N.det := hN.ne'.isUnit
  rw [← h, selfDualEnd_conj G A hN]
  simp only [Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one,
    mul_nonsing_inv_cancel_left _ _ hu]

/-- The square of the self-dual part of an endomorphism is a negative multiple of the identity. -/
theorem exists_selfDualEnd_mul_self {G A : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.PosDef)
    (hA : selfDualEnd G A ≠ 0) :
    ∃ q : ℝ, 0 < q ∧ selfDualEnd G A * selfDualEnd G A = -q • 1 := by
  obtain ⟨N, hN, h⟩ := exists_orthonormal hG
  have hu : IsUnit N.det := hN.ne'.isUnit
  have h1 := selfDualEnd_eq_conj hN h A
  obtain ⟨q, hq, h2, h3, -⟩ := selfDualEnd_one_properties (N⁻¹ * A * N)
  refine ⟨q, lt_of_le_of_ne hq fun h0 => hA (by rw [h1, h3 h0.symm]; simp), ?_⟩
  rw [h1]
  calc _ = N * (selfDualEnd 1 (N⁻¹ * A * N) * selfDualEnd 1 (N⁻¹ * A * N)) * N⁻¹ := by
        simp only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hu]
    _ = _ := by rw [h2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, mul_nonsing_inv _ hu]

/-- **The orthogonal part** of an endomorphism whose self-dual part is not zero is an orthogonal
almost complex structure which induces the orientation. -/
theorem orthogonalPart_isometry {G A : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.PosDef)
    (hA : selfDualEnd G A ≠ 0) : orthogonalPart G A * orthogonalPart G A = -1 ∧
      IsPositive (orthogonalPart G A) ∧ (orthogonalPart G A)ᵀ * G * orthogonalPart G A = G := by
  obtain ⟨q, hq, h1⟩ := exists_selfDualEnd_mul_self hG hA
  have h2 : orthogonalPart G A = (Real.sqrt q)⁻¹ • selfDualEnd G A := by simp [orthogonalPart, h1]
  have h3 : orthogonalPart G A * orthogonalPart G A = -1 := by
    rw [h2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv, Real.mul_self_sqrt hq.le, h1,
      smul_smul, mul_neg, inv_mul_cancel₀ hq.ne', neg_one_smul]
  obtain ⟨N, hN, h⟩ := exists_orthonormal hG
  have hu : IsUnit N.det := hN.ne'.isUnit
  have hN' : 0 < N⁻¹.det := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_pos.2 hN
  obtain ⟨-, -, -, -, h4, h5⟩ := selfDualEnd_one_properties (N⁻¹ * A * N)
  have h6 := selfDualEnd_eq_conj hN h A
  have h7 : orthogonalPart G A = N⁻¹⁻¹ * ((Real.sqrt q)⁻¹ • selfDualEnd 1 (N⁻¹ * A * N)) * N⁻¹ := by
    rw [h2, h6, nonsing_inv_nonsing_inv _ hu, Matrix.mul_smul, Matrix.smul_mul]
  have h8 : ((Real.sqrt q)⁻¹ • selfDualEnd 1 (N⁻¹ * A * N)) *
      ((Real.sqrt q)⁻¹ • selfDualEnd 1 (N⁻¹ * A * N)) = -1 := by
    have h9 : (Real.sqrt q)⁻¹ • selfDualEnd 1 (N⁻¹ * A * N) = N⁻¹ * orthogonalPart G A * N := by
      rw [h7, nonsing_inv_nonsing_inv _ hu]
      simp only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hu, nonsing_inv_mul _ hu,
        Matrix.mul_one]
    rw [h9, conj_mul_self hN h3]
  refine ⟨h3, h7 ▸ (h5 _).conj hN' h8, ?_⟩
  have h9 : (G * selfDualEnd G A)ᵀ = -(G * selfDualEnd G A) := by
    have h10 : G * selfDualEnd G A = N⁻¹ᵀ * selfDualEnd 1 (N⁻¹ * A * N) * N⁻¹ := by
      have hut : IsUnit Nᵀ.det := by rwa [det_transpose]
      rw [h6, transpose_nonsing_inv, ← Matrix.mul_one Nᵀ⁻¹, ← h]
      simp only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hut]
    rw [h10, transpose_mul, transpose_mul, h4, transpose_transpose]
    simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]
  rw [transpose_mul, isHermitian_iff_isSymm.1 hG.1] at h9
  rw [h2, transpose_smul, Matrix.smul_mul, h9, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← mul_inv, Real.mul_self_sqrt hq.le, Matrix.neg_mul, Matrix.mul_assoc, h1, Matrix.mul_smul, neg_smul,
    neg_neg, smul_smul, inv_mul_cancel₀ hq.ne', one_smul, Matrix.mul_one]

/-! ### The polar decomposition -/

/-- The trace of an almost complex structure is zero. -/
theorem trace_eq_zero_of_mul_self {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A * A = -1) :
    A.trace = 0 := by
  have hG := posDef_one_add A
  have ho := transpose_mul_one_add_mul hA
  generalize 1 + Aᵀ * A = G at hG ho
  have h1 := transpose_mul_eq_neg hG hA ho
  have h2 : A = G⁻¹ * (G * A) := (nonsing_inv_mul_cancel_left _ _ hG.det_pos.ne'.isUnit).symm
  have h3 : A.trace = -A.trace := by
    nth_rw 1 [h2]
    rw [← trace_transpose, transpose_mul, h1, transpose_nonsing_inv, isHermitian_iff_isSymm.1 hG.1,
      Matrix.neg_mul, trace_neg, trace_mul_comm, ← h2]
  linarith

/-- The derivative of the dual of a 2-form under a change of the basis. -/
theorem dualMatrix_mul_add (A : Matrix (Fin 4) (Fin 4) ℝ) {β : Matrix (Fin 4) (Fin 4) ℝ}
    (h : βᵀ = -β) : dualMatrix β * A + Aᵀ * dualMatrix β =
      A.trace • dualMatrix β - dualMatrix (A * β + β * Aᵀ) := by
  have hs (i j) : β j i = -β i j := congrFun (congrFun h i) j
  have h0 (i) : β i i = 0 := by linarith [hs i i]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dualMatrix, Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.trace, Matrix.vecMul, dotProduct, h0, hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3] <;>
    ring

/-- For an almost complex structure that induces the orientation, the self-dual part and the
structure itself turn each vector to the same side. -/
theorem le_dotProduct_selfDualEnd {G J : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.PosDef)
    (hJ : J * J = -1) (hp : IsPositive J) (v : Fin 4 → ℝ) :
    J *ᵥ v ⬝ᵥ G *ᵥ (J *ᵥ v) + v ⬝ᵥ G *ᵥ v ≤ J *ᵥ v ⬝ᵥ G *ᵥ (selfDualEnd G J *ᵥ v) := by
  obtain ⟨N, hN, h⟩ := exists_orthonormal hG
  have hu : IsUnit N.det := hN.ne'.isUnit
  obtain ⟨w, rfl⟩ : ∃ w, v = N *ᵥ w :=
    ⟨N⁻¹ *ᵥ v, by rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]⟩
  have hA := conj_mul_self hN hJ
  have hpA := hp.conj hN hJ
  have h1 (B : Matrix (Fin 4) (Fin 4) ℝ) : (N * B * N⁻¹) *ᵥ (N *ᵥ w) = N *ᵥ (B *ᵥ w) := by
    rw [mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ hu]
  have h2 (a b : Fin 4 → ℝ) : N *ᵥ a ⬝ᵥ G *ᵥ (N *ᵥ b) = a ⬝ᵥ b := by
    rw [mulVec_mulVec, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
      ← Matrix.mul_assoc, h, one_mulVec, dotProduct_comm]
  have h3 : J = N * (N⁻¹ * J * N) * N⁻¹ := by
    simp only [Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one,
      mul_nonsing_inv_cancel_left _ _ hu]
  rw [selfDualEnd_eq_conj hN h, h1]
  rw [h3] at hp ⊢
  generalize N⁻¹ * J * N = A at *
  rw [show N⁻¹ * (N * A * N⁻¹) * N = A by
    simp only [Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one,
      nonsing_inv_mul_cancel_left _ _ hu], h1, h2, h2, h2]
  have h4 : A *ᵥ w ⬝ᵥ selfDualEnd 1 A *ᵥ w = A *ᵥ w ⬝ᵥ A *ᵥ w + w ⬝ᵥ w +
      ∑ i, (Matrix.of ![w, A *ᵥ w, Pi.single i 1, A *ᵥ Pi.single i 1]).det := by
    have h5 : A *ᵥ w ⬝ᵥ Aᵀ *ᵥ w = -(w ⬝ᵥ w) := by
      rw [dotProduct_comm, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, hA, neg_mulVec,
        one_mulVec, dotProduct_neg]
    have h6 : selfDualEnd 1 A = A - Aᵀ + dualMatrix (A - Aᵀ) := by simp [selfDualEnd]
    rw [h6, add_mulVec, sub_mulVec, dotProduct_add, dotProduct_sub, h5, sub_neg_eq_add]
    congr 1
    generalize A *ᵥ w = u
    have e1 : Fin.succAbove (1 : Fin 4) 2 = 3 := rfl
    have e2 : Fin.succAbove (2 : Fin 4) 2 = 3 := rfl
    have e3 : Fin.succAbove (3 : Fin 4) 2 = 2 := rfl
    simp [dualMatrix, dotProduct, Matrix.det_succ_row_zero, Fin.sum_univ_succ, e1, e2, e3,
      Matrix.mulVec]
    ring
  rw [h4, le_add_iff_nonneg_right]
  exact Finset.sum_nonneg fun i _ => hpA.det_nonneg hA _ _

/-- For an almost complex structure that induces the orientation, the self-dual part and the
structure itself turn each vector that is not zero to the same side. -/
theorem dotProduct_selfDualEnd_pos {G J : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.PosDef)
    (hJ : J * J = -1) (hp : IsPositive J) {v : Fin 4 → ℝ} (hv : v ≠ 0) :
    0 < J *ᵥ v ⬝ᵥ G *ᵥ (selfDualEnd G J *ᵥ v) :=
  (add_pos_of_nonneg_of_pos (hG.posSemidef.dotProduct_mulVec_nonneg (J *ᵥ v))
    (hG.dotProduct_mulVec_pos hv)).trans_le (le_dotProduct_selfDualEnd hG hJ hp v)

/-- The self-dual part of an almost complex structure which induces the orientation is not zero. -/
theorem selfDualEnd_ne_zero {G J : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.PosDef) (hJ : J * J = -1)
    (hp : IsPositive J) : selfDualEnd G J ≠ 0 := fun h0 => by
  have h1 := dotProduct_selfDualEnd_pos hG hJ hp (v := Pi.single 0 1)
    (Pi.single_ne_zero_iff.2 one_ne_zero)
  rw [h0, zero_mulVec, mulVec_zero, dotProduct_zero] at h1
  exact h1.false

/-- The self-dual part of an almost complex structure, composed with the structure, is
self-adjoint. -/
theorem transpose_mul_selfDualEnd_mul {G J : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.PosDef)
    (hJ : J * J = -1) : (G * (selfDualEnd G J * J))ᵀ = G * (selfDualEnd G J * J) := by
  obtain ⟨N, hN, h⟩ := exists_orthonormal hG
  have hu : IsUnit N.det := hN.ne'.isUnit
  have hut : IsUnit Nᵀ.det := by rwa [det_transpose]
  have hA := conj_mul_self hN hJ
  have h1 : G * (selfDualEnd G J * J) =
      N⁻¹ᵀ * (selfDualEnd 1 (N⁻¹ * J * N) * (N⁻¹ * J * N)) * N⁻¹ := by
    rw [selfDualEnd_eq_conj hN h, transpose_nonsing_inv, ← Matrix.mul_one Nᵀ⁻¹, ← h]
    simp only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hut, mul_nonsing_inv _ hu,
      Matrix.mul_one]
  have h2 : selfDualEnd 1 (N⁻¹ * J * N) = N⁻¹ * J * N - (N⁻¹ * J * N)ᵀ +
      dualMatrix (N⁻¹ * J * N - (N⁻¹ * J * N)ᵀ) := by simp [selfDualEnd]
  have h3 : (selfDualEnd 1 (N⁻¹ * J * N))ᵀ = -selfDualEnd 1 (N⁻¹ * J * N) :=
    (selfDualEnd_one_properties _).choose_spec.2.2.2.1
  rw [h1]
  rw [h2] at h3 ⊢
  generalize N⁻¹ * J * N = A at *
  have hA' : Aᵀ * Aᵀ = -1 := by rw [← transpose_mul, hA, transpose_neg, transpose_one]
  have h4 := dualMatrix_mul_add A (β := A - Aᵀ) (by simp)
  have h5 : A * (A - Aᵀ) + (A - Aᵀ) * Aᵀ = 0 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hA, hA']
    abel
  have h6 : (A - Aᵀ) * A + Aᵀ * (A - Aᵀ) = 0 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hA, hA']
    abel
  rw [h5, trace_eq_zero_of_mul_self hA, zero_smul, zero_sub, show dualMatrix 0 = 0 by
    ext i j; fin_cases i <;> fin_cases j <;> simp [dualMatrix], neg_zero] at h4
  have h7 : ((A - Aᵀ + dualMatrix (A - Aᵀ)) * A)ᵀ = (A - Aᵀ + dualMatrix (A - Aᵀ)) * A := by
    rw [transpose_mul, h3, Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul,
      eq_neg_of_add_eq_zero_left h6, eq_neg_of_add_eq_zero_left h4, neg_add]
  rw [transpose_mul, transpose_mul, h7, transpose_transpose, Matrix.mul_assoc N⁻¹ᵀ]

/-- **The polar decomposition** of an almost complex structure which induces the orientation: it is
its orthogonal part times a positive self-adjoint endomorphism. -/
theorem exists_polar {G J : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.PosDef) (hJ : J * J = -1)
    (hp : IsPositive J) : ∃ H, J = orthogonalPart G J * H ∧ (G * H).PosDef := by
  have h0 := selfDualEnd_ne_zero hG hJ hp
  obtain ⟨h1, h2, h3⟩ := orthogonalPart_isometry hG h0
  have h4 := transpose_mul_eq_neg hG h1 h3
  refine ⟨-(orthogonalPart G J * J), ?_, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun c hc => ?_⟩
  · rw [Matrix.mul_neg, ← Matrix.mul_assoc, h1, Matrix.neg_mul, Matrix.one_mul, neg_neg]
  · rw [isHermitian_iff_isSymm, IsSymm, Matrix.mul_neg, transpose_neg, orthogonalPart,
      Matrix.smul_mul, Matrix.mul_smul, transpose_smul, transpose_mul_selfDualEnd_mul hG hJ]
  · have h5 : J *ᵥ c ⬝ᵥ G *ᵥ (orthogonalPart G J *ᵥ c) =
        star c ⬝ᵥ (G * -(orthogonalPart G J * J)) *ᵥ c := by
      rw [mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, h4, neg_mulVec, neg_dotProduct,
        mulVec_mulVec, dotProduct_comm, Matrix.mul_neg, neg_mulVec, dotProduct_neg,
        Matrix.mul_assoc, star_trivial]
    rw [← h5, orthogonalPart, smul_mulVec, mulVec_smul, dotProduct_smul]
    refine smul_pos (lt_of_le_of_ne (inv_nonneg.2 (Real.sqrt_nonneg _)) fun h8 => ?_)
      (dotProduct_selfDualEnd_pos hG hJ hp hc)
    rw [orthogonalPart, ← h8, zero_smul, Matrix.zero_mul] at h1
    exact zero_ne_one (neg_eq_zero.1 h1.symm).symm

end SingularInstanton
