import Canon.Lemmas.Casson.Sign.RelatorForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The determinants of the Fox pairing and of its skew part

Ordered by handles, the pairing is block triangular with blocks of determinant `2 ^ 6`. It sends
orbit directions to multiples of the rows of the differential of the relator, so the determinant
of the skew matrix is `64 ^ g` times the square of half the trace of the value of the relator.

## Main results

* `Casson.HeegaardSign.det_foxMatrix`
* `Casson.HeegaardSign.det_skewMatrix`
-/

noncomputable section

open Matrix SU2Rep

namespace Casson.HeegaardSign

variable {g : ℕ} (x : ((Fin g × Fin 2) → specialUnitaryGroup (Fin 2) ℂ))

/-- The next product of commutators. -/
theorem commutatorProd_letters_succ (j : Fin g) :
    commutatorProd (letterA (g := g)) letterB ((j : ℕ) + 1) =
      commutatorProd letterA letterB j *
        (letterA j * letterB j * (letterA j)⁻¹ * (letterB j)⁻¹) :=
  prod_take_ofFn_succ _ j

/-- A tangent vanishing on two words vanishes on their product. -/
theorem tangent_mul_eq_zero {ξ : Slot g → ℝ} {v w : FreeGroup (Fin g × Fin 2)}
    (hv : tangent x ξ v = 0) (hw : tangent x ξ w = 0) : tangent x ξ (v * w) = 0 := by
  rw [tangent_mul, hv, hw, mul_zero, zero_mul, add_zero]

/-- A tangent vanishing on a word vanishes on its inverse. -/
theorem tangent_inv_eq_zero {ξ : Slot g → ℝ} {v : FreeGroup (Fin g × Fin 2)}
    (hv : tangent x ξ v = 0) : tangent x ξ v⁻¹ = 0 := by
  rw [cocycle_inv (FreeGroup.lift x) (tangent_mul x ξ), hv, mul_zero, zero_mul, neg_zero]

/-- The value of a tangent on a letter. -/
theorem tangent_of (ξ : Slot g → ℝ) (k : Fin g × Fin 2) :
    tangent x ξ (FreeGroup.of k) = su2Mat (ξ (k, 0)) (ξ (k, 1)) (ξ (k, 2)) := by
  rw [tangent, freeCocycle_of, su2Family_apply]

/-- A tangent supported away from a handle vanishes on its letters. -/
theorem tangent_of_eq_zero {ξ : Slot g → ℝ} {k : Fin g × Fin 2} (h : ∀ l, ξ (k, l) = 0) :
    tangent x ξ (FreeGroup.of k) = 0 := by
  rw [tangent_of, h, h, h, su2Mat_eq_zero_iff]
  exact ⟨rfl, rfl, rfl⟩

/-- A tangent supported at one handle vanishes on the commutators before it. -/
theorem tangent_prefix_eq_zero {ξ : Slot g → ℝ} {i : Fin g}
    (hξ : ∀ p : Slot g, p.1.1 ≠ i → ξ p = 0) (k : ℕ) (hk : k ≤ i) :
    tangent x ξ (commutatorProd letterA letterB k) = 0 := by
  induction k with
  | zero => simpa [commutatorProd] using tangent_one x ξ
  | succ k ih =>
    have hki : k < g := by omega
    have hne : (⟨k, hki⟩ : Fin g) ≠ i := fun h => by
      have := congrArg Fin.val h
      simp at this
      omega
    have ha : tangent x ξ (letterA ⟨k, hki⟩) = 0 := tangent_of_eq_zero x fun l => hξ _ hne
    have hb : tangent x ξ (letterB ⟨k, hki⟩) = 0 := tangent_of_eq_zero x fun l => hξ _ hne
    rw [show k + 1 = ((⟨k, hki⟩ : Fin g) : ℕ) + 1 from rfl, commutatorProd_letters_succ]
    exact tangent_mul_eq_zero x (ih (by omega)) (tangent_mul_eq_zero x
      (tangent_mul_eq_zero x (tangent_mul_eq_zero x ha hb) (tangent_inv_eq_zero x ha))
      (tangent_inv_eq_zero x hb))

/-- The matrix of conjugation of a letter. -/
def letterRot (k : Fin g × Fin 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  adMatrix (x k)

/-- The cup product in coordinates. -/
theorem cupForm_eq (ξ η : Slot g → ℝ) (z y : FreeGroup (Fin g × Fin 2)) :
    cupForm (FreeGroup.lift x) (tangent x ξ) (tangent x η) z y =
      2 * (fun t => su2CoordLin t (tangent x ξ z)) ⬝ᵥ
        (adMatrix (FreeGroup.lift x z) *ᵥ fun t => su2CoordLin t (tangent x η y)) := by
  have h1 := su2Mat_su2CoordLin (tangent_mem x ξ z)
  have h2 := su2Mat_su2CoordLin (tangent_mem x η y)
  have h3 := su2Mat_su2CoordLin (conj_mem_su2 (FreeGroup.lift x z) (tangent_mem x η y))
  rw [cupForm, ← neg_re_trace_su2Mat]
  simp only [adMatrix_mulVec, h2, h1, h3]

/-- The coordinates of a tangent on a product. -/
theorem coord_tangent_mul (ξ : Slot g → ℝ) (v w : FreeGroup (Fin g × Fin 2)) :
    (fun t => su2CoordLin t (tangent x ξ (v * w))) = (fun t => su2CoordLin t (tangent x ξ v)) +
      adMatrix (FreeGroup.lift x v) *ᵥ fun t => su2CoordLin t (tangent x ξ w) := by
  funext t
  simp only [Pi.add_apply, adMatrix_mulVec, su2Mat_su2CoordLin (tangent_mem x ξ w), tangent_mul,
    map_add]

/-- The coordinates of a tangent on an inverse. -/
theorem coord_tangent_inv (ξ : Slot g → ℝ) (v : FreeGroup (Fin g × Fin 2)) :
    (fun t => su2CoordLin t (tangent x ξ v⁻¹)) =
      -((adMatrix (FreeGroup.lift x v))ᵀ *ᵥ fun t => su2CoordLin t (tangent x ξ v)) := by
  have h := coord_tangent_mul x ξ v⁻¹ v
  rw [inv_mul_cancel, map_inv, ← adMatrix_transpose] at h
  rw [eq_neg_iff_add_eq_zero, ← h]
  funext t
  simp [tangent_one]

/-- The coordinates of a tangent on a letter. -/
theorem coord_tangent_of (ξ : Slot g → ℝ) (k : Fin g × Fin 2) :
    (fun t => su2CoordLin t (tangent x ξ (FreeGroup.of k))) = fun l => ξ (k, l) := by
  funext t
  rw [tangent_of]
  exact su2CoordLin_su2Mat (fun l => ξ (k, l)) t

/-- The block of one handle, halved. -/
def handleBlock (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  fromBlocks (-((1 - A * B * Aᵀ)ᵀ * (A * B * Aᵀ)))
    (A - (1 - A * B * Aᵀ)ᵀ * (A * B * Aᵀ * Bᵀ))
    (-(Aᵀ * (A * B * Aᵀ))) (-((A - A * B * Aᵀ * Bᵀ)ᵀ * (A * B * Aᵀ * Bᵀ)))

/-- The halved block of one handle has determinant one. -/
theorem det_handleBlock {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ * A = 1) (hA' : A * Aᵀ = 1)
    (hB : Bᵀ * B = 1) (hdA : A.det = 1) (hdB : B.det = 1) :
    (handleBlock A B).det = 1 := by
  have hA₂ : ∀ X : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ * (A * X) = X := fun X => by
    rw [← mul_assoc, hA, one_mul]
  have hA₃ : ∀ X : Matrix (Fin 3) (Fin 3) ℝ, A * (Aᵀ * X) = X := fun X => by
    rw [← mul_assoc, hA', one_mul]
  have hB₂ : ∀ X : Matrix (Fin 3) (Fin 3) ℝ, Bᵀ * (B * X) = X := fun X => by
    rw [← mul_assoc, hB, one_mul]
  have hB' : B * Bᵀ = 1 := mul_eq_one_comm.1 hB
  have hB₃ : ∀ X : Matrix (Fin 3) (Fin 3) ℝ, B * (Bᵀ * X) = X := fun X => by
    rw [← mul_assoc, hB', one_mul]
  have e1 : handleBlock A B = fromBlocks (1 - A * B * Aᵀ)
      (A - A * B * Aᵀ * Bᵀ + Bᵀ) (-(B * Aᵀ)) (1 - B * Aᵀ * Bᵀ) := by
    simp only [handleBlock, transpose_sub, transpose_one, transpose_mul, transpose_transpose,
      mul_assoc, sub_mul, one_mul, hA₂, hA₃, hB₂, hA', hB', neg_sub]
    congr 1
    abel
  have e2 : fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℝ) ((1 - A * B * Aᵀ) * (A * Bᵀ)) 0 1 *
      handleBlock A B *
      (fromBlocks 1 0 1 1 * fromBlocks 1 (-1) 0 1 * fromBlocks 1 0 1 1) =
      fromBlocks (A * Bᵀ) 0 (1 - B * Aᵀ * Bᵀ) (B * Aᵀ) := by
    simp only [e1, fromBlocks_multiply, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero,
      add_neg_cancel, sub_mul, mul_sub, mul_neg, mul_assoc, hA₂, hA₃, hB₂, hA', hB']
    congr 1 <;> (simp; try abel)
  have h := congrArg Matrix.det e2
  simpa [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, hdA, hdB] using h

/-- A product of images as a product with one of the vectors. -/
theorem mulVec_dotProduct_mulVec (N K : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3 → ℝ) :
    (N *ᵥ a) ⬝ᵥ (K *ᵥ b) = a ⬝ᵥ ((Nᵀ * K) *ᵥ b) := by
  rw [← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]

/-- The pairing of two tangents at one handle. -/
theorem foxForm_handle {ξ η : Slot g → ℝ} {i : Fin g} (hξ : ∀ p : Slot g, p.1.1 ≠ i → ξ p = 0)
    (hη : ∀ p : Slot g, p.1.1 ≠ i → η p = 0) :
    foxForm x ξ η = 2 * (Sum.elim (fun l => ξ ((i, 0), l)) fun l => ξ ((i, 1), l)) ⬝ᵥ
      (handleBlock (letterRot x (i, 0)) (letterRot x (i, 1)) *ᵥ
        Sum.elim (fun l => η ((i, 0), l)) fun l => η ((i, 1), l)) := by
  rw [foxForm_apply, goldmanForm]
  rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
  · set C := commutatorProd (letterA (g := g)) letterB i with hC
    have hC0 : tangent x ξ C = 0 := tangent_prefix_eq_zero x hξ _ le_rfl
    have hl : ∀ z y, cupForm (FreeGroup.lift x) (tangent x ξ) (tangent x η) (C * z) y =
        2 * (fun t => su2CoordLin t (tangent x ξ z)) ⬝ᵥ
          (adMatrix (FreeGroup.lift x z) *ᵥ fun t => su2CoordLin t (tangent x η y)) := by
      intro z y
      have hc : (fun t => su2CoordLin t (tangent x ξ C)) = 0 := by
        funext t
        simp [hC0]
      rw [cupForm_eq, coord_tangent_mul, hc, zero_add, map_mul, adMatrix_mul, ← mulVec_mulVec,
        dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, transpose_adMatrix_mul_self,
        one_mulVec]
    have h1 : cupForm (FreeGroup.lift x) (tangent x ξ) (tangent x η) C (letterA i) = 0 := by
      rw [← mul_one C, hl, show (fun t => su2CoordLin t (tangent x ξ 1)) = 0 from
        funext fun t => by simp [tangent_one], zero_dotProduct, mul_zero]
    rw [h1, show C * letterA i * letterB i * (letterA i)⁻¹ =
      C * (letterA i * letterB i * (letterA i)⁻¹) by group, hl, hl, hl]
    simp only [letterA, letterB, coord_tangent_mul, coord_tangent_inv, coord_tangent_of,
      map_mul, map_inv, FreeGroup.lift_apply_of, adMatrix_mul, ← adMatrix_transpose, letterRot,
      handleBlock, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      sumElim_dotProduct_sumElim, mulVec_neg, mulVec_add, sub_mulVec, neg_mulVec,
      mulVec_mulVec, dotProduct_neg, dotProduct_add, dotProduct_sub, add_dotProduct,
      neg_dotProduct, mulVec_dotProduct_mulVec, transpose_sub, transpose_one, transpose_mul,
      transpose_transpose, sub_mul, one_mul, mul_assoc]
    ring
  · have ha : tangent x η (letterA j) = 0 := tangent_of_eq_zero x fun l => hη _ hj
    have hb : tangent x η (letterB j) = 0 := tangent_of_eq_zero x fun l => hη _ hj
    simp [cupForm, ha, hb]

/-- The pairing of a tangent with one at an earlier handle vanishes. -/
theorem foxForm_eq_zero_of_lt {ξ η : Slot g → ℝ} {i j : Fin g} (hji : j < i)
    (hξ : ∀ p : Slot g, p.1.1 ≠ i → ξ p = 0) (hη : ∀ p : Slot g, p.1.1 ≠ j → η p = 0) :
    foxForm x ξ η = 0 := by
  rw [foxForm_apply, goldmanForm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases eq_or_ne k j with rfl | hk
  · have hp := tangent_prefix_eq_zero x hξ k (le_of_lt hji)
    have ha : tangent x ξ (letterA k) = 0 := tangent_of_eq_zero x fun l => hξ _ hji.ne
    have hb : tangent x ξ (letterB k) = 0 := tangent_of_eq_zero x fun l => hξ _ hji.ne
    have h1 := tangent_mul_eq_zero x hp ha
    have h2 := tangent_mul_eq_zero x (tangent_mul_eq_zero x h1 hb) (tangent_inv_eq_zero x ha)
    have h3 := tangent_mul_eq_zero x hp (tangent_mul_eq_zero x (tangent_mul_eq_zero x
      (tangent_mul_eq_zero x ha hb) (tangent_inv_eq_zero x ha)) (tangent_inv_eq_zero x hb))
    simp [cupForm, hp, h1, h2, h3]
  · have ha : tangent x η (letterA k) = 0 := tangent_of_eq_zero x fun l => hη _ hk
    have hb : tangent x η (letterB k) = 0 := tangent_of_eq_zero x fun l => hη _ hk
    simp [cupForm, ha, hb]

/-- The coordinates at one handle. -/
def handleEquiv (i : Fin g) : Fin 3 ⊕ Fin 3 ≃ {p : Slot g // p.1.1 = i} where
  toFun := Sum.elim (fun l => ⟨((i, 0), l), rfl⟩) fun l => ⟨((i, 1), l), rfl⟩
  invFun p := if p.1.1.2 = 0 then Sum.inl p.1.2 else Sum.inr p.1.2
  left_inv := by rintro (l | l) <;> simp
  right_inv := by
    rintro ⟨⟨⟨k, c⟩, l⟩, rfl⟩
    fin_cases c <;> simp

/-- The determinant of the pairing. -/
theorem det_foxMatrix : (foxMatrix x).det = (64 : ℝ) ^ g := by
  have hT : (foxMatrix x).BlockTriangular fun p => p.1.1 := by
    intro p q hpq
    rw [foxMatrix, LinearMap.toMatrix₂'_apply]
    exact foxForm_eq_zero_of_lt x hpq
      (fun r hr => Pi.single_eq_of_ne (ne_of_apply_ne (fun p : Slot g => p.1.1) hr) _)
      (fun r hr => Pi.single_eq_of_ne (ne_of_apply_ne (fun p : Slot g => p.1.1) hr) _)
  have hb : ∀ i : Fin g, ((foxMatrix x).toSquareBlock (fun p => p.1.1) i).det = 64 := by
    intro i
    rw [← det_submatrix_equiv_self (handleEquiv i)]
    have e : ((foxMatrix x).toSquareBlock (fun p => p.1.1) i).submatrix (handleEquiv i)
        (handleEquiv i) =
        (2 : ℝ) • handleBlock (letterRot x (i, 0)) (letterRot x (i, 1)) := by
      ext p q
      rw [submatrix_apply, toSquareBlock_def, of_apply, foxMatrix, LinearMap.toMatrix₂'_apply,
        foxForm_handle x (i := i)]
      · rcases p with l | l <;> rcases q with m | m <;>
          simp [handleEquiv, Pi.single_apply, dotProduct, mulVec, Fintype.sum_sum_type]
      · exact fun r hr => Pi.single_eq_of_ne
          (ne_of_apply_ne (fun p : Slot g => p.1.1) (hr.trans_eq (handleEquiv i p).2.symm)) _
      · exact fun r hr => Pi.single_eq_of_ne
          (ne_of_apply_ne (fun p : Slot g => p.1.1) (hr.trans_eq (handleEquiv i q).2.symm)) _
    rw [e, det_smul, letterRot, letterRot, det_handleBlock (transpose_adMatrix_mul_self _)
      (adMatrix_mul_transpose_self _) (transpose_adMatrix_mul_self _) (det_adMatrix _)
      (det_adMatrix _)]
    norm_num [Fintype.card_sum]
  rw [hT.det_fintype, Finset.prod_congr rfl fun i _ => hb i]
  simp

/-- The orbit directions as a matrix. -/
def orbitDirections : Matrix (Slot g) (Fin 3) ℝ :=
  LinearMap.toMatrix' (orbit x)

/-- The pairing on orbit directions. -/
theorem foxMatrix_mul_orbitDirections :
    foxMatrix x * orbitDirections x =
      (2 : ℝ) • ((relatorMatrix x)ᵀ * adMatrix (FreeGroup.lift x (relator g))) := by
  ext p m
  have h := foxForm_orbit_right x (Pi.single p 1) (Pi.single m 1)
  rw [← Matrix.toLinearMap₂'_toMatrix' (R := ℝ) (foxForm x), Matrix.toLinearMap₂'_apply',
    single_one_dotProduct] at h
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  refine h.trans ?_
  simp [dotProduct, mulVec, Pi.single_apply, relatorMatrix, LinearMap.toMatrix'_apply]

/-- The differential of the relator on orbit directions. -/
theorem relatorMatrix_mul_orbitDirections :
    relatorMatrix x * orbitDirections x = adMatrix (FreeGroup.lift x (relator g)) - 1 := by
  rw [relatorMatrix, orbitDirections, ← LinearMap.toMatrix'_comp,
    ← LinearMap.toMatrix'_toLin' (adMatrix (FreeGroup.lift x (relator g)) - 1)]
  congr 1
  refine LinearMap.ext fun k => ?_
  rw [LinearMap.comp_apply, relatorLin_orbit, Matrix.toLin'_apply, sub_mulVec, one_mulVec]

/-- The determinant of the skew matrix. -/
theorem det_skewMatrix :
    (skewMatrix x).det = 64 ^ g * ((FreeGroup.lift x (relator g)).1 0 0).re ^ 2 := by
  set Q := adMatrix (FreeGroup.lift x (relator g)) with hQ
  set R := relatorMatrix x
  set D := orbitDirections x
  have hF : foxMatrix x * ((1 / 2 : ℝ) • (D * Qᵀ)) = Rᵀ := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, foxMatrix_mul_orbitDirections, Matrix.smul_mul,
      Matrix.mul_assoc, adMatrix_mul_transpose_self, Matrix.mul_one, smul_smul]
    norm_num
    rfl
  have e : skewMatrix x = -(foxMatrix x * (1 - ((1 / 2 : ℝ) • (D * Qᵀ)) * R)) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hF, Matrix.mul_one, skewMatrix, neg_sub]
  have h3 : 1 - R * ((1 / 2 : ℝ) • (D * Qᵀ)) = (1 / 2 : ℝ) • (1 + Qᵀ) := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, show R * D = Q - 1 from
      relatorMatrix_mul_orbitDirections x, hQ, Matrix.sub_mul,
      adMatrix_mul_transpose_self, Matrix.one_mul, smul_sub, smul_add]
    module
  rw [e, det_neg, det_mul, det_foxMatrix, det_one_sub_mul_comm, h3, det_smul,
    show (1 : Matrix (Fin 3) (Fin 3) ℝ) + Qᵀ = (1 + Q)ᵀ by rw [transpose_add, transpose_one],
    det_transpose, det_one_add_adMatrix]
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [show g * 2 * 3 = 2 * (g * 3) by ring, pow_mul, neg_one_sq, one_pow]
  ring

end Casson.HeegaardSign

end
