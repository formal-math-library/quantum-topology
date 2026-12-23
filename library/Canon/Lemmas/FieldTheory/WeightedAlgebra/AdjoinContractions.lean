/-
Contractions of a weighted algebra with one more coordinate.
-/
import Canon.Lemmas.FieldTheory.WeightedAlgebra.DoubleContractions

/-!
# Contractions for one more coordinate

The tensor product of a weighted algebra with the exterior algebra on `θ` and `ξ` has `θ` as the
element of degree one for a new coordinate.  The contractions `κ i ⊗ 1` and the derivative with
respect to `θ` are contractions of it.

## Main definitions

* `BVTheory.WeightedAlgebra.tensorMatrix`: the matrix of `L ⊗ M`.
* `BVTheory.WeightedAlgebra.Contractions.adjoin`: the contractions.

## Main results

* `BVTheory.WeightedAlgebra.Contractions.genMatrix_last_anticomm`: the contractions `κ i ⊗ 1`
  anticommute with `θ`.
-/

noncomputable section

open scoped Kronecker

namespace BVTheory.WeightedAlgebra

variable {n : ℕ} (A : WeightedAlgebra n)

/-- The matrix of `L ⊗ M` on the tensor product. -/
def tensorMatrix (L : Matrix (Fin A.size) (Fin A.size) ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin A.adjoin.size) (Fin A.adjoin.size) ℝ :=
  Matrix.reindexRingEquiv ℝ finProdFinEquiv (L ⊗ₖ M)

variable {A} {L L' : Matrix (Fin A.size) (Fin A.size) ℝ} {M M' : Matrix (Fin 4) (Fin 4) ℝ}

theorem tensorMatrix_mul :
    A.tensorMatrix L M * A.tensorMatrix L' M' = A.tensorMatrix (L * L') (M * M') :=
  (map_mul (Matrix.reindexRingEquiv ℝ finProdFinEquiv) _ _).symm.trans
    (congrArg _ (Matrix.mul_kronecker_mul ..).symm)

theorem tensorMatrix_add_left :
    A.tensorMatrix L M + A.tensorMatrix L' M = A.tensorMatrix (L + L') M :=
  (map_add (Matrix.reindexRingEquiv ℝ finProdFinEquiv) _ _).symm.trans
    (congrArg _ (Matrix.add_kronecker ..).symm)

theorem tensorMatrix_add_right :
    A.tensorMatrix L M + A.tensorMatrix L M' = A.tensorMatrix L (M + M') :=
  (map_add (Matrix.reindexRingEquiv ℝ finProdFinEquiv) _ _).symm.trans
    (congrArg _ (Matrix.kronecker_add ..).symm)

theorem tensorMatrix_zero_left : A.tensorMatrix 0 M = 0 :=
  (congrArg _ (Matrix.zero_kronecker _)).trans (map_zero _)

theorem tensorMatrix_zero_right : A.tensorMatrix L 0 = 0 :=
  (congrArg _ (Matrix.kronecker_zero _)).trans (map_zero _)

theorem tensorMatrix_one_one : A.tensorMatrix 1 1 = 1 :=
  (congrArg _ Matrix.one_kronecker_one).trans (map_one _)

/-- The product with `θ`. -/
def thetaMatrix : Matrix (Fin 4) (Fin 4) ℝ := .of fun a b => extMul 1 b a

/-- The derivative with respect to `θ`. -/
def thetaDeriv : Matrix (Fin 4) (Fin 4) ℝ := .of fun a b => extDer b a

theorem thetaDeriv_mul_self : thetaDeriv * thetaDeriv = 0 := by
  have h : ∀ κ μ, ∑ ε, extDer ε μ * extDer κ ε = 0 := by decide
  ext a b
  simpa [Matrix.mul_apply, thetaDeriv] using! congrArg (Int.cast (R := ℝ)) (h b a)

theorem thetaMatrix_mul_thetaDeriv : thetaMatrix * thetaDeriv + thetaDeriv * thetaMatrix = 1 := by
  have h : ∀ l μ, ∑ κ, extMul 1 κ μ * extDer l κ + ∑ κ, extDer κ μ * extMul 1 l κ =
    if μ = l then 1 else 0 := by decide
  ext a b
  simpa [Matrix.mul_apply, thetaDeriv, thetaMatrix, Matrix.one_apply] using!
    congrArg (Int.cast (R := ℝ)) (h b a)

/-- The signs of the degrees anticommute with maps of odd degree. -/
theorem diagonal_parity_mul {κ : Matrix (Fin A.size) (Fin A.size) ℝ}
    (h : ∀ a b, κ a b ≠ 0 → A.parity a + A.parity b = 0) :
    Matrix.diagonal A.parity * κ + κ * Matrix.diagonal A.parity = 0 := by
  ext a b
  rw [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm, ← mul_add]
  exact mul_eq_zero.2 (or_iff_not_imp_left.2 (h a b))

/-- The product with the new element of degree one. -/
theorem genMatrix_adjoin_last :
    A.adjoin.genMatrix (Fin.last n) = A.tensorMatrix (.diagonal A.parity) thetaMatrix := by
  ext a b
  refine ((A.sum_adjoin fun g => A.adjoinGen (Fin.last _) g *
    A.adjoinMul g (finProdFinEquiv.symm b) (finProdFinEquiv.symm a)).trans
      (A.sum_adjoinGen_last _ _)).trans ?_
  change _ = Matrix.diagonal A.parity (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 * _
  rw [Matrix.diagonal_apply, ite_mul, zero_mul]
  exact ite_congr (propext eq_comm) (fun h => congrArg (A.parity · * _) h.symm) fun _ => rfl

/-- The elements of degree one anticommute with the signs. -/
theorem diagonal_parity_mul_genMatrix (i : Fin n) :
    Matrix.diagonal A.parity * A.genMatrix i + A.genMatrix i * Matrix.diagonal A.parity = 0 :=
  diagonal_parity_mul fun a b h => by
    rw [parity, parity, ← A.degree_of_linearConst h, zpow_add₀ (by norm_num)]
    ring

/-- The derivative with respect to `θ` on the tensor product. -/
theorem tensorMatrix_thetaDeriv_apply (a b : Fin A.adjoin.size) :
    A.tensorMatrix (.diagonal A.parity) thetaDeriv a b =
      if (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1 then
        A.parity (finProdFinEquiv.symm a).1 *
          extDer (finProdFinEquiv.symm b).2 (finProdFinEquiv.symm a).2 else 0 := by
  change Matrix.diagonal A.parity (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 * _ = _
  rw [Matrix.diagonal_apply, ite_mul, zero_mul]
  rfl

/-- The derivative with respect to `θ` is skew for the pairing, up to signs. -/
theorem sum_extDer_mul_pairing (b c : Fin A.size × Fin 4) :
    ∑ x, A.parity b.1 * extDer b.2 x * ((-1) ^ (extDegree x * (1 + A.degree c.1)) *
      A.pairingConst b.1 c.1 * extMul x c.2 3) =
    A.parity b.1 * (-1) ^ extDegree b.2 * ∑ x, (-1) ^ (extDegree b.2 * (1 + A.degree c.1)) *
      A.pairingConst b.1 c.1 * extMul b.2 x 3 * (A.parity c.1 * extDer c.2 x) := by
  have hder : ∀ κ μ, extDer κ μ = 0 ∨ extDegree μ + 1 = extDegree κ := by decide
  have h : ∀ κ l, -∑ ε, extDer κ ε * extMul ε l 3 =
      (if Even (extDegree κ) then 1 else -1) * ∑ ε, extMul κ ε 3 * extDer l ε := by decide
  have h' : -∑ x, (extDer b.2 x : ℝ) * extMul x c.2 3 =
      (-1) ^ extDegree b.2 * ∑ x, (extMul b.2 x 3 : ℝ) * extDer c.2 x := by
    rw [neg_one_zpow_eq_ite]
    exact_mod_cast h b.2 c.2
  have hx (x : Fin 4) : (-1 : ℝ) ^ (extDegree x * (1 + A.degree c.1)) * extDer b.2 x =
      -((-1) ^ (extDegree b.2 * (1 + A.degree c.1)) * A.parity c.1 * extDer b.2 x) := by
    rcases hder b.2 x with h0 | h0
    · simp [h0]
    · rw [← h0, add_mul, _root_.one_mul, zpow_add₀ (by norm_num) (extDegree x * _),
        zpow_add₀ (by norm_num) 1, ← parity]
      linear_combination -(-1 : ℝ) ^ (extDegree x * (1 + A.degree c.1)) * extDer b.2 x *
        A.parity_mul_self c.1
  have e := congrArg (A.parity b.1 * A.pairingConst b.1 c.1 *
    (-1) ^ (extDegree b.2 * (1 + A.degree c.1)) * A.parity c.1 * ·) h'
  simp only [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib] at e ⊢
  refine (Finset.sum_congr rfl fun x _ => ?_).trans (e.trans (Finset.sum_congr rfl fun x _ => ?_))
  · linear_combination A.parity b.1 * A.pairingConst b.1 c.1 * extMul x c.2 3 * hx x
  · ring

variable (K : A.Contractions)

/-- The contractions anticommute with the signs. -/
theorem Contractions.diagonal_parity_mul (i : Fin n) :
    Matrix.diagonal A.parity * K.matrix i + K.matrix i * Matrix.diagonal A.parity = 0 :=
  WeightedAlgebra.diagonal_parity_mul fun a b h => by
    rw [parity, parity, ← K.degree_matrix i a b h, zpow_add₀ (by norm_num)]
    ring

/-- The contractions `κ i ⊗ 1` anticommute with `θ`. -/
theorem Contractions.genMatrix_last_anticomm (i : Fin n) :
    A.adjoin.genMatrix (Fin.last n) * K.double.matrix i +
      K.double.matrix i * A.adjoin.genMatrix (Fin.last n) = 0 := by
  rw [show K.double.matrix i = A.tensorMatrix (K.matrix i) 1 from rfl, genMatrix_adjoin_last,
    tensorMatrix_mul, tensorMatrix_mul, Matrix.mul_one, Matrix.one_mul, tensorMatrix_add_left,
    K.diagonal_parity_mul, tensorMatrix_zero_left]

/-- **The contractions for one more coordinate.** -/
def Contractions.adjoin : A.adjoin.Contractions where
  matrix := Fin.snoc (α := fun _ => Matrix (Fin A.adjoin.size) (Fin A.adjoin.size) ℝ)
    (fun i => A.tensorMatrix (K.matrix i) 1) (A.tensorMatrix (.diagonal A.parity) thetaDeriv)
  degree_matrix i a b h := by
    refine Fin.lastCases (fun h => ?_) (fun i h => ?_) i h
    · have hder : ∀ κ μ, extDer κ μ ≠ 0 → extDegree μ + 1 = extDegree κ := by decide
      rw [Fin.snoc_last, tensorMatrix_thetaDeriv_apply] at h
      have h1 := of_not_not fun h' => h (if_neg h')
      rw [if_pos h1] at h
      change A.degree _ + extDegree _ + 1 = A.degree _ + extDegree _
      rw [← hder _ _ (Int.cast_ne_zero.1 (right_ne_zero_of_mul h)), h1, add_assoc]
    · rw [Fin.snoc_castSucc] at h
      exact K.double.degree_matrix i a b h
  matrix_anticomm i j := by
    refine Fin.lastCases (Fin.lastCases ?_ (fun j => ?_) j)
      (fun i => Fin.lastCases ?_ (fun j => ?_) j) i <;>
      simp only [Fin.snoc_last, Fin.snoc_castSucc, tensorMatrix_mul, Matrix.mul_one,
        Matrix.one_mul, tensorMatrix_add_left]
    · rw [thetaDeriv_mul_self, tensorMatrix_zero_right]
    · rw [K.diagonal_parity_mul, tensorMatrix_zero_left]
    · exact (congrArg (A.tensorMatrix · _) ((add_comm _ _).trans (K.diagonal_parity_mul i))).trans
        tensorMatrix_zero_left
    · rw [K.matrix_anticomm, tensorMatrix_zero_left]
  genMatrix_anticomm i j := by
    have h0 (i : Fin n) : A.adjoin.genMatrix i.castSucc = A.tensorMatrix (A.genMatrix i) 1 :=
      A.genMatrix_double i
    have h1 : Matrix.diagonal A.parity * Matrix.diagonal A.parity = 1 := by
      simp [parity_mul_self]
    have hmix (i : Fin n) :
        A.tensorMatrix (.diagonal A.parity * K.matrix i + K.matrix i * .diagonal A.parity)
          thetaMatrix + A.tensorMatrix (A.genMatrix i * .diagonal A.parity +
            .diagonal A.parity * A.genMatrix i) thetaDeriv = 0 := by
      rw [K.diagonal_parity_mul, add_comm (_ * _ : Matrix _ _ ℝ), diagonal_parity_mul_genMatrix,
        tensorMatrix_zero_left, tensorMatrix_zero_left, add_zero]
    refine Fin.lastCases (Fin.lastCases ?_ (fun j => ?_) j)
      (fun i => Fin.lastCases ?_ (fun j => ?_) j) i <;>
      simp only [Fin.snoc_last, Fin.snoc_castSucc, h0, genMatrix_adjoin_last, tensorMatrix_mul,
        Matrix.mul_one, Matrix.one_mul, tensorMatrix_add_left]
    · rw [h1, tensorMatrix_add_right, thetaMatrix_mul_thetaDeriv, tensorMatrix_one_one,
        if_pos trivial, one_add_one_eq_two]
    · exact (hmix j).trans (if_neg (Fin.castSucc_lt_last j).ne').symm
    · exact (add_comm _ _).trans ((hmix i).trans (if_neg (Fin.castSucc_lt_last i).ne).symm)
    · rw [K.genMatrix_anticomm]
      rcases eq_or_ne i j with rfl | h
      · rw [if_pos rfl, if_pos rfl, ← one_add_one_eq_two, ← tensorMatrix_add_left,
          tensorMatrix_one_one, one_add_one_eq_two]
      · rw [if_neg h, if_neg (by simpa using h), tensorMatrix_zero_left]
  transpose_mul_pairing i := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · ext b c
      rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_apply, Matrix.mul_apply, Fin.snoc_last]
      simp only [Matrix.transpose_apply, Matrix.of_apply, tensorMatrix_thetaDeriv_apply]
      have hp (b c : Fin A.adjoin.size) : A.adjoin.pairingConst b c = _ := A.pairingConst_double b c
      simp only [hp]
      refine (A.sum_adjoin fun x => (if x.1 = (finProdFinEquiv.symm b).1 then A.parity x.1 *
        extDer (finProdFinEquiv.symm b).2 x.2 else 0) *
          ((-1) ^ (extDegree x.2 * (1 + A.degree (finProdFinEquiv.symm c).1)) *
            A.pairingConst x.1 (finProdFinEquiv.symm c).1 *
              extMul x.2 (finProdFinEquiv.symm c).2 3)).trans (Eq.trans ?_ (congrArg₂ _
        (A.parity_double b) (A.sum_adjoin fun x =>
          ((-1) ^ (extDegree (finProdFinEquiv.symm b).2 * (1 + A.degree x.1)) *
            A.pairingConst (finProdFinEquiv.symm b).1 x.1 *
              extMul (finProdFinEquiv.symm b).2 x.2 3) *
                if x.1 = (finProdFinEquiv.symm c).1 then A.parity x.1 *
                  extDer (finProdFinEquiv.symm c).2 x.2 else 0)).symm)
      generalize finProdFinEquiv.symm b = b
      generalize finProdFinEquiv.symm c = c
      simpa using A.sum_extDer_mul_pairing b c
    · rw [Fin.snoc_castSucc]
      exact K.double.transpose_mul_pairing i

theorem Contractions.matrix_adjoin_castSucc (i : Fin n) :
    K.adjoin.matrix i.castSucc = A.tensorMatrix (K.matrix i) 1 := by
  simp only [adjoin, Fin.snoc_castSucc]

theorem Contractions.matrix_adjoin_last :
    K.adjoin.matrix (Fin.last n) = A.tensorMatrix (.diagonal A.parity) thetaDeriv := by
  simp only [adjoin, Fin.snoc_last]

end BVTheory.WeightedAlgebra
