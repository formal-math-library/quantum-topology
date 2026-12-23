import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.GLTwoPoints
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.SLTwoCocharacter

/-!
# The cocharacters of `GL₂`

Over a field every cocharacter of `GL₂` is conjugate to `t ↦ diag(tᵐ, tⁿ)` for integers `n ≤ m`. For
`n < m` its centraliser is a maximal torus, and the unipotent radical of its parabolic subgroup is a
root subgroup.

## Main results

* `ComplementaryLemmas.GLTwoFrobenius.exists_conj_of_frobeniusTorus`: the maximal tori of `GL₂` that are
  stable under Frobenius, each with a Borel subgroup.
-/

noncomputable section

open scoped MatrixGroups LaurentPolynomial TensorProduct
open HopfAlgebra HopfPoint Matrix

namespace ComplementaryLemmas.GLTwoFrobenius

variable {k : Type} [Field k]

/-- The coefficient of `Tⁿ`. -/
def coeffForm (n : ℤ) : k[T;T⁻¹] →ₗ[k] k :=
  Finsupp.lapply n ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

theorem coeffForm_C_mul_T (n m : ℤ) (a : k) :
    coeffForm n (LaurentPolynomial.C a * LaurentPolynomial.T m) = if m = n then a else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  exact Finsupp.single_apply

theorem eq_of_forall_coeffForm {a b : k[T;T⁻¹]} (h : ∀ n, coeffForm n a = coeffForm n b) : a = b :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

/-- The product of the coefficients of `Tᵐ` and `Tⁿ` in the two factors of the comultiplication. -/
theorem mul'_comul (m n : ℤ) (a : k[T;T⁻¹]) :
    LinearMap.mul' k k (TensorProduct.map (coeffForm m) (coeffForm n) (Coalgebra.comul a)) =
      if m = n then coeffForm n a else 0 := by
  induction a using LaurentPolynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add, map_add, map_add, ha, hb, map_add]
    split_ifs <;> simp
  | C_mul_T r a =>
    have h1 := coeffForm_C_mul_T m r (1 : k)
    rw [map_one, one_mul] at h1
    rw [LaurentPolynomial.comul_C_mul_T_self, TensorProduct.map_tmul, LinearMap.mul'_apply,
      coeffForm_C_mul_T, h1]
    split_ifs <;> simp_all

variable (l : GLTwo k →ₐc[k] k[T;T⁻¹])

/-- The coefficients of the matrix of a cocharacter are orthogonal idempotents. -/
theorem sum_coeffForm_mul (m n : ℤ) (i j : Fin 2) :
    coeffForm m (l (GLTwo.x i 0)) * coeffForm n (l (GLTwo.x 0 j)) +
      coeffForm m (l (GLTwo.x i 1)) * coeffForm n (l (GLTwo.x 1 j)) =
        if m = n then coeffForm n (l (GLTwo.x i j)) else 0 := by
  rw [← mul'_comul, ← CoalgHomClass.map_comp_comul_apply, GLTwo.comul_x, Fin.sum_univ_two]
  simp only [map_add, TensorProduct.map_tmul, LinearMap.mul'_apply]
  rfl

theorem counit_cocharacter_x (i j : Fin 2) :
    Coalgebra.counit (R := k) (l (GLTwo.x i j)) = if i = j then 1 else 0 := by
  rw [CoalgHomClass.counit_comp_apply, GLTwo.counit_x]

/-- The columns of the coefficient of `Tⁿ` have weight `n`. -/
theorem mul_coeffForm (n : ℤ) (i j : Fin 2) :
    l (GLTwo.x i 0) * LaurentPolynomial.C (coeffForm n (l (GLTwo.x 0 j))) +
      l (GLTwo.x i 1) * LaurentPolynomial.C (coeffForm n (l (GLTwo.x 1 j))) =
        LaurentPolynomial.C (coeffForm n (l (GLTwo.x i j))) * LaurentPolynomial.T n := by
  have hC : ∀ (r : ℤ) (a : k[T;T⁻¹]) (c : k), coeffForm r (a * LaurentPolynomial.C c) =
      coeffForm r a * c := fun r a c ↦ by
    rw [mul_comm, ← LaurentPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul, mul_comm]
  refine eq_of_forall_coeffForm fun r ↦ ?_
  rw [map_add, hC, hC, sum_coeffForm_mul, coeffForm_C_mul_T]
  simp only [eq_comm]

/-- For every cocharacter of `GL₂` there is a basis of weight vectors of determinant one. -/
theorem exists_weights : ∃ (h : SL(2, k)) (w : Fin 2 → ℤ), ∀ i j,
    l (GLTwo.x i 0) * LaurentPolynomial.C (h.1 0 j) +
      l (GLTwo.x i 1) * LaurentPolynomial.C (h.1 1 j) =
        LaurentPolynomial.C (h.1 i j) * LaurentPolynomial.T (w j) := by
  obtain ⟨m, hm⟩ : ∃ m, coeffForm m (l (GLTwo.x 0 0)) ≠ 0 := by
    by_contra! h0
    have h1 := counit_cocharacter_x l 0 0
    rw [eq_of_forall_coeffForm (b := 0) fun n ↦ (h0 n).trans (map_zero _).symm] at h1
    simp at h1
  obtain ⟨n, hn⟩ : ∃ n, coeffForm m (l (GLTwo.x 0 0)) * coeffForm n (l (GLTwo.x 1 1)) -
      coeffForm n (l (GLTwo.x 0 1)) * coeffForm m (l (GLTwo.x 1 0)) ≠ 0 := by
    by_contra! h0
    have h1 : coeffForm m (l (GLTwo.x 0 0)) • l (GLTwo.x 1 1) =
        coeffForm m (l (GLTwo.x 1 0)) • l (GLTwo.x 0 1) := eq_of_forall_coeffForm fun n ↦ by
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linear_combination h0 n
    have h2 := congrArg (Coalgebra.counit (R := k)) h1
    rw [map_smul, map_smul, counit_cocharacter_x, counit_cocharacter_x] at h2
    exact hm (by simpa using h2)
  let D := coeffForm m (l (GLTwo.x 0 0)) * coeffForm n (l (GLTwo.x 1 1)) -
      coeffForm n (l (GLTwo.x 0 1)) * coeffForm m (l (GLTwo.x 1 0))
  refine ⟨⟨!![coeffForm m (l (GLTwo.x 0 0)), coeffForm n (l (GLTwo.x 0 1)) * D⁻¹;
    coeffForm m (l (GLTwo.x 1 0)), coeffForm n (l (GLTwo.x 1 1)) * D⁻¹], ?_⟩, ![m, n],
    fun i j ↦ ?_⟩
  · rw [det_fin_two_of]
    refine Eq.trans ?_ (mul_inv_cancel₀ hn)
    ring
  · fin_cases j
    · fin_cases i
      · exact mul_coeffForm l m 0 0
      · exact mul_coeffForm l m 1 0
    · have h1 : ∀ i, l (GLTwo.x i 0) * LaurentPolynomial.C (coeffForm n (l (GLTwo.x 0 1)) * D⁻¹) +
          l (GLTwo.x i 1) * LaurentPolynomial.C (coeffForm n (l (GLTwo.x 1 1)) * D⁻¹) =
            LaurentPolynomial.C (coeffForm n (l (GLTwo.x i 1)) * D⁻¹) * LaurentPolynomial.T n :=
        fun i ↦ by
          rw [map_mul, map_mul, map_mul]
          linear_combination LaurentPolynomial.C D⁻¹ * mul_coeffForm l n i 1
      fin_cases i
      · exact h1 0
      · exact h1 1

/-- The diagonal matrix with the entries `T ^ w 0` and `T ^ w 1`. -/
def monomialDiag (k : Type) [Field k] (w : Fin 2 → ℤ) : GL (Fin 2) k[T;T⁻¹] where
  val := diagonal fun i ↦ LaurentPolynomial.T (w i)
  inv := diagonal fun i ↦ LaurentPolynomial.T (-w i)
  val_inv := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    simp only [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  inv_val := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    simp only [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

/-- The entries of the conjugate of a constant matrix. -/
theorem monomialDiag_conj_apply (w : Fin 2 → ℤ) (g : GL (Fin 2) k) (i j : Fin 2) :
    (monomialDiag k w * GeneralLinearGroup.map LaurentPolynomial.C g * (monomialDiag k w)⁻¹) i j =
      LaurentPolynomial.C (g i j) * LaurentPolynomial.T (w i - w j) := by
  have h : (monomialDiag k w * GeneralLinearGroup.map LaurentPolynomial.C g *
      (monomialDiag k w)⁻¹).val = diagonal (fun i ↦ LaurentPolynomial.T (w i)) *
        g.val.map LaurentPolynomial.C * diagonal (fun i ↦ LaurentPolynomial.T (-w i)) := rfl
  rw [h, mul_diagonal, diagonal_mul, map_apply, sub_eq_add_neg, LaurentPolynomial.T_add]
  ring

/-- Every cocharacter of `GL₂` is conjugate to `t ↦ diag(tᵐ, tⁿ)` for integers `m` and `n`. -/
theorem exists_cocharacter_eq : ∃ (h : SL(2, k)) (w : Fin 2 → ℤ),
    Points.ofAlgHom k (GLTwo k) (l : GLTwo k →ₐ[k] k[T;T⁻¹]) = pointsEquiv k k[T;T⁻¹]
      (GeneralLinearGroup.map LaurentPolynomial.C (h : GL (Fin 2) k) * monomialDiag k w *
        (GeneralLinearGroup.map LaurentPolynomial.C (h : GL (Fin 2) k))⁻¹) := by
  obtain ⟨h, w, hw⟩ := exists_weights l
  obtain ⟨g, hg⟩ := (pointsEquiv k k[T;T⁻¹]).surjective
    (Points.ofAlgHom k (GLTwo k) (l : GLTwo k →ₐ[k] k[T;T⁻¹]))
  have hg' : ∀ i j, g i j = l (GLTwo.x i j) := fun i j ↦ by
    rw [← pointsEquiv_x (k := k), hg]
    rfl
  refine ⟨h, w, ?_⟩
  rw [← hg, EmbeddingLike.apply_eq_iff_eq, eq_mul_inv_iff_mul_eq]
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  have h1 : (GeneralLinearGroup.map LaurentPolynomial.C (h : GL (Fin 2) k) * monomialDiag k w).val =
      h.1.map LaurentPolynomial.C * diagonal (fun i ↦ LaurentPolynomial.T (w i)) := rfl
  rw [h1, mul_diagonal, map_apply, ← hw i j, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
    hg', hg']
  rfl

variable {l} {h : GL (Fin 2) k} {w : Fin 2 → ℤ}
  (hl : Points.ofAlgHom k (GLTwo k) (l : GLTwo k →ₐ[k] k[T;T⁻¹]) =
    pointsEquiv k k[T;T⁻¹] (GeneralLinearGroup.map LaurentPolynomial.C h * monomialDiag k w *
      (GeneralLinearGroup.map LaurentPolynomial.C h)⁻¹))

include hl

/-- The conjugate of a constant matrix by a cocharacter. -/
theorem conjByCocharacter_pointsEquiv (g : GL (Fin 2) k) :
    conjByCocharacter l k (pointsEquiv k k (h * g * h⁻¹)) = pointsEquiv k k[T;T⁻¹]
      (GeneralLinearGroup.map LaurentPolynomial.C h * (monomialDiag k w *
        GeneralLinearGroup.map LaurentPolynomial.C g * (monomialDiag k w)⁻¹) *
          (GeneralLinearGroup.map LaurentPolynomial.C h)⁻¹) := by
  have hlift : AddMonoidAlgebra.lift k k[T;T⁻¹] ℤ (AddMonoidAlgebra.of k ℤ) =
      AlgHom.id k k[T;T⁻¹] :=
    (AddMonoidAlgebra.lift k k[T;T⁻¹] ℤ).apply_symm_apply (AlgHom.id k k[T;T⁻¹])
  have hC : GeneralLinearGroup.map ((IsScalarTower.toAlgHom k k k[T;T⁻¹] : k →ₐ[k] k[T;T⁻¹]) :
      k →+* k[T;T⁻¹]) (h * g * h⁻¹) = GeneralLinearGroup.map LaurentPolynomial.C h *
        GeneralLinearGroup.map LaurentPolynomial.C g *
          (GeneralLinearGroup.map LaurentPolynomial.C h)⁻¹ := by
    rw [← map_inv, ← map_mul, ← map_mul]
    rfl
  have hid : ∀ x : GL (Fin 2) k[T;T⁻¹], GeneralLinearGroup.map
      ((AlgHom.id k k[T;T⁻¹] : k[T;T⁻¹] →ₐ[k] k[T;T⁻¹]) : k[T;T⁻¹] →+* k[T;T⁻¹]) x = x :=
    fun _ ↦ rfl
  rw [conjByCocharacter, hlift, hl, MonoidHom.comp_apply, pointsMap_pointsEquiv,
    pointsMap_pointsEquiv, hC, hid, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
    MulAut.conj_apply]
  exact SLTwoFrobenius.conj_mul_conj _ _ _ _

/-- The centraliser of a cocharacter. -/
theorem mem_dynamicLevi_iff (g : GL (Fin 2) k) :
    pointsEquiv k k (h * g * h⁻¹) ∈ dynamicLevi l k ↔ ∀ i j, w i ≠ w j → g i j = 0 := by
  have h1 : pointsEquiv k k (h * g * h⁻¹) ∈ dynamicLevi l k ↔ ∃ x : GL (Fin 2) k,
      GeneralLinearGroup.map LaurentPolynomial.C x = monomialDiag k w *
        GeneralLinearGroup.map LaurentPolynomial.C g * (monomialDiag k w)⁻¹ := by
    rw [dynamicLevi, Subgroup.mem_comap, conjByCocharacter_pointsEquiv hl, MonoidHom.mem_range]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨x, rfl⟩ := (pointsEquiv k k).surjective x
      rw [pointsMap_pointsEquiv, EmbeddingLike.apply_eq_iff_eq] at hx
      refine ⟨h⁻¹ * x * h, ?_⟩
      rw [map_mul, map_mul, map_inv]
      have hx' : GeneralLinearGroup.map LaurentPolynomial.C x = _ := hx
      rw [hx']
      group
    · rintro ⟨x, hx⟩
      refine ⟨pointsEquiv k k (h * x * h⁻¹), ?_⟩
      rw [pointsMap_pointsEquiv, ← hx, ← map_inv, ← map_mul, ← map_mul]
      rfl
  have hT := fun (r : ℤ) (a : k) ↦ coeffForm_C_mul_T r 0 a
  simp only [LaurentPolynomial.T_zero, mul_one] at hT
  rw [h1]
  constructor
  · rintro ⟨x, hx⟩ i j hij
    have h2 := congrArg (fun y : GL (Fin 2) k[T;T⁻¹] ↦ coeffForm (w i - w j) (y i j)) hx
    simp only [monomialDiag_conj_apply, coeffForm_C_mul_T, if_true] at h2
    rw [← h2]
    exact (hT _ _).trans (if_neg (sub_ne_zero.2 hij).symm)
  · intro hg
    refine ⟨g, Units.ext (Matrix.ext fun i j ↦ ?_)⟩
    refine Eq.trans ?_ (monomialDiag_conj_apply w g i j).symm
    change LaurentPolynomial.C (g i j) = _
    by_cases hij : w i = w j
    · rw [hij, sub_self, LaurentPolynomial.T_zero, mul_one]
    · rw [hg i j hij, map_zero, zero_mul]

/-- The unipotent radical of the parabolic subgroup of a cocharacter. -/
theorem mem_dynamicRadical_iff (hw : w 1 < w 0) (g : GL (Fin 2) k) :
    pointsEquiv k k (h * g * h⁻¹) ∈ dynamicRadical l k ↔ g 0 0 = 1 ∧ g 1 0 = 0 ∧ g 1 1 = 1 := by
  have hC : GeneralLinearGroup.map Polynomial.toLaurent (GeneralLinearGroup.map Polynomial.C h) =
      GeneralLinearGroup.map LaurentPolynomial.C h :=
    Units.ext (Matrix.ext fun i j ↦ Polynomial.toLaurent_C _)
  have hE : ∀ x : GL (Fin 2) (Polynomial k), pointsEquiv k (Polynomial k) x ∈
      (pointsMap k (GLTwo k) ((Polynomial.aeval (0 : k)).restrictScalars k)).ker ↔
        GeneralLinearGroup.map (Polynomial.evalRingHom 0) x = 1 := fun x ↦ by
    rw [MonoidHom.mem_ker, pointsMap_pointsEquiv, EmbeddingLike.map_eq_one_iff]
    rfl
  have h1 : pointsEquiv k k (h * g * h⁻¹) ∈ dynamicRadical l k ↔ ∃ x : GL (Fin 2) (Polynomial k),
      GeneralLinearGroup.map (Polynomial.evalRingHom 0) x = 1 ∧
        GeneralLinearGroup.map Polynomial.toLaurent x = monomialDiag k w *
          GeneralLinearGroup.map LaurentPolynomial.C g * (monomialDiag k w)⁻¹ := by
    rw [dynamicRadical, Subgroup.mem_comap, conjByCocharacter_pointsEquiv hl, Subgroup.mem_map]
    constructor
    · rintro ⟨x, hx0, hx⟩
      obtain ⟨x, rfl⟩ := (pointsEquiv k (Polynomial k)).surjective x
      rw [pointsMap_pointsEquiv, EmbeddingLike.apply_eq_iff_eq] at hx
      have hx' : GeneralLinearGroup.map Polynomial.toLaurent x = _ := hx
      refine ⟨(GeneralLinearGroup.map Polynomial.C h)⁻¹ * x * GeneralLinearGroup.map Polynomial.C h,
        ?_, ?_⟩
      · rw [map_mul, map_mul, (hE x).1 hx0, map_inv, mul_one, inv_mul_cancel]
      · rw [map_mul, map_mul, map_inv, hC, hx']
        group
    · rintro ⟨x, hx0, hx⟩
      refine ⟨pointsEquiv k (Polynomial k) (GeneralLinearGroup.map Polynomial.C h * x *
        (GeneralLinearGroup.map Polynomial.C h)⁻¹), (hE _).2 ?_, ?_⟩
      · rw [map_mul, map_mul, hx0, map_inv, mul_one, mul_inv_cancel]
      · have h1 : GeneralLinearGroup.map Polynomial.toLaurent (GeneralLinearGroup.map Polynomial.C
            h * x * (GeneralLinearGroup.map Polynomial.C h)⁻¹) =
              GeneralLinearGroup.map LaurentPolynomial.C h *
              GeneralLinearGroup.map Polynomial.toLaurent x *
                (GeneralLinearGroup.map LaurentPolynomial.C h)⁻¹ := by
          rw [map_mul, map_mul, map_inv, hC]
        rw [pointsMap_pointsEquiv, ← hx, ← h1]
        rfl
  rw [h1]
  constructor
  · rintro ⟨x, hx0, hx⟩
    have key : ∀ i j, w i ≤ w j → g i j = (1 : Matrix (Fin 2) (Fin 2) k) i j := fun i j hij ↦ by
      obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hij)
      have h2 : Polynomial.toLaurent (x i j) =
          LaurentPolynomial.C (g i j) * LaurentPolynomial.T (-d) := by
        rw [← hd, neg_sub, ← monomialDiag_conj_apply, ← hx]
        rfl
      have h3 : Polynomial.toLaurent (x i j * Polynomial.X ^ d) =
          Polynomial.toLaurent (Polynomial.C (g i j)) := by
        rw [map_mul, h2, Polynomial.toLaurent_X_pow, LaurentPolynomial.mul_T_assoc, neg_add_cancel,
          LaurentPolynomial.T_zero, mul_one, Polynomial.toLaurent_C]
      have h4 := congrArg (Polynomial.eval 0) (Polynomial.toLaurent_injective h3)
      have h5 : (x i j).eval 0 = (1 : Matrix (Fin 2) (Fin 2) k) i j :=
        congrArg (fun y : GL (Fin 2) k ↦ y i j) hx0
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, h5] at h4
      rw [← h4]
      rcases eq_or_ne i j with rfl | hne
      · rw [sub_self] at hd
        rw [Int.natCast_eq_zero.1 hd.symm, pow_zero, mul_one]
      · rw [one_apply_ne hne, zero_mul]
    exact ⟨key 0 0 le_rfl, key 1 0 hw.le, key 1 1 le_rfl⟩
  · rintro ⟨h00, h10, h11⟩
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hw.le)
    have hd0 : d ≠ 0 := by omega
    let x : SL(2, Polynomial k) :=
      ⟨!![1, Polynomial.C (g 0 1) * Polynomial.X ^ d; 0, 1], by simp⟩
    refine ⟨x, Units.ext (Matrix.ext fun i j ↦ ?_), Units.ext (Matrix.ext fun i j ↦ ?_)⟩
    · change Polynomial.evalRingHom 0 (!![1, Polynomial.C (g 0 1) * Polynomial.X ^ d; 0, 1] i j) =
        (1 : Matrix (Fin 2) (Fin 2) k) i j
      fin_cases i <;> fin_cases j <;> simp [hd0]
    · refine Eq.trans ?_ (monomialDiag_conj_apply w g i j).symm
      change Polynomial.toLaurent (!![1, Polynomial.C (g 0 1) * Polynomial.X ^ d; 0, 1] i j) = _
      fin_cases i <;> fin_cases j <;> simp [h00, h10, h11, hd]

omit hl

/-- A cocharacter of `GL₂` whose centraliser is commutative is conjugate to `t ↦ diag(tᵐ, tⁿ)` with
`n < m`: its centraliser is conjugate to the diagonal torus, and the unipotent radical of its
parabolic subgroup to the group of the upper unitriangular matrices. -/
theorem exists_conj_of_comm (l : GLTwo k →ₐc[k] k[T;T⁻¹])
    (hl : ∀ a ∈ dynamicLevi l k, ∀ b ∈ dynamicLevi l k, a * b = b * a) :
    ∃ h : SL(2, k), ∀ g : GL (Fin 2) k,
      (pointsEquiv k k (h * g * (h : GL (Fin 2) k)⁻¹) ∈ dynamicLevi l k ↔ g 0 1 = 0 ∧ g 1 0 = 0) ∧
        (pointsEquiv k k (h * g * (h : GL (Fin 2) k)⁻¹) ∈ dynamicRadical l k ↔
          g 0 0 = 1 ∧ g 1 0 = 0 ∧ g 1 1 = 1) := by
  obtain ⟨h, w, hw⟩ := exists_cocharacter_eq l
  have key : ∀ (h : SL(2, k)) (w : Fin 2 → ℤ) (_ : w 1 < w 0),
      Points.ofAlgHom k (GLTwo k) (l : GLTwo k →ₐ[k] k[T;T⁻¹]) = pointsEquiv k k[T;T⁻¹]
        (GeneralLinearGroup.map LaurentPolynomial.C (h : GL (Fin 2) k) * monomialDiag k w *
          (GeneralLinearGroup.map LaurentPolynomial.C (h : GL (Fin 2) k))⁻¹) →
      ∀ g : GL (Fin 2) k,
        (pointsEquiv k k (h * g * (h : GL (Fin 2) k)⁻¹) ∈ dynamicLevi l k ↔
          g 0 1 = 0 ∧ g 1 0 = 0) ∧
        (pointsEquiv k k (h * g * (h : GL (Fin 2) k)⁻¹) ∈ dynamicRadical l k ↔
          g 0 0 = 1 ∧ g 1 0 = 0 ∧ g 1 1 = 1) := fun h w hlt hw g ↦ by
    refine ⟨(mem_dynamicLevi_iff hw g).trans ⟨fun h0 ↦ ⟨h0 0 1 hlt.ne', h0 1 0 hlt.ne⟩,
      fun h0 i j hij ↦ ?_⟩, mem_dynamicRadical_iff hw hlt g⟩
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h0.1
    · exact h0.2
    · exact (hij rfl).elim
  rcases lt_trichotomy (w 1) (w 0) with hlt | heq | hlt
  · exact ⟨h, key h w hlt hw⟩
  · exfalso
    have hmem : ∀ g : GL (Fin 2) k,
        pointsEquiv k k (h * g * (h : GL (Fin 2) k)⁻¹) ∈ dynamicLevi l k := fun g ↦ by
      rw [mem_dynamicLevi_iff hw]
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact (hij heq.symm).elim
      · exact (hij heq).elim
      · exact (hij rfl).elim
    have h1 := hl _ (hmem (SLTwoFrobenius.weyl : SL(2, k))) _
      (hmem (SLTwoFrobenius.upperHom (.ofAdd (1 : k))))
    rw [← map_mul (pointsEquiv k k), ← map_mul (pointsEquiv k k), EmbeddingLike.apply_eq_iff_eq,
      conj_mul, conj_mul, mul_left_inj, mul_right_inj] at h1
    have h2 : (!![0, -1; 1, 0] * !![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) k) 0 0 =
        (!![1, 1; 0, 1] * !![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) k) 0 0 :=
      congrArg (fun g : GL (Fin 2) k ↦ g 0 0) h1
    simp at h2
  · refine ⟨h * SLTwoFrobenius.weyl, key _ ![w 1, w 0] hlt (hw.trans (congrArg _ ?_))⟩
    have h0 : monomialDiag k w * GeneralLinearGroup.map LaurentPolynomial.C
        (SLTwoFrobenius.weyl : SL(2, k)) = GeneralLinearGroup.map LaurentPolynomial.C
          (SLTwoFrobenius.weyl : SL(2, k)) * monomialDiag k ![w 1, w 0] := by
      refine Units.ext ?_
      have h1 : (GeneralLinearGroup.map LaurentPolynomial.C
          ((SLTwoFrobenius.weyl : SL(2, k)) : GL (Fin 2) k)).val = !![0, -1; 1, 0] := by
        refine Matrix.ext fun i j ↦ ?_
        change LaurentPolynomial.C ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) k) i j) = _
        fin_cases i <;> fin_cases j <;> simp
      rw [Units.val_mul, Units.val_mul, h1]
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [monomialDiag, Matrix.mul_apply]
    rw [map_mul, map_mul, _root_.mul_inv_rev, mul_assoc _ _ (monomialDiag k _), ← h0]
    group

/-- The group of the diagonal matrices. -/
def diagonalTorus (k : Type) [Field k] : Subgroup (GL (Fin 2) k) :=
  (Units.map (diagonalRingHom (Fin 2) k : (Fin 2 → k) →* Matrix (Fin 2) (Fin 2) k)).range

theorem mem_diagonalTorus {g : GL (Fin 2) k} : g ∈ diagonalTorus k ↔ g 0 1 = 0 ∧ g 1 0 = 0 := by
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨diagonal_apply_ne d.val zero_ne_one, diagonal_apply_ne d.val one_ne_zero⟩
  · rintro ⟨h01, h10⟩
    have h1 : ∀ i, g i i * g⁻¹ i i = 1 := fun i ↦ by
      have h2 := congrArg (fun x : GL (Fin 2) k ↦ x i i) (mul_inv_cancel g)
      simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Units.val_one, one_apply_eq]
        at h2
      fin_cases i
      · simpa [h01] using h2
      · simpa [h10] using h2
    refine ⟨⟨fun i ↦ g i i, fun i ↦ g⁻¹ i i, funext h1, funext fun i ↦ (mul_comm _ _).trans (h1 i)⟩,
      Units.ext (Matrix.ext fun i j ↦ ?_)⟩
    change diagonal (fun i ↦ g i i) i j = g i j
    fin_cases i <;> fin_cases j <;> simp [h01, h10]

/-- The upper unitriangular matrices. -/
theorem mem_map_toGL_upperHom {g : GL (Fin 2) k} :
    g ∈ SLTwoFrobenius.upperHom.range.map SpecialLinearGroup.toGL ↔
      g 0 0 = 1 ∧ g 1 0 = 0 ∧ g 1 1 = 1 := by
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h00, h10, h11⟩
    refine ⟨_, ⟨.ofAdd (g 0 1), rfl⟩, Units.ext (Eq.trans ?_ (eta_fin_two g.val).symm)⟩
    rw [h00, h10, h11]
    rfl

/-- The maximal tori of `GL₂` that are stable under Frobenius, each with a Borel subgroup: the torus
and the unipotent radical of the Borel subgroup are conjugate to the diagonal torus and the group of
the upper unitriangular matrices by a matrix `h` of determinant one that Frobenius either fixes or
multiplies by the Weyl element. -/
theorem exists_conj_of_frobeniusTorus [IsAlgClosed k] {p f : ℕ} [Fact p.Prime] [CharP k p]
    (hf : 1 ≤ f) (T : FrobeniusTorus (frobenius k p f)) :
    ∃ h : SL(2, k), (SpecialLinearGroup.map (iterateFrobenius k p f) h = h ∨
        SpecialLinearGroup.map (iterateFrobenius k p f) h = h * SLTwoFrobenius.weyl) ∧
      T.torus = ((diagonalTorus k).map (MulAut.conj (h : GL (Fin 2) k)).toMonoidHom).map
        (pointsEquiv k k).toMonoidHom ∧
      T.radical = ((SLTwoFrobenius.upperHom.range.map SpecialLinearGroup.toGL).map
        (MulAut.conj (h : GL (Fin 2) k)).toMonoidHom).map (pointsEquiv k k).toMonoidHom := by
  obtain ⟨h, hh⟩ := exists_conj_of_comm T.cocharacter T.comm
  obtain ⟨a, ha⟩ := SLTwoFrobenius.exists_mul_diagHom (φ := iterateFrobenius k p f) (q := p ^ f)
    (fun x ↦ iterateFrobenius_def p f x) (one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega))
    (h := h) fun a ↦ by
      have h1 := Subgroup.mem_map_of_mem (pointsEnd (frobenius k p f) k)
        ((hh (SLTwoFrobenius.diagHom a)).1.2 ⟨rfl, rfl⟩)
      rw [T.map_torus, pointsEnd_pointsEquiv] at h1
      obtain ⟨b, hb⟩ := (SLTwoFrobenius.exists_diagHom_eq_iff (h⁻¹ * SpecialLinearGroup.map
        (iterateFrobenius k p f) (h * SLTwoFrobenius.diagHom a * h⁻¹) * h)).2
          ((hh (SpecialLinearGroup.toGL (h⁻¹ * SpecialLinearGroup.map
            (iterateFrobenius k p f) (h * SLTwoFrobenius.diagHom a * h⁻¹) * h))).1.1 (by
              convert h1 using 2
              rw [← map_inv, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
              refine (congrArg SpecialLinearGroup.toGL ?_).trans (b := SpecialLinearGroup.toGL
                (SpecialLinearGroup.map (iterateFrobenius k p f)
                  (h * SLTwoFrobenius.diagHom a * h⁻¹))) (Units.ext rfl)
              group))
      exact ⟨b, by rw [hb]; group⟩
  have key : ∀ (S : Subgroup (Points k (GLTwo k) k)) (D : Subgroup (GL (Fin 2) k)),
      (∀ g, pointsEquiv k k (h * g * (h : GL (Fin 2) k)⁻¹) ∈ S ↔ g ∈ D) →
        (∀ g, SLTwoFrobenius.diagHom a * g * (SLTwoFrobenius.diagHom a : GL (Fin 2) k)⁻¹ ∈ D ↔
          g ∈ D) → S = (D.map (MulAut.conj ((h * SLTwoFrobenius.diagHom a : SL(2, k)) :
            GL (Fin 2) k)).toMonoidHom).map (pointsEquiv k k).toMonoidHom := fun S D hS hD ↦ by
    ext y
    obtain ⟨y, rfl⟩ := (pointsEquiv k k).surjective y
    obtain ⟨y, rfl⟩ := (MulAut.conj ((h * SLTwoFrobenius.diagHom a : SL(2, k)) :
      GL (Fin 2) k)).surjective y
    rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply, Subgroup.mem_map_equiv,
      MulEquiv.symm_apply_apply, ← hD, ← hS, MulAut.conj_apply, map_mul SpecialLinearGroup.toGL,
      _root_.mul_inv_rev]
    simp only [mul_assoc]
  refine ⟨h * SLTwoFrobenius.diagHom a, ha,
    key _ _ (fun g ↦ (hh g).1.trans mem_diagonalTorus.symm) fun g ↦ ?_,
    key _ _ (fun g ↦ (hh g).2.trans mem_map_toGL_upperHom.symm) fun g ↦ ?_⟩
  · have h1 : (SLTwoFrobenius.diagHom a : GL (Fin 2) k) ∈ diagonalTorus k :=
      mem_diagonalTorus.2 ⟨rfl, rfl⟩
    rw [Subgroup.mul_mem_cancel_right _ (inv_mem h1), Subgroup.mul_mem_cancel_left _ h1]
  · have h1 : ∀ (a : kˣ) (g : GL (Fin 2) k),
        g ∈ SLTwoFrobenius.upperHom.range.map SpecialLinearGroup.toGL →
          SLTwoFrobenius.diagHom a * g * (SLTwoFrobenius.diagHom a : GL (Fin 2) k)⁻¹ ∈
            SLTwoFrobenius.upperHom.range.map SpecialLinearGroup.toGL := by
      rintro a _ ⟨_, ⟨c, rfl⟩, rfl⟩
      refine ⟨_, ⟨.ofAdd ((a : k) ^ 2 * c.toAdd), rfl⟩, ?_⟩
      rw [eq_mul_inv_iff_mul_eq, ← map_mul, ← map_mul, ← SLTwoFrobenius.diagHom_mul_upperHom,
        ofAdd_toAdd]
    refine ⟨fun hg ↦ ?_, h1 a g⟩
    have h2 := h1 a⁻¹ _ hg
    rwa [map_inv, map_inv, inv_inv, mul_assoc, inv_mul_cancel_right, inv_mul_cancel_left] at h2

end ComplementaryLemmas.GLTwoFrobenius
