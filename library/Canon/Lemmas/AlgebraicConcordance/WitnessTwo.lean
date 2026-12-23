/-
Independent classes of order two in the algebraic concordance group.
-/
import Canon.Lemmas.AlgebraicConcordance.WitnessBlocks
import Canon.Lemmas.AlgebraicConcordance.Metabolic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Classes of order two

Two copies of the matrix with rows `a, 1` and `0, -a` are metabolic, and the determinant of its
symmetrisation is `-(4 a² + 1)`.  For a metabolic form this determinant is a square up to sign,
so a sum of such matrices with pairwise coprime `4 a² + 1` is no double.

## Main results

* `AlgConc.Witness.hasMetaboliser_two_twist`: two copies are metabolic.
* `AlgConc.Witness.isSquare_abs_det_of_hasMetaboliser`: the determinant of a metabolic form.
* `AlgConc.Witness.exists_orderTwo_family`: the family with no finite sum a double.
-/

open Module Matrix

namespace AlgConc.Witness

/-- Two copies of the matrix with rows `a, 1` and `0, -a` have a metaboliser. -/
theorem hasMetaboliser_two_twist {a : ℤ} (ha : a ≠ 0) :
    HasMetaboliser (Matrix.toBilin'
      ((blockDiagonal' fun _ : Fin 2 => twist a (-a)).map (Int.cast : ℤ → ℚ))) := by
  have ha' : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
  set P : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 1, (a : ℚ)⁻¹] with hP
  let f : (Fin 2 → ℚ) →ₗ[ℚ] ((Σ _ : Fin 2, Fin 2) → ℚ) :=
    LinearMap.pi fun p => if p.1 = 0 then LinearMap.proj p.2
      else (LinearMap.proj p.2).comp P.mulVecLin
  have hinj : Function.Injective f := fun x y h => funext fun i => by
    simpa [f] using congrFun h ⟨0, i⟩
  refine ⟨LinearMap.range f, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [Matrix.toBilin'_apply', dotProduct_twistSum_mulVec]
    simp [f, hP, mulVec, dotProduct, Fin.sum_univ_two]
    field_simp
    ring
  · rw [LinearMap.finrank_range_of_inj hinj, finrank_fintype_fun_eq_card,
      finrank_fintype_fun_eq_card]
    simp

/-- If a rational form has a metaboliser, the determinant of its symmetrisation is a square up
to sign. -/
theorem isSquare_abs_det_of_hasMetaboliser {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℚ} (h : HasMetaboliser (Matrix.toBilin' A)) :
    IsSquare |(A + Aᵀ).det| := by
  obtain ⟨L, hL, hdim⟩ := h
  obtain ⟨L', hc⟩ := Submodule.exists_isCompl L
  have hdim' : finrank ℚ L' = finrank ℚ L := by
    have := Submodule.finrank_add_eq_of_isCompl hc
    omega
  let b : Basis (Fin (finrank ℚ L) ⊕ Fin (finrank ℚ L)) ℚ (ι → ℚ) :=
    ((finBasis ℚ L).prod (finBasisOfFinrankEq ℚ L' hdim')).map
      (Submodule.prodEquivOfIsCompl L L' hc)
  have hbL : ∀ i, b (Sum.inl i) ∈ L := fun i => by simp [b]
  set M : Matrix ι (Fin (finrank ℚ L) ⊕ Fin (finrank ℚ L)) ℚ := (Pi.basisFun ℚ ι).toMatrix b
    with hM
  have hMb : ∀ i j, M i j = b j i := fun i j => by simp [hM, Basis.toMatrix_apply]
  set S := Mᵀ * (A + Aᵀ) * M with hS
  have hS11 : S.toBlocks₁₁ = 0 := by
    ext i j
    have h1 := hL _ (hbL i) _ (hbL j)
    have h2 := hL _ (hbL j) _ (hbL i)
    rw [Matrix.toBilin'_apply'] at h1 h2
    rw [dotProduct_comm, ← vecMul_transpose, ← dotProduct_mulVec] at h2
    have e : S (Sum.inl i) (Sum.inl j) =
        b (Sum.inl i) ⬝ᵥ (A + Aᵀ) *ᵥ b (Sum.inl j) := by
      rw [hS, Matrix.mul_assoc]
      simp only [mul_apply, transpose_apply, hMb, dotProduct, mulVec]
    simp only [toBlocks₁₁, of_apply, e, Matrix.zero_apply]
    rw [add_mulVec, dotProduct_add, h1, h2, add_zero]
  -- exchanging the two halves of the columns makes the matrix triangular
  have habs : |S.det| = |S.toBlocks₁₂.det * S.toBlocks₂₁.det| := by
    have hsub : S.submatrix id (Equiv.sumComm _ _) =
        fromBlocks S.toBlocks₁₂ 0 S.toBlocks₂₂ S.toBlocks₂₁ := by
      ext (i | i) (j | j) <;> simp [toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]
      exact congrFun (congrFun hS11 i) j
    have hperm := congrArg abs (det_permute'
      (Equiv.sumComm (Fin (finrank ℚ L)) (Fin (finrank ℚ L))) S)
    rw [hsub, det_fromBlocks_zero₁₂, abs_mul] at hperm
    rw [abs_mul, hperm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign
      (Equiv.sumComm (Fin (finrank ℚ L)) (Fin (finrank ℚ L)))) with e | e <;> simp [e]
  have hsymm : S.toBlocks₂₁ = S.toBlocks₁₂ᵀ := by
    have hSt : Sᵀ = S := by
      simp [hS, transpose_mul, Matrix.mul_assoc, transpose_add, add_comm]
    ext i j
    simp only [toBlocks₂₁, toBlocks₁₂, of_apply, transpose_apply]
    exact (congrFun (congrFun hSt (Sum.inr i)) (Sum.inl j)).symm.trans rfl
  rw [hsymm, det_transpose, abs_mul_self] at habs
  -- compare with the determinant in the standard basis
  have hcard : Fintype.card ι = Fintype.card (Fin (finrank ℚ L) ⊕ Fin (finrank ℚ L)) := by
    rw [← finrank_fintype_fun_eq_card (R := ℚ), finrank_eq_card_basis b]
  let e : ι ≃ Fin (finrank ℚ L) ⊕ Fin (finrank ℚ L) := Fintype.equivOfCardEq hcard
  set M' : Matrix ι ι ℚ := M.submatrix id e with hM'
  have hdetS : (M'ᵀ * (A + Aᵀ) * M').det = S.det := by
    rw [show M'ᵀ * (A + Aᵀ) * M' = S.submatrix e e by
      rw [hM', hS]
      ext i j
      simp [mul_apply]]
    exact det_submatrix_equiv_self _ _
  have hne : M'.det ≠ 0 := by
    have hmul : ((b.reindex e.symm).toMatrix (Pi.basisFun ℚ ι)) * M' = 1 := by
      have e1 : M' = (Pi.basisFun ℚ ι).toMatrix (b.reindex e.symm) := by
        ext i j
        simp [hM', hM, Basis.toMatrix_apply]
      rw [e1, Basis.toMatrix_mul_toMatrix_flip]
    intro h0
    simpa [h0] using congrArg Matrix.det hmul
  rw [det_mul, det_mul, det_transpose] at hdetS
  refine ⟨|S.toBlocks₁₂.det / M'.det|, ?_⟩
  rw [← abs_mul, div_mul_div_comm, abs_div, abs_mul_self, eq_div_iff (abs_ne_zero.2
    (mul_ne_zero hne hne)), ← abs_mul]
  rw [show (A + Aᵀ).det * (M'.det * M'.det) = M'.det * (A + Aᵀ).det * M'.det by ring, hdetS,
    habs]

/-- A double of a rational form has a square determinant, so sums of the matrices with rows
`a, 1` and `0, -a` are no doubles unless the product of the `4 a² + 1` is a square. -/
theorem isSquare_prod_of_witt_double {o : Type*} [Fintype o] [DecidableEq o] (a : o → ℤ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℚ) (hX : (X + Xᵀ).det ≠ 0)
    (h : HasMetaboliser (Matrix.toBilin'
      (fromBlocks ((blockDiagonal' fun i => twist (a i) (-a i)).map (Int.cast : ℤ → ℚ)) 0 0
        (-fromBlocks X 0 0 X)))) :
    IsSquare (∏ i, (4 * (a i).natAbs ^ 2 + 1)) := by
  obtain ⟨r, hr⟩ := isSquare_abs_det_of_hasMetaboliser h
  set H := (blockDiagonal' fun i => twist (a i) (-a i)).map (Int.cast : ℤ → ℚ) with hH
  have e1 : (fromBlocks H 0 0 (-fromBlocks X 0 0 X)) + (fromBlocks H 0 0 (-fromBlocks X 0 0 X))ᵀ =
      fromBlocks (H + Hᵀ) 0 0 (-fromBlocks (X + Xᵀ) 0 0 (X + Xᵀ)) := by
    simp [fromBlocks_transpose, fromBlocks_add, fromBlocks_neg, add_comm]
  have e2 : |(H + Hᵀ).det| = (∏ i, (4 * (a i).natAbs ^ 2 + 1) : ℕ) := by
    have hblock : (H + Hᵀ).submatrix (Prod.toSigma ∘ Prod.swap) (Prod.toSigma ∘ Prod.swap) =
        blockDiagonal fun i => !![2 * (a i : ℚ), 1; 1, -(2 * (a i : ℚ))] := by
      rw [hH, blockDiagonal'_map _ _ Int.cast_zero, blockDiagonal'_transpose,
        ← blockDiagonal'_add, blockDiagonal'_submatrix_eq_blockDiagonal]
      congr 1
      funext i
      ext p q
      fin_cases p <;> fin_cases q <;> simp [twist] <;> ring
    have hdet : (H + Hᵀ).det =
        ((H + Hᵀ).submatrix ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd o (Fin 2)).symm)
          ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd o (Fin 2)).symm)).det :=
      (det_submatrix_equiv_self _ _).symm
    rw [hdet]
    erw [hblock]
    rw [det_blockDiagonal, Finset.abs_prod, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hnn : ((a i).natAbs : ℚ) ^ 2 = (a i : ℚ) ^ 2 := by
      rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    push_cast
    rw [hnn, det_fin_two_of, abs_of_nonpos (by nlinarith [sq_nonneg (a i : ℚ)])]
    ring
  rw [e1, det_fromBlocks_zero₁₂, det_neg, det_fromBlocks_zero₁₂, abs_mul, e2, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul, abs_mul_self] at hr
  rw [← Rat.isSquare_natCast_iff]
  refine ⟨r / (X + Xᵀ).det, ?_⟩
  field_simp
  linear_combination hr

/-- **A family of classes of order two.**  Two copies of each matrix are metabolic, and the sum
of finitely many, at least one, is no double of a rational form. -/
theorem exists_orderTwo_family :
    ∃ a : ℕ → ℤ,
      (∀ k, HasMetaboliser (Matrix.toBilin'
        ((blockDiagonal' fun _ : Fin 2 => twist (a k) (-a k)).map (Int.cast : ℤ → ℚ)))) ∧
      ∀ s : Finset ℕ, s.Nonempty → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℚ),
        (X + Xᵀ).det ≠ 0 → ¬ HasMetaboliser (Matrix.toBilin'
          (fromBlocks ((blockDiagonal' fun i : s => twist (a i) (-a i)).map (Int.cast : ℤ → ℚ))
            0 0 (-fromBlocks X 0 0 X))) := by
  -- each number is the product of the earlier `4 a² + 1`
  obtain ⟨P, hP0, hP⟩ : ∃ P : ℕ → ℕ, P 0 = 1 ∧ ∀ k, P (k + 1) = P k * (4 * P k ^ 2 + 1) :=
    ⟨fun k => Nat.rec 1 (fun _ p => p * (4 * p ^ 2 + 1)) k, rfl, fun _ => rfl⟩
  have hdvd : ∀ {i j}, i ≤ j → P i ∣ P j := fun {i j} h => by
    induction h with
    | refl => exact dvd_rfl
    | step _ ih => exact ih.trans (hP _ ▸ Nat.dvd_mul_right _ _)
  have hpos : ∀ k, 0 < P k := fun k => by
    induction k with
    | zero => exact hP0.symm ▸ Nat.one_pos
    | succ k ih => exact hP k ▸ Nat.mul_pos ih (Nat.succ_pos _)
  have hcop : ∀ {i j}, i < j → Nat.Coprime (4 * P i ^ 2 + 1) (4 * P j ^ 2 + 1) := fun {i j} h => by
    have h1 : 4 * P i ^ 2 + 1 ∣ P j := (Nat.dvd_mul_left _ (P i)).trans (hP i ▸ hdvd (i := i + 1) h)
    obtain ⟨c, hc⟩ := h1
    rw [hc, show 4 * ((4 * P i ^ 2 + 1) * c) ^ 2 + 1 =
      1 + (4 * P i ^ 2 + 1) * (4 * (4 * P i ^ 2 + 1) * c ^ 2) by ring]
    exact (Nat.coprime_add_mul_left_right _ _ _).2 (Nat.coprime_one_right _)
  refine ⟨fun k => (P k : ℤ),
    fun k => hasMetaboliser_two_twist (Int.natCast_ne_zero.2 (hpos k).ne'),
    fun s hs ι _ _ X hX h => ?_⟩
  have hsq := isSquare_prod_of_witt_double (fun i : s => (P i : ℤ)) X hX h
  simp only [Int.natAbs_natCast] at hsq
  rw [Finset.prod_coe_sort s fun i => 4 * P i ^ 2 + 1] at hsq
  have hk := s.max'_mem hs
  rw [← Finset.mul_prod_erase _ _ hk] at hsq
  obtain ⟨c, hc⟩ := hsq
  have hc' : Nat.Coprime (4 * P (s.max' hs) ^ 2 + 1)
      (∏ i ∈ s.erase (s.max' hs), (4 * P i ^ 2 + 1)) := by
    refine Nat.coprime_prod_right_iff.2 fun i hi => (hcop ?_).symm
    exact lt_of_le_of_ne (s.le_max' _ (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi)
  obtain ⟨d, hd⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.2 hc') (k := 2)
    (hc.trans (sq c).symm)
  rcases Nat.lt_or_ge d (2 * P (s.max' hs) + 1) with hlt | hge
  · nlinarith [Nat.mul_le_mul (Nat.lt_succ_iff.1 hlt) (Nat.lt_succ_iff.1 hlt)]
  · nlinarith [Nat.mul_le_mul hge hge, hpos (s.max' hs)]

end AlgConc.Witness
