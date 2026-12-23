/-
Independent classes of infinite order in the algebraic concordance group.
-/
import Canon.Knot.LevineTristram.Proofs.Algebra
import Canon.Lemmas.AlgebraicConcordance.WitnessBlocks
import Canon.Lemmas.AlgebraicConcordance.Metabolic

/-!
# Classes of infinite order

At the unit complex number with real part `1 - 1 / (2 N + 1)` the signature of the matrix with
rows `1, 1` and `0, k + 1` is `2` for `N ≤ k` and `0` otherwise.  A metabolic form has signature
`0` where it is nonsingular, so no nontrivial combination of these matrices is metabolic.

## Main results

* `AlgConc.Witness.hermitianSignature_eq_zero_of_hasMetaboliser`: metabolic forms.
* `AlgConc.Witness.eq_zero_of_hasMetaboliser_combination`: the combinations.
-/

open Module Matrix Polynomial
open scoped ComplexConjugate

namespace AlgConc.Witness

/-- The form of an orthogonal sum is the orthogonal sum of the forms. -/
theorem levineTristramForm_blockDiagonal' {o : Type*} [DecidableEq o] {m : o → Type*} (ω : ℂ)
    (M : ∀ i, Matrix (m i) (m i) ℤ) :
    levineTristramForm ω (blockDiagonal' M) =
      blockDiagonal' fun i => levineTristramForm ω (M i) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  rcases eq_or_ne i j with rfl | h
  · simp [levineTristramForm, blockDiagonal'_apply_eq]
  · simp [levineTristramForm, blockDiagonal'_apply_ne _ _ _ h]

/-- The characteristic polynomial of a block diagonal matrix with equal blocks. -/
theorem charpoly_blockDiagonal' {R : Type*} [CommRing R] {o : Type*} [Fintype o] [DecidableEq o]
    {n : Type*} [Fintype n] [DecidableEq n] (M : o → Matrix n n R) :
    (blockDiagonal' M).charpoly = ∏ i, (M i).charpoly := by
  have e : charmatrix (blockDiagonal M) = blockDiagonal fun i => charmatrix (M i) := by
    ext ⟨i, k⟩ ⟨j, l⟩ : 1
    rcases eq_or_ne k l with rfl | h
    · rcases eq_or_ne i j with rfl | h' <;> simp_all
    · simp [blockDiagonal_apply_ne _ _ _ h, h]
  have h : reindex ((Equiv.sigmaEquivProd o n).trans (Equiv.prodComm o n))
      ((Equiv.sigmaEquivProd o n).trans (Equiv.prodComm o n)) (blockDiagonal' M) =
      blockDiagonal M := by
    ext ⟨i, k⟩ ⟨j, l⟩
    rfl
  rw [← charpoly_reindex ((Equiv.sigmaEquivProd o n).trans (Equiv.prodComm o n)), h,
    Matrix.charpoly, e, det_blockDiagonal]
  rfl

/-- The signature is additive on block diagonal matrices. -/
theorem hermitianSignature_blockDiagonal' {o : Type*} [Fintype o] [DecidableEq o]
    {n : Type*} [Fintype n] [DecidableEq n] (M : o → Matrix n n ℂ) :
    (blockDiagonal' M).hermitianSignature = ∑ i, (M i).hermitianSignature := by
  have h : (blockDiagonal' M).charpoly.roots =
      Finset.univ.val.bind fun i => (M i).charpoly.roots := by
    rw [charpoly_blockDiagonal', Polynomial.roots_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => (M i).charpoly_monic.ne_zero
  simp only [hermitianSignature, h, Multiset.filter_bind, Multiset.card_bind,
    Finset.sum_eq_multiset_sum, Nat.cast_multiset_sum, Multiset.map_map]
  exact Multiset.sum_map_sub.symm

/-- A hermitian matrix of size two with negative determinant has signature zero, and one with
positive determinant and positive trace has signature two. -/
theorem hermitianSignature_fin_two {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    (A.det.re < 0 → A.hermitianSignature = 0) ∧
      (0 < A.det.re → 0 < A.trace.re → A.hermitianSignature = 2) := by
  have hd : A.det.re = hA.eigenvalues 0 * hA.eigenvalues 1 := by
    simp [hA.det_eq_prod_eigenvalues, Fin.prod_univ_two]
  have ht : A.trace.re = hA.eigenvalues 0 + hA.eigenvalues 1 := by
    simp [hA.trace_eq_sum_eigenvalues, Fin.sum_univ_two]
  have hr : A.charpoly.roots = {(hA.eigenvalues 0 : ℂ), (hA.eigenvalues 1 : ℂ)} := by
    rw [hA.roots_charpoly_eq_eigenvalues]
    simp [Fin.univ_succ]
  constructor
  · intro h
    rw [hd] at h
    rcases mul_neg_iff.1 h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      simp [hermitianSignature, hr, Multiset.filter_singleton, h0, h1, h0.not_gt, h1.not_gt]
  · intro h h'
    rw [hd] at h
    rw [ht] at h'
    rcases mul_pos_iff.1 h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp [hermitianSignature, hr, Multiset.filter_singleton, h0, h1, h0.not_gt, h1.not_gt]
    · linarith

/-- The signature of the negative of a hermitian matrix. -/
theorem hermitianSignature_neg {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) : (-A).hermitianSignature = -A.hermitianSignature := by
  have h := two_mul_hermitianSignature_eq hA.neg
  rw [realification_neg, signature_neg, ← two_mul_hermitianSignature_eq hA] at h
  omega

/-- A form with a metaboliser has signature zero where it is nonsingular. -/
theorem hermitianSignature_eq_zero_of_hasMetaboliser {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ω : ℂ} {V : Matrix ι ι ℤ}
    (h : HasMetaboliser (Matrix.toBilin' (V.map (Int.cast : ℤ → ℚ))))
    (hdet : (levineTristramForm ω V).det ≠ 0) :
    (levineTristramForm ω V).hermitianSignature = 0 := by
  obtain ⟨L, hL, hdim⟩ := h
  set b := finBasis ℚ L
  let f : (ι → ℚ) →ₗ[ℚ] (ι ⊕ Fin 0 → ℚ) :=
    { toFun := fun v => Sum.elim v 0
      map_add' := fun u v => funext (Sum.rec (fun i => rfl) fun i => i.elim0)
      map_smul' := fun c v => funext (Sum.rec (fun i => rfl) fun i => i.elim0) }
  have hf : Function.Injective f := fun u v e => funext fun i => congrFun e (Sum.inl i)
  have key := abs_hermitianSignature_sub_le_of_isotropic hdet (W := (0 : Matrix (Fin 0) (Fin 0) ℤ))
    (by rw [det_isEmpty]; exact one_ne_zero) (fun a => f (b a))
    ((b.linearIndependent.map' L.subtype L.ker_subtype).map' f (LinearMap.ker_eq_bot.2 hf))
    fun a c => ?_
  · rw [show (levineTristramForm ω (0 : Matrix (Fin 0) (Fin 0) ℤ)).hermitianSignature = 0 by
        simp [hermitianSignature, charpoly_isEmpty], sub_zero, Fintype.card_fin] at key
    rw [finrank_fintype_fun_eq_card] at hdim
    rw [abs_le] at key
    omega
  · have := hL _ (b a).2 _ (b c).2
    rw [Matrix.toBilin'_apply'] at this
    rw [← this]
    simp [f, fromBlocks_map, fromBlocks_mulVec, sumElim_dotProduct_sumElim]

/-- The unit complex number with real part `1 - 1 / (2 N + 1)`. -/
theorem exists_circle_point (N : ℕ) :
    ∃ ω : ℂ, ω * conj ω = 1 ∧ ω.re = 1 - 1 / (2 * (N : ℝ) + 1) := by
  refine ⟨⟨1 - 1 / (2 * (N : ℝ) + 1), √(1 - (1 - 1 / (2 * (N : ℝ) + 1)) ^ 2)⟩, ?_, rfl⟩
  have h0 : (0 : ℝ) < 1 / (2 * (N : ℝ) + 1) := by positivity
  have h1 : 1 / (2 * (N : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [N.cast_nonneg (α := ℝ)]
  have hsq := Real.mul_self_sqrt (show 0 ≤ 1 - (1 - 1 / (2 * (N : ℝ) + 1)) ^ 2 by nlinarith)
  apply Complex.ext <;> simp
  · simp only [one_div] at hsq
    linear_combination hsq
  · ring

/-- The signature and nonsingularity of one genus one matrix at the chosen point. -/
theorem levineTristramForm_twist_one {ω : ℂ} {N : ℕ} (h1 : ω * conj ω = 1)
    (hre : ω.re = 1 - 1 / (2 * (N : ℝ) + 1)) (k : ℕ) :
    (levineTristramForm ω (twist 1 (k + 1))).det ≠ 0 ∧
      (levineTristramForm ω (twist 1 (k + 1))).hermitianSignature = if N ≤ k then 2 else 0 := by
  set A := levineTristramForm ω (twist 1 (k + 1))
  set u : ℝ := 2 / (2 * (N : ℝ) + 1) with hu
  have hu' : ω + conj ω = 2 - (u : ℂ) := by
    rw [Complex.add_conj, hre, hu]
    push_cast
    ring
  have hdet : A.det = ((u * (u * (k + 1) - 1) : ℝ) : ℂ) := by
    rw [det_fin_two]
    simp [A, levineTristramForm, twist]
    linear_combination
      (1 - ((k : ℂ) + 1) * (2 - (ω + conj ω) + (u : ℂ))) * hu' - h1
  have htr : A.trace = ((u * (k + 2) : ℝ) : ℂ) := by
    rw [trace_fin_two]
    simp [A, levineTristramForm, twist]
    linear_combination -((k : ℂ) + 2) * hu'
  have hu0 : 0 < u := by positivity
  obtain ⟨hneg, hpos⟩ := hermitianSignature_fin_two (isHermitian_ltForm ω (twist 1 (k + 1)))
  by_cases h : N ≤ k
  · have hN : (N : ℝ) ≤ k := by exact_mod_cast h
    have hgt : 0 < u * (k + 1) - 1 := by
      rw [hu, div_mul_eq_mul_div, sub_pos, lt_div_iff₀ (by positivity)]
      linarith
    refine ⟨?_, ?_⟩
    · rw [hdet]
      exact_mod_cast (mul_pos hu0 hgt).ne'
    · rw [if_pos h]
      refine hpos ?_ ?_
      · rw [hdet, Complex.ofReal_re]
        exact mul_pos hu0 hgt
      · rw [htr, Complex.ofReal_re]
        positivity
  · have hN : (k : ℝ) + 1 ≤ N := by exact_mod_cast Nat.lt_of_not_le h
    have hlt : u * (k + 1) - 1 < 0 := by
      rw [hu, div_mul_eq_mul_div, sub_neg, div_lt_iff₀ (by positivity)]
      linarith
    refine ⟨?_, ?_⟩
    · rw [hdet]
      exact_mod_cast (mul_neg_of_pos_of_neg hu0 hlt).ne
    · rw [if_neg h]
      refine hneg ?_
      rw [hdet, Complex.ofReal_re]
      exact mul_neg_of_pos_of_neg hu0 hlt

/-- **A family of classes of infinite order.**  A combination of the matrices with rows `1, 1`
and `0, k + 1` that has a metaboliser is trivial. -/
theorem eq_zero_of_hasMetaboliser_combination (s : Finset ℕ) (c : ℕ → ℤ)
    (h : HasMetaboliser (Matrix.toBilin' ((blockDiagonal' fun p : Σ k : s, Fin (c k).natAbs =>
      (c p.1).sign • twist 1 ((p.1 : ℕ) + 1)).map (Int.cast : ℤ → ℚ)))) :
    ∀ k ∈ s, c k = 0 := by
  have hsum : ∀ N : ℕ, ∑ k : s, c k * (if N ≤ (k : ℕ) then 2 else 0) = 0 := by
    intro N
    obtain ⟨ω, h1, hre⟩ := exists_circle_point N
    have hblock : ∀ p : Σ k : s, Fin (c k).natAbs,
        (levineTristramForm ω ((c p.1).sign • twist 1 ((p.1 : ℕ) + 1))).det ≠ 0 ∧
        (levineTristramForm ω ((c p.1).sign • twist 1 ((p.1 : ℕ) + 1))).hermitianSignature =
          (c p.1).sign * if N ≤ (p.1 : ℕ) then 2 else 0 := by
      intro p
      have hc : c p.1 ≠ 0 := fun h0 => by
        have := p.2.isLt
        simp [h0] at this
      obtain ⟨hd, hs⟩ := levineTristramForm_twist_one h1 hre p.1
      rcases lt_or_gt_of_ne hc with hlt | hgt
      · rw [Int.sign_eq_neg_one_of_neg hlt, neg_one_smul, ltForm_neg, det_neg,
          hermitianSignature_neg (isHermitian_ltForm _ _), hs]
        exact ⟨by simpa using hd, by ring⟩
      · rw [Int.sign_eq_one_of_pos hgt, one_smul, one_mul]
        exact ⟨hd, hs⟩
    have hdet : (levineTristramForm ω (blockDiagonal' fun p : Σ k : s, Fin (c k).natAbs =>
        (c p.1).sign • twist 1 ((p.1 : ℕ) + 1))).det ≠ 0 := by
      rw [levineTristramForm_blockDiagonal', det_eq_sign_charpoly_coeff, charpoly_blockDiagonal',
        Polynomial.coeff_zero_prod]
      refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (Finset.prod_ne_zero_iff.2 fun p _ h0 => ?_)
      exact (hblock p).1 (by rw [det_eq_sign_charpoly_coeff, h0, mul_zero])
    have hsig := hermitianSignature_eq_zero_of_hasMetaboliser h hdet
    rw [levineTristramForm_blockDiagonal', hermitianSignature_blockDiagonal',
      Finset.sum_congr rfl fun p _ => (hblock p).2, Fintype.sum_sigma] at hsig
    refine (Finset.sum_congr rfl fun k _ => ?_).trans hsig
    show _ = ∑ _x : Fin (c k).natAbs, (c k).sign * if N ≤ (k : ℕ) then (2 : ℤ) else 0
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    conv_lhs => rw [← Int.sign_mul_natAbs (c k)]
    ring
  intro k hk
  have e := congrArg₂ (· - ·) (hsum k) (hsum (k + 1))
  simp only [← Finset.sum_sub_distrib, sub_zero] at e
  rw [Finset.sum_eq_single ⟨k, hk⟩ (fun j _ hj => ?_) (by simp)] at e
  · simp at e
    omega
  · have hj' : (j : ℕ) ≠ k := fun h' => hj (Subtype.ext h')
    split_ifs <;> simp <;> omega

end AlgConc.Witness
