/-
Corepresentations by matrices and corepresentations on finite-dimensional Hilbert spaces.
-/
import Canon.Lemmas.QuantumGroup.Corep.Coefficient
import Canon.QuantumGroup.Corepresentation
import Canon.StandardForms.CompactQuantumGroup.Corepresentation

/-!
# Corepresentations on finite-dimensional Hilbert spaces

A unitary corepresentation of a compact matrix quantum group on a Hilbert space `H` is a unitary
multiplier of `K(H) ⊗ A`; the library's finite-dimensional ones are matrices over `A`. In an
orthonormal basis the two are the same, with the same intertwiners.

## Main definitions and results

* `Checks.HilbertCorep.toHilbert`: the corepresentation on `H` of a matrix and a basis.
* `Checks.HilbertCorep.isUnitaryCorepresentation_toHilbert`,
  `Checks.HilbertCorep.exists_toHilbert_eq`: these are the unitary corepresentations on `H`.
* `Checks.HilbertCorep.isIntertwiner_toHilbert_iff`,
  `Checks.HilbertCorep.isIrreducibleCorepresentation_toHilbert_iff`: intertwiners, irreducibility.
-/

noncomputable section

open CategoryTheory CompactMatrixQuantumGroup CStarMinTensor InnerProductSpace MultiplierAlgebra
  QuantumCorep StandardForms.CompactQuantumGroup
open scoped InnerProductSpace

universe u

namespace Checks.HilbertCorep

variable {A B H : Type u} [CStarAlgebra A] [CStarAlgebra B] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The element `∑ |b i⟩⟨b j| ⊗ M i j` of `K(H) ⊗ A`, for a matrix `M` over `A` and an orthonormal
basis `b`. -/
def ofMatrix (b : OrthonormalBasis ι ℂ H) (M : Matrix ι ι A) : compactTensor H A :=
  ∑ i, ∑ j, rankOneTmul (b i) (b j) (M i j)

/-- The product of two rank-one tensors. -/
theorem rankOneTmul_mul (x y z w : H) (a c : A) :
    rankOneTmul x y a * rankOneTmul z w c = rankOneTmul x w (⟪y, z⟫_ℂ • (a * c)) := by
  apply Subtype.ext
  simp only [NonUnitalStarSubalgebra.coe_mul, coe_rankOneTmul, tmul_mul_rankOne, rankOne_apply,
    map_smul, smul_apply]
  rw [smul_tmul, tmul_smul]

/-- The tensors with a fixed rank-one operator depend linearly on the other factor. -/
def rankOneTmulHom (x y : H) : A →+ compactTensor H A where
  toFun a := rankOneTmul x y a
  map_zero' := Subtype.ext (by simp [coe_rankOneTmul, tmul])
  map_add' a c := Subtype.ext (by
    simp only [coe_rankOneTmul, NonUnitalStarSubalgebra.coe_add, tmul, TensorProduct.tmul_add,
      map_add])

/-- The elements of matrices multiply as the matrices. -/
theorem ofMatrix_mul (b : OrthonormalBasis ι ℂ H) (M N : Matrix ι ι A) :
    ofMatrix b M * ofMatrix b N = ofMatrix b (M * N) := by
  have hb := orthonormal_iff_ite.1 b.orthonormal
  have h0 : ∀ x y : H, rankOneTmul x y (0 : A) = 0 := fun x y => map_zero (rankOneTmulHom x y)
  rw [ofMatrix, ofMatrix, ofMatrix, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : ∀ l, rankOneTmul (b i) (b l) ((M * N) i l) =
      ∑ j, rankOneTmul (b i) (b l) (M i j * N j l) := fun l =>
    map_sum (rankOneTmulHom (b i) (b l)) _ _
  rw [Finset.sum_congr rfl fun l _ => hs l, Finset.sum_mul]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) Finset.sum_comm
  rw [Finset.mul_sum, Finset.sum_eq_single j]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [rankOneTmul_mul, hb, if_pos rfl, one_smul]
  · intro k _ hk
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [rankOneTmul_mul, hb, if_neg hk.symm, zero_smul, h0]
  · exact fun h => absurd (Finset.mem_univ j) h

omit [DecidableEq ι] in
/-- The element of the adjoint matrix is the adjoint. -/
theorem star_ofMatrix (b : OrthonormalBasis ι ℂ H) (M : Matrix ι ι A) :
    star (ofMatrix b M) = ofMatrix b (star M) := by
  have h : ∀ x y : H, ∀ a : A, star (rankOneTmul x y a) = rankOneTmul y x (star a) := fun x y a =>
    Subtype.ext (by simp only [StarMemClass.coe_star, coe_rankOneTmul, star_tmul, star_rankOne])
  simp only [ofMatrix, star_sum, h, Matrix.star_apply]
  exact Finset.sum_comm

/-- The identity matrix gives the identity multiplier. -/
theorem coe_ofMatrix_one (b : OrthonormalBasis ι ℂ H) :
    ((ofMatrix b (1 : Matrix ι ι A) : compactTensor H A) : 𝓜(ℂ, compactTensor H A)) = 1 := by
  have h1 : ((ofMatrix b (1 : Matrix ι ι A) : compactTensor H A) :
      CStarMinTensor (H →L[ℂ] H) A) = 1 := by
    have h0 : ∀ x y : H, rankOneTmul x y (0 : A) = 0 := fun x y => map_zero (rankOneTmulHom x y)
    have h2 : ofMatrix b (1 : Matrix ι ι A) = ∑ i, rankOneTmul (b i) (b i) 1 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i, Matrix.one_apply_eq]
      · exact fun j _ hj => by rw [Matrix.one_apply_ne hj.symm, h0]
      · exact fun h => absurd (Finset.mem_univ i) h
    rw [h2, AddSubmonoidClass.coe_finsetSum, ← tmul_one_one]
    simp only [coe_rankOneTmul, tmul, ← map_sum, ← TensorProduct.sum_tmul,
      b.sum_rankOne_eq_id]
    rfl
  refine DoubleCentralizer.ext_fst fun x => Subtype.ext ?_
  rw [DoubleCentralizer.coe_fst, ContinuousLinearMap.mul_apply', NonUnitalStarSubalgebra.coe_mul,
    h1, one_mul]
  rfl

/-- The multiplier of a product is the product of the multipliers. -/
theorem coe_ofMatrix_mul (b : OrthonormalBasis ι ℂ H) (M N : Matrix ι ι A) :
    ((ofMatrix b (M * N) : compactTensor H A) : 𝓜(ℂ, compactTensor H A)) =
      ((ofMatrix b M : compactTensor H A) : 𝓜(ℂ, compactTensor H A)) *
        ((ofMatrix b N : compactTensor H A) : 𝓜(ℂ, compactTensor H A)) := by
  rw [← ofMatrix_mul]
  exact map_mul (DoubleCentralizer.coeHom (𝕜 := ℂ) (A := compactTensor H A)) _ _

/-- The multiplier of a matrix is unitary when the matrix is. -/
theorem coe_ofMatrix_mem_unitary (b : OrthonormalBasis ι ℂ H) {M : Matrix ι ι A}
    (hM : M ∈ unitary (Matrix ι ι A)) :
    ((ofMatrix b M : compactTensor H A) : 𝓜(ℂ, compactTensor H A)) ∈
      unitary (𝓜(ℂ, compactTensor H A)) := by
  have hs : star ((ofMatrix b M : compactTensor H A) : 𝓜(ℂ, compactTensor H A)) =
      ((ofMatrix b (star M) : compactTensor H A) : 𝓜(ℂ, compactTensor H A)) := by
    rw [← star_ofMatrix]
    exact (map_star (DoubleCentralizer.coeHom (𝕜 := ℂ) (A := compactTensor H A)) _).symm
  rw [Unitary.mem_iff, hs, ← coe_ofMatrix_mul, ← coe_ofMatrix_mul, (Unitary.mem_iff.1 hM).1,
    (Unitary.mem_iff.1 hM).2, coe_ofMatrix_one]
  exact ⟨rfl, rfl⟩

omit [DecidableEq ι] in
/-- A homomorphism of the coefficients acts on the entries. -/
theorem mapCompact_ofMatrix (b : OrthonormalBasis ι ℂ H) (φ : A →⋆ₐ[ℂ] B) (M : Matrix ι ι A) :
    mapCompact φ (ofMatrix b M) = ofMatrix b (M.map φ) := by
  apply Subtype.ext
  simp only [mapCompact, ofMatrix, AddSubmonoidClass.coe_finsetSum, map_sum, coe_rankOneTmul,
    mapRight_tmul, Matrix.map_apply]

omit [DecidableEq ι] in
/-- The image of the multiplier of a matrix is the multiplier of the image. -/
theorem isMultiplierExtension_ofMatrix (b : OrthonormalBasis ι ℂ H) (φ : A →⋆ₐ[ℂ] B)
    (M : Matrix ι ι A) :
    IsMultiplierExtension φ ((ofMatrix b M : compactTensor H A) : 𝓜(ℂ, compactTensor H A))
      ((ofMatrix b (M.map φ) : compactTensor H B) : 𝓜(ℂ, compactTensor H B)) := by
  have h : ∀ x y : compactTensor H A, mapCompact φ (x * y) = mapCompact φ x * mapCompact φ y :=
    fun x y => Subtype.ext (map_mul (mapRight (H →L[ℂ] H) φ) _ _)
  intro x
  simp only [DoubleCentralizer.coe_fst, DoubleCentralizer.coe_snd, ← mapCompact_ofMatrix]
  exact ⟨(h _ _).symm, (h _ _).symm⟩

omit [DecidableEq ι] in
/-- The coefficients of the multiplier of a matrix. -/
theorem coeff_ofMatrix {e : H} (he : ‖e‖ = 1) (b : OrthonormalBasis ι ℂ H) (M : Matrix ι ι A)
    (ξ η : H) : coeff e ((ofMatrix b M : compactTensor H A) : 𝓜(ℂ, compactTensor H A)) ξ η =
      ∑ i, ∑ j, (⟪ξ, b i⟫_ℂ * ⟪b j, η⟫_ℂ) • M i j := by
  rw [coeff_apply, DoubleCentralizer.coe_fst, ContinuousLinearMap.mul_apply',
    NonUnitalStarSubalgebra.coe_mul, coe_rankOneTmul, entry_mul_rankOne _ _ he, mul_one,
    inner_self_eq_norm_sq_to_K, he]
  simp only [ofMatrix, AddSubmonoidClass.coe_finsetSum, map_sum, coe_rankOneTmul,
    entry_tmul _ _ he, rankOne_apply, inner_smul_right]
  simp [mul_comm]

/-- The coefficients at the basis are the entries. -/
theorem coeff_ofMatrix_basis {e : H} (he : ‖e‖ = 1) (b : OrthonormalBasis ι ℂ H) (M : Matrix ι ι A)
    (i j : ι) : coeff e ((ofMatrix b M : compactTensor H A) : 𝓜(ℂ, compactTensor H A))
      (b i) (b j) = M i j := by
  have hb := orthonormal_iff_ite.1 b.orthonormal
  rw [coeff_ofMatrix he, Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · exact fun l _ hl => by simp [hb, hl]
  · exact fun h => absurd (Finset.mem_univ j) h
  · exact fun k _ hk => Finset.sum_eq_zero fun l _ => by simp [hb, hk.symm]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- On the zero space there is one multiplier. -/
theorem eq_of_subsingleton [Subsingleton H] (v w : 𝓜(ℂ, compactTensor H A)) : v = w := by
  refine DoubleCentralizer.ext_fst fun x => DFunLike.congr_fun (compactTensor_clm_ext
    (S := v.fst) (T := w.fst) fun x y a => ?_) x
  have h : rankOneTmul x y a = 0 := by
    apply Subtype.ext
    rw [coe_rankOneTmul, Subsingleton.elim x 0]
    simp [tmul]
  rw [h, map_zero, map_zero]

omit [DecidableEq ι] in
/-- The coefficients at a basis determine a multiplier. -/
theorem eq_of_coeff {e : H} (he : ‖e‖ = 1) (b : OrthonormalBasis ι ℂ H)
    {v w : 𝓜(ℂ, compactTensor H A)} (h : ∀ i j, coeff e v (b i) (b j) = coeff e w (b i) (b j)) :
    v = w := by
  have h0 : ∀ x, (∀ k, ⟪b k, x⟫_ℂ = 0) → x = 0 := fun x hx => by
    rw [← b.sum_repr' x]
    exact Finset.sum_eq_zero fun k _ => by rw [hx, zero_smul]
  have h1 : ∀ (i : ι) (x : H), coeff e v (b i) x = coeff e w (b i) x := fun i x => by
    rw [← b.sum_repr' x, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul, h]
  have h2 : ∀ x, v.fst (rankOneTmul x e 1) = w.fst (rankOneTmul x e 1) := fun x => by
    rw [fst_col_eq_sum he b.orthonormal fun y hy => by rw [h0 y hy, map_zero, zero_apply],
      fst_col_eq_sum he b.orthonormal fun y hy => by rw [h0 y hy, map_zero, zero_apply]]
    exact Finset.sum_congr rfl fun k _ => by rw [h1]
  refine DoubleCentralizer.ext_fst fun x => DFunLike.congr_fun (compactTensor_clm_ext
    (S := v.fst) (T := w.fst) fun x y a => ?_) x
  rw [rankOneTmul_eq_mul he x y a, v.fst_mul_right, w.fst_mul_right, h2]

variable {n : ℕ} {G : CompactMatrixQuantumGroup.{u} n}

/-- **The corepresentation on a Hilbert space of a matrix.** For a corepresentation `V` by a matrix
and an orthonormal basis `b` of a Hilbert space `H`, the multiplier of `K(H) ⊗ A` with matrix
`V.mat` in the basis `b`. -/
def toHilbert (V : UnitaryCorep G) (b : OrthonormalBasis (Fin V.dim) ℂ H) :
    𝓜(ℂ, compactTensor H G.carrier) :=
  ((ofMatrix b V.mat : compactTensor H G.carrier) : 𝓜(ℂ, compactTensor H G.carrier))

/-- It is a unitary corepresentation. -/
theorem isUnitaryCorepresentation_toHilbert (V : UnitaryCorep G)
    (b : OrthonormalBasis (Fin V.dim) ℂ H) :
    IsUnitaryCorepresentation G.comul (toHilbert V b) := by
  refine ⟨coe_ofMatrix_mem_unitary b V.mat_mem_unitary, _, _,
    isMultiplierExtension_ofMatrix b _ V.mat, isMultiplierExtension_ofMatrix b _ V.mat, ?_⟩
  have h : V.mat.map G.comul = V.mat.map (inl G.carrier G.carrier) *
      V.mat.map (inr G.carrier G.carrier) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, inl_mul_inr, V.comul_mat]
  rw [← coe_ofMatrix_mul, ← h]
  exact isMultiplierExtension_ofMatrix b G.comul V.mat

/-- **Every finite-dimensional unitary corepresentation has a matrix.** A unitary corepresentation
on a Hilbert space with an orthonormal basis `b` is that of a matrix, in the basis `b`. -/
theorem exists_toHilbert_eq {v : 𝓜(ℂ, compactTensor H G.carrier)}
    (hv : IsUnitaryCorepresentation G.comul v) {m : ℕ} (b : OrthonormalBasis (Fin m) ℂ H) :
    ∃ (V : UnitaryCorep G) (h : V.dim = m), toHilbert V (b.reindex (finCongr h.symm)) = v := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · have hm : IsEmpty (Fin m) := ⟨fun i => by
      have := b.orthonormal.1 i
      rw [Subsingleton.elim (b i) 0, norm_zero] at this
      exact zero_ne_one this⟩
    exact ⟨⟨m, 1, one_mem _, fun i => isEmptyElim i⟩, rfl, eq_of_subsingleton _ _⟩
  · obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
    have h0 : ∀ x, (∀ k, ⟪b k, x⟫_ℂ = 0) → x = 0 := fun x hx => by
      rw [← b.sum_repr' x]
      exact Finset.sum_eq_zero fun k _ => by rw [hx, zero_smul]
    have hcol : ∀ x, (∀ k, ⟪b k, x⟫_ℂ = 0) → ∀ k, coeff e v x (b k) = 0 := fun x hx k => by
      rw [h0 x hx, map_zero, zero_apply]
    have hrow : ∀ x, (∀ k, ⟪b k, x⟫_ℂ = 0) → ∀ k, coeff e v (b k) x = 0 := fun x hx k => by
      rw [h0 x hx, map_zero]
    refine ⟨⟨m, .of fun k l => coeff e v (b k) (b l),
      coeffMatrix_mem_unitary he b.orthonormal hcol hrow hv.1,
      comul_coeff he b.orthonormal hcol hv⟩, rfl, eq_of_coeff he b fun i j => ?_⟩
    have hb : b.reindex (finCongr rfl) = b := DFunLike.ext _ _ fun k => by simp
    rw [hb]
    exact coeff_ofMatrix_basis he b _ i j

omit [DecidableEq ι] in
/-- The coefficients of the multiplier of a matrix are the sums of its entries. -/
theorem isMatrixCoefficient_iff (b : OrthonormalBasis ι ℂ H) (M : Matrix ι ι A) (ξ η : H) (a : A) :
    IsMatrixCoefficient ((ofMatrix b M : compactTensor H A) : 𝓜(ℂ, compactTensor H A)) ξ η a ↔
      a = ∑ i, ∑ j, (⟪ξ, b i⟫_ℂ * ⟪b j, η⟫_ℂ) • M i j := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · have hξ : ξ = 0 := Subsingleton.elim _ _
    refine ⟨fun h => by simp [h.2 hξ, hξ], fun h => ⟨fun e => Subtype.ext ?_, fun _ => by
      simp [h, hξ]⟩⟩
    rw [NonUnitalStarSubalgebra.coe_mul, coe_rankOneTmul, coe_rankOneTmul,
      Subsingleton.elim e 0]
    simp [tmul]
  · obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
    rw [← coeff_ofMatrix he]
    refine ⟨eq_coeff_of_isMatrixCoefficient he, ?_⟩
    rintro rfl
    exact isMatrixCoefficient_coeff he ξ η

variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **Intertwiners.** A bounded operator intertwines the corepresentations on Hilbert spaces exactly
when its matrix intertwines the matrices. -/
theorem isIntertwiner_toHilbert_iff (V W : UnitaryCorep G) (b : OrthonormalBasis (Fin V.dim) ℂ H)
    (c : OrthonormalBasis (Fin W.dim) ℂ K) (S : H →L[ℂ] K) :
    IsIntertwiner (toHilbert V b) (toHilbert W c) S ↔
      (.of fun k i => ⟪c k, S (b i)⟫_ℂ) ∈ UnitaryCorep.intertwiners V W := by
  set T : Matrix (Fin W.dim) (Fin V.dim) ℂ := .of fun k i => ⟪c k, S (b i)⟫_ℂ
  let L : Matrix (Fin W.dim) (Fin V.dim) G.carrier := UnitaryCorep.scalarMat T * V.mat
  let R : Matrix (Fin W.dim) (Fin V.dim) G.carrier := W.mat * UnitaryCorep.scalarMat T
  have hL : ∀ k j, L k j = ∑ i, ⟪c k, S (b i)⟫_ℂ • V.mat i j := fun k j =>
    (Matrix.mul_apply ..).trans (Finset.sum_congr rfl fun i _ => (Algebra.smul_def _ _).symm)
  have hR : ∀ k j, R k j = ∑ l, ⟪c l, S (b j)⟫_ℂ • W.mat k l := fun k j =>
    (Matrix.mul_apply ..).trans (Finset.sum_congr rfl fun l _ =>
      (Algebra.commutes _ _).symm.trans (Algebra.smul_def _ _).symm)
  have hX : ∀ ξ η, ∑ i, ∑ j, (⟪ContinuousLinearMap.adjoint S ξ, b i⟫_ℂ * ⟪b j, η⟫_ℂ) • V.mat i j =
      ∑ k, ∑ j, (⟪ξ, c k⟫_ℂ * ⟪b j, η⟫_ℂ) • L k j := by
    intro ξ η
    have hS : ∀ i, ⟪ContinuousLinearMap.adjoint S ξ, b i⟫_ℂ =
        ∑ k, ⟪ξ, c k⟫_ℂ * ⟪c k, S (b i)⟫_ℂ := fun i => by
      rw [ContinuousLinearMap.adjoint_inner_left, c.sum_inner_mul_inner]
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) Finset.sum_comm
    simp only [hL, hS, Finset.smul_sum, smul_smul, Finset.sum_mul, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring_nf
  have hY : ∀ ξ η, ∑ k, ∑ l, (⟪ξ, c k⟫_ℂ * ⟪c l, S η⟫_ℂ) • W.mat k l =
      ∑ k, ∑ j, (⟪ξ, c k⟫_ℂ * ⟪b j, η⟫_ℂ) • R k j := by
    intro ξ η
    have hS : ∀ l, ⟪c l, S η⟫_ℂ = ∑ j, ⟪b j, η⟫_ℂ * ⟪c l, S (b j)⟫_ℂ := fun l => by
      conv_lhs => rw [← b.sum_repr' η, map_sum, inner_sum]
      simp [inner_smul_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hR, hS, Finset.smul_sum, smul_smul, Finset.mul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring_nf
  have hI : IsIntertwiner (toHilbert V b) (toHilbert W c) S ↔ ∀ ξ η,
      ∑ k, ∑ j, (⟪ξ, c k⟫_ℂ * ⟪b j, η⟫_ℂ) • L k j =
        ∑ k, ∑ j, (⟪ξ, c k⟫_ℂ * ⟪b j, η⟫_ℂ) • R k j := by
    refine forall_congr' fun ξ => forall_congr' fun η => ?_
    rw [← hX, ← hY]
    simp only [toHilbert, isMatrixCoefficient_iff]
    exact ⟨fun h => (h _).1 rfl, fun h a => by rw [h]⟩
  have hLR : T ∈ UnitaryCorep.intertwiners V W ↔ L = R := Iff.rfl
  rw [hI, hLR]
  refine ⟨fun h => ?_, fun h ξ η => by rw [h]⟩
  ext k j
  have hc := orthonormal_iff_ite.1 c.orthonormal
  have hb := orthonormal_iff_ite.1 b.orthonormal
  have := h (c k) (b j)
  simpa [hc, hb] using this

/-- **Irreducibility.** The corepresentation on a Hilbert space is irreducible exactly when the one
by matrices is. -/
theorem isIrreducibleCorepresentation_toHilbert_iff (V : UnitaryCorep G)
    (b : OrthonormalBasis (Fin V.dim) ℂ H) :
    IsIrreducibleCorepresentation (toHilbert V b) ↔ V.IsIrreducible := by
  have hb := orthonormal_iff_ite.1 b.orthonormal
  have hd : Nontrivial H ↔ V.dim ≠ 0 := by
    constructor
    · rintro h h0
      have : IsEmpty (Fin V.dim) := by rw [h0]; infer_instance
      obtain ⟨x, hx⟩ := exists_ne (0 : H)
      exact hx (by rw [← b.sum_repr' x, Finset.univ_eq_empty, Finset.sum_empty])
    · exact fun h => ⟨b ⟨0, Nat.pos_of_ne_zero h⟩, 0, b.orthonormal.ne_zero _⟩
  refine and_congr hd ⟨fun h f => ?_, fun h S hS => ?_⟩
  · let T : Matrix (Fin V.dim) (Fin V.dim) ℂ := f.1
    let S : H →L[ℂ] H := ∑ k, ∑ i, T k i • rankOne ℂ (b k) (b i)
    have hS : .of (fun k i => ⟪b k, S (b i)⟫_ℂ) = T := by
      ext k i
      simp [S, sum_apply, inner_sum, inner_smul_right, hb]
    obtain ⟨c, hc⟩ := h S ((isIntertwiner_toHilbert_iff V V b b S).2 (hS ▸ f.2))
    refine ⟨c, Subtype.ext (hS.symm.trans ?_)⟩
    ext k i
    rw [hc]
    have e : ((c • 𝟙 V : V ⟶ V).1 : Matrix (Fin V.dim) (Fin V.dim) ℂ) k i =
        c * (1 : Matrix (Fin V.dim) (Fin V.dim) ℂ) k i := rfl
    rw [e, Matrix.one_apply, ← hb, ← inner_smul_right]
    rfl
  · obtain ⟨c, hc⟩ := h ⟨_, (isIntertwiner_toHilbert_iff V V b b S).1 hS⟩
    refine ⟨c, ContinuousLinearMap.coe_inj.1 (b.toBasis.ext fun i => ?_)⟩
    have e : ∀ k, ⟪b k, S (b i)⟫_ℂ = ⟪b k, c • b i⟫_ℂ := fun k => by
      rw [inner_smul_right, hb, ← Matrix.one_apply]
      exact congrFun (congrFun (congrArg Subtype.val hc) k) i
    simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe]
    rw [← b.sum_repr' (S (b i)), Finset.sum_congr rfl fun k _ => by rw [e k], b.sum_repr']
    rfl

/-- The trivial corepresentation is the identity multiplier. -/
theorem toHilbert_trivial (b : OrthonormalBasis (Fin 1) ℂ H) :
    toHilbert (UnitaryCorep.trivial G) b = 1 :=
  coe_ofMatrix_one b

end Checks.HilbertCorep
