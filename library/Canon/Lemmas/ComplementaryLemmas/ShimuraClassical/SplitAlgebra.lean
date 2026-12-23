import Canon.Lemmas.Unicity.PrimeSimple
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-!
# Central simple algebras at a complex embedding of the centre

Let `A` be a central simple algebra over a field `K` and `τ : K → ℂ` an embedding. Then `A` has a
representation by complex matrices that spans all matrices and restricts to `τ` on `K`, and it is
unique up to conjugation.
-/

open TensorProduct Module Matrix

namespace ComplementaryLemmas.ShimuraClassical

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] [IsSimpleRing A] [Algebra.IsCentral K A]
  [FiniteDimensional K A]

/-- A central simple algebra stays simple over every extension field. -/
theorem isSimpleRing_baseChange (L : Type*) [Field L] [Algebra K L] : IsSimpleRing (L ⊗[K] A) := by
  classical
  let b := finBasis K A
  have hb : Nonempty (Fin (finrank K A)) := b.index_nonempty
  have : Nontrivial (L ⊗[K] A) := (b.baseChange L).repr.symm.injective.nontrivial
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => or_iff_not_imp_left.2 fun hI => ?_
  obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    by_contra! h
    exact hI (eq_bot_iff.2 fun x hx => by simpa using h x hx)
  obtain ⟨i, hi⟩ : ∃ i, (b.baseChange L).repr x i ≠ 0 := by
    by_contra! h
    exact hx0 ((b.baseChange L).repr.injective (by ext i; simpa using h i))
  obtain ⟨S, hS⟩ := Unicity.exists_finset_sum_mul_mul_eq K A ((b.coord i).smulRight (1 : A))
  have key : ∀ y : L ⊗[K] A, ∑ p ∈ S, (1 ⊗ₜ p.1) * y * (1 ⊗ₜ p.2) =
      ((b.baseChange L).repr y i) ⊗ₜ 1 := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul l a =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      rw [← TensorProduct.tmul_sum, ← hS a]
      rw [LinearMap.smulRight_apply, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      simp [Algebra.smul_def]
    | add y z hy hz =>
      simp only [mul_add, add_mul, Finset.sum_add_distrib, hy, hz, map_add, Finsupp.add_apply,
        TensorProduct.add_tmul]
  have h1 : ((b.baseChange L).repr x i) ⊗ₜ[K] (1 : A) ∈ I := by
    rw [← key]
    exact sum_mem fun p _ => I.mul_mem_right _ _ (I.mul_mem_left _ _ hxI)
  have h2 := I.mul_mem_left (((b.baseChange L).repr x i)⁻¹ ⊗ₜ 1) _ h1
  rw [Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ hi, one_mul,
    ← Algebra.TensorProduct.one_def] at h2
  exact eq_top_iff.2 fun y _ => by simpa using I.mul_mem_left y _ h2

/-- A central simple algebra over `K` has, for every embedding `τ : K → ℂ`, a representation by
complex matrices that is `τ` on `K` and whose values span all matrices. -/
theorem exists_complexMatrixRep (τ : K →+* ℂ) : ∃ (n : ℕ) (ρ : A →+* Matrix (Fin n) (Fin n) ℂ),
    (∀ k, ρ (algebraMap K A k) = τ k • 1) ∧ Submodule.span ℂ (Set.range ρ) = ⊤ ∧
      n ^ 2 = finrank K A := by
  let := τ.toAlgebra
  have := isSimpleRing_baseChange (K := K) (A := A) ℂ
  obtain ⟨n, -, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed ℂ (ℂ ⊗[K] A)
  refine ⟨n, (e : ℂ ⊗[K] A →+* _).comp (Algebra.TensorProduct.includeRight : A →ₐ[K] ℂ ⊗[K] A),
    fun k => ?_, eq_top_iff.2 fun M _ => ?_, ?_⟩
  · have h : (1 : ℂ) ⊗ₜ[K] algebraMap K A k = algebraMap ℂ (ℂ ⊗[K] A) (τ k) := by
      rw [Algebra.algebraMap_eq_smul_one k, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        Algebra.smul_def, mul_one]
      rfl
    change e ((1 : ℂ) ⊗ₜ[K] algebraMap K A k) = _
    rw [h, e.commutes, Algebra.algebraMap_eq_smul_one]
  · obtain ⟨y, rfl⟩ := e.surjective M
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul z a =>
      have h : z ⊗ₜ[K] a = z • ((1 : ℂ) ⊗ₜ[K] a) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    | add y z hy hz => rw [map_add]; exact add_mem (hy trivial) (hz trivial)
  · rw [← finrank_baseChange (R := ℂ), e.toLinearEquiv.finrank_eq, finrank_matrix, Fintype.card_fin,
      finrank_self, mul_one, sq]

section Representation

variable {N N' : Type*} [Fintype N] [DecidableEq N] [Fintype N'] [DecidableEq N'] {τ : K →+* ℂ}

omit [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K A] in
/-- A representation of `A` by complex matrices that is `τ` on `K` extends to `ℂ ⊗ A`. -/
theorem exists_algHom_of_complexMatrixRep (ρ : A →+* Matrix N N ℂ)
    (hρ : ∀ k, ρ (algebraMap K A k) = τ k • 1) :
    letI := τ.toAlgebra
    ∃ f : ℂ ⊗[K] A →ₐ[ℂ] Matrix N N ℂ, ∀ a, f (1 ⊗ₜ a) = ρ a := by
  let := τ.toAlgebra
  let ρ' : A →ₐ[K] Matrix N N ℂ := { ρ with
    commutes' := fun k => (hρ k).trans (Algebra.algebraMap_eq_smul_one (R := ℂ) _).symm }
  have hcomm : ∀ (z : ℂ) (a : A), Commute (Algebra.ofId ℂ (Matrix N N ℂ) z) (ρ' a) :=
    fun z _ => Algebra.commutes z _
  exact ⟨Algebra.TensorProduct.lift (Algebra.ofId ℂ _) ρ' hcomm, fun a =>
    (Algebra.TensorProduct.lift_tmul _ _ hcomm _ _).trans (by rw [map_one, one_mul]; rfl)⟩

/-- If the values of a representation of `A` by complex `N × N` matrices span all matrices and it is
`τ` on `K`, then `N² = [A : K]`. -/
theorem card_sq_eq_finrank [Nonempty N] {ρ : A →+* Matrix N N ℂ}
    (hρ : ∀ k, ρ (algebraMap K A k) = τ k • 1) (hs : Submodule.span ℂ (Set.range ρ) = ⊤) :
    Fintype.card N ^ 2 = finrank K A := by
  let := τ.toAlgebra
  have := isSimpleRing_baseChange (K := K) (A := A) ℂ
  obtain ⟨f, hf⟩ := exists_algHom_of_complexMatrixRep ρ hρ
  have h1 : LinearMap.range f.toLinearMap = ⊤ := by
    rw [eq_top_iff, ← hs, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact ⟨1 ⊗ₜ a, hf a⟩
  have h2 := (LinearEquiv.ofBijective f.toLinearMap ⟨RingHom.injective f.toRingHom,
    LinearMap.range_eq_top.1 h1⟩).finrank_eq
  rw [← finrank_baseChange (R := ℂ), h2, finrank_matrix, finrank_self, mul_one, sq]

/-- A representation of `A` by complex `N × N` matrices, `N² = [A : K]`, that is `τ` on `K` extends
to an isomorphism of `ℂ ⊗ A` with the matrix algebra. -/
theorem exists_algEquiv_of_complexMatrixRep (hn : Fintype.card N ^ 2 = finrank K A)
    (ρ : A →+* Matrix N N ℂ) (hρ : ∀ k, ρ (algebraMap K A k) = τ k • 1) :
    letI := τ.toAlgebra
    ∃ e : ℂ ⊗[K] A ≃ₐ[ℂ] Matrix N N ℂ, ∀ a, e (1 ⊗ₜ a) = ρ a := by
  let := τ.toAlgebra
  have := isSimpleRing_baseChange (K := K) (A := A) ℂ
  have : Nonempty N := Fintype.card_pos_iff.1 <| Nat.pos_of_ne_zero fun h =>
    (finrank_pos (R := K) (M := A)).ne' (hn.symm.trans (by rw [h, zero_pow two_ne_zero]))
  obtain ⟨f, hf⟩ := exists_algHom_of_complexMatrixRep ρ hρ
  have hfi : Function.Injective f := RingHom.injective f.toRingHom
  refine ⟨AlgEquiv.ofBijective f ⟨hfi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := f.toLinearMap) ?_).1 hfi⟩, hf⟩
  rw [finrank_baseChange, finrank_matrix, finrank_self, mul_one, ← sq, hn]

/-- Two representations of `A` by complex matrices of size `N² = N'² = [A : K]` that are `τ` on `K`
are conjugate. -/
theorem exists_conj_of_complexMatrixRep (hn : Fintype.card N ^ 2 = finrank K A)
    (hn' : Fintype.card N' ^ 2 = finrank K A) (ρ : A →+* Matrix N N ℂ) (ρ' : A →+* Matrix N' N' ℂ)
    (hρ : ∀ k, ρ (algebraMap K A k) = τ k • 1) (hρ' : ∀ k, ρ' (algebraMap K A k) = τ k • 1) :
    ∃ (P : Matrix N' N ℂ) (Q : Matrix N N' ℂ), P * Q = 1 ∧ Q * P = 1 ∧
      ∀ a, ρ' a * P = P * ρ a := by
  let := τ.toAlgebra
  obtain ⟨e, he⟩ := exists_algEquiv_of_complexMatrixRep hn ρ hρ
  obtain ⟨e', he'⟩ := exists_algEquiv_of_complexMatrixRep hn' ρ' hρ'
  obtain ⟨T, hT⟩ := AlgEquiv.eq_linearEquivConjAlgEquiv
    ((Matrix.toLinAlgEquiv' (R := ℂ) (n := N)).symm.trans
      ((e.symm.trans e').trans Matrix.toLinAlgEquiv'))
  refine ⟨LinearMap.toMatrix' T, LinearMap.toMatrix' T.symm, ?_, ?_, fun a => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]
  · have h := DFunLike.congr_fun hT (Matrix.toLinAlgEquiv' (ρ a))
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
    have he1 : e.symm (ρ a) = 1 ⊗ₜ a := by rw [← he, e.symm_apply_apply]
    have h2 : Matrix.toLin' (ρ' a) =
        T.toLinearMap ∘ₗ Matrix.toLin' (ρ a) ∘ₗ T.symm.toLinearMap := by
      rw [← he', ← he1]
      exact (congrArg (fun x => Matrix.toLin' (e' (e.symm x)))
        (Matrix.toLinAlgEquiv'.symm_apply_apply (ρ a)).symm).trans h
    rw [h2, LinearMap.comp_assoc, LinearMap.comp_assoc, LinearEquiv.symm_comp, LinearMap.comp_id]

end Representation

end ComplementaryLemmas.ShimuraClassical
