/-
The reduced norm of an order in a central simple algebra.
-/
import Canon.Lemmas.ComplementaryLemmas.CentralSimple.SeparablyClosed
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# The reduced norm form of an order

Let `O` be an integrally closed domain with fraction field `F`, and `D` a finite `O`-algebra that
becomes a central simple algebra of degree `n` over `F`. Over the separable closure of `F` it
becomes an algebra of matrices. The determinant of a linear combination of elements of `D`, with
indeterminates for coefficients, is invariant under the Galois group and integral over `O`. So it is
a polynomial over `O`.

* `ComplementaryLemmas.CentralSimple.isIntegral_det`: the determinant of an integral matrix is integral.
* `ComplementaryLemmas.CentralSimple.det_sum_smul_algEquiv`: automorphisms of the algebra of matrices over
  a field keep the determinants of linear combinations.
* `ComplementaryLemmas.CentralSimple.exists_map_eq_det`: the theorem.
-/

open Module TensorProduct MvPolynomial

namespace ComplementaryLemmas.CentralSimple

/-- The determinant of a matrix over an algebraically closed field that is integral over a ring is
integral over it. -/
theorem isIntegral_det_of_isAlgClosed {R L : Type*} [CommRing R] [Field L] [IsAlgClosed L]
    [Algebra R L] {n : ℕ} {M : Matrix (Fin n) (Fin n) L} (h : IsIntegral R M) :
    IsIntegral R M.det := by
  obtain ⟨p, hp, hp0⟩ := h
  rw [Matrix.det_eq_prod_roots_charpoly]
  refine IsIntegral.multiset_prod fun μ hμ => ⟨p, hp, ?_⟩
  have h1 : (Matrix.toLin' M).charpoly.IsRoot μ := by
    rw [← LinearMap.charpoly_toMatrix (Matrix.toLin' M) (Pi.basisFun L (Fin n)),
      LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
    exact Polynomial.isRoot_of_mem_roots hμ
  have h2 : (minpoly L M).IsRoot μ := by
    rw [← Matrix.minpoly_toLin']
    exact Module.End.isRoot_of_hasEigenvalue
      ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).2 h1)
  have h3 : minpoly L M ∣ p.map (algebraMap R L) := minpoly.dvd L M (by
    rw [Polynomial.aeval_map_algebraMap]
    exact hp0)
  have h4 := h2.dvd h3
  rwa [Polynomial.IsRoot.def, Polynomial.eval_map] at h4

/-- The determinant of a matrix over a domain that is integral over a ring is integral over it. -/
theorem isIntegral_det {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    [Algebra R S] {n : ℕ} {M : Matrix (Fin n) (Fin n) S} (h : IsIntegral R M) :
    IsIntegral R M.det := by
  let L := AlgebraicClosure (FractionRing S)
  have hinj : Function.Injective (algebraMap S L) := by
    rw [IsScalarTower.algebraMap_eq S (FractionRing S) L]
    exact (algebraMap (FractionRing S) L).injective.comp (IsFractionRing.injective S _)
  have h1 : IsIntegral R (M.map (algebraMap S L)) :=
    h.map ((IsScalarTower.toAlgHom R S L).mapMatrix (m := Fin n))
  have h2 := isIntegral_det_of_isAlgClosed h1
  have h3 : (M.map (algebraMap S L)).det = algebraMap S L M.det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rw [h3] at h2
  exact (isIntegral_algebraMap_iff hinj).1 h2

/-- The determinant of a linear combination of matrices, with indeterminates for coefficients, under
a homomorphism of the scalars. -/
theorem map_det_sum_smul {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) {n m : ℕ}
    (a : Fin m → Matrix (Fin n) (Fin n) S) :
    (∑ i, (X i : MvPolynomial (Fin m) S) • (a i).map (C (σ := Fin m))).det.map f =
      (∑ i, (X i : MvPolynomial (Fin m) T) • ((a i).map f).map (C (σ := Fin m))).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, map_sum, map_mul, map_X, map_C]

/-- Automorphisms of the algebra of matrices over a field keep the determinants of linear
combinations, with indeterminates for coefficients. -/
theorem det_sum_smul_algEquiv {K : Type*} [Field K] {n m : ℕ}
    (w : Matrix (Fin n) (Fin n) K ≃ₐ[K] Matrix (Fin n) (Fin n) K)
    (a : Fin m → Matrix (Fin n) (Fin n) K) :
    (∑ i, (X i : MvPolynomial (Fin m) K) • (w (a i)).map (C (σ := Fin m))).det =
      (∑ i, (X i : MvPolynomial (Fin m) K) • (a i).map (C (σ := Fin m))).det := by
  obtain ⟨T, hT⟩ := AlgEquiv.eq_linearEquivConjAlgEquiv
    ((Matrix.toLinAlgEquiv'.symm.trans w).trans (Matrix.toLinAlgEquiv' (R := K) (n := Fin n)))
  let M := LinearMap.toMatrix' T.toLinearMap
  let N := LinearMap.toMatrix' T.symm.toLinearMap
  have hMN : M * N = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id]
  have hw : ∀ A, w A = M * A * N := fun A => by
    have h := congrArg LinearMap.toMatrix' (DFunLike.congr_fun hT (Matrix.toLinAlgEquiv' A))
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
      LinearEquiv.conjAlgEquiv_apply, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp] at h
    refine (LinearMap.toMatrix'_toLin' _).symm.trans (h.trans ?_)
    rw [← Matrix.mul_assoc]
    exact congrArg (M * · * N) (LinearMap.toMatrix'_toLin' A)
  have h1 : (M.map (C (σ := Fin m))).det * (N.map C).det = 1 := by
    rw [← Matrix.det_mul, ← Matrix.map_mul, hMN, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.det_one]
  have h2 : ∑ i, (X i : MvPolynomial (Fin m) K) • (w (a i)).map (C (σ := Fin m)) =
      M.map C * (∑ i, (X i : MvPolynomial (Fin m) K) • (a i).map C) * N.map C := by
    simp only [hw, Matrix.map_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  rw [h2, Matrix.det_mul, Matrix.det_mul, mul_right_comm, h1, one_mul]

section Descent

variable {O E D : Type*} [CommRing O] [Field E] [Algebra O E] [Ring D] [Algebra O D] {n m : ℕ}

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- The determinant of a linear combination of elements of a finite algebra, with indeterminates for
coefficients, is integral. -/
theorem isIntegral_coeff_det_sum_smul [Module.Finite O D] (v : D →ₐ[O] Matrix (Fin n) (Fin n) E)
    (b : Fin m → D) (k : Fin m →₀ ℕ) :
    IsIntegral O ((∑ i, (X i : MvPolynomial (Fin m) E) • (v (b i)).map C).det.coeff k) := by
  refine MvPolynomial.isIntegral_iff_isIntegral_coeff.1 (isIntegral_det ?_) k
  let ψ : D →ₐ[O] Matrix (Fin n) (Fin n) (MvPolynomial (Fin m) E) :=
    ((Algebra.ofId E (MvPolynomial (Fin m) E)).restrictScalars O).mapMatrix.comp v
  let φ : MvPolynomial (Fin m) O ⊗[O] D →ₐ[MvPolynomial (Fin m) O]
      Matrix (Fin n) (Fin n) (MvPolynomial (Fin m) E) :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) ψ fun p d => Algebra.commutes p (ψ d)
  have h1 : IsIntegral (MvPolynomial (Fin m) O) (∑ i, (X i : MvPolynomial (Fin m) O) ⊗ₜ[O] b i) :=
    IsIntegral.of_finite _ _
  have h2 := h1.map φ
  rw [map_sum] at h2
  convert h2 using 2 with i
  refine Eq.trans ?_ (Algebra.TensorProduct.lift_tmul _ _ _ _ _).symm
  rw [Algebra.ofId_apply, ← Algebra.smul_def, ← algebraMap_smul (MvPolynomial (Fin m) E)
    (X i : MvPolynomial (Fin m) O), MvPolynomial.algebraMap_def, map_X]
  rfl

variable {F : Type*} [Field F] [Algebra O F] [Algebra F E] [IsScalarTower O F E]

/-- If an algebra becomes an algebra of matrices over a Galois extension of a field, the determinant
of a linear combination of its elements has coefficients in the field. -/
theorem coeff_det_sum_smul_mem_range [IsGalois F E]
    (e : E ⊗[O] D ≃ₐ[E] Matrix (Fin n) (Fin n) E) (b : Fin m → D) (k : Fin m →₀ ℕ) :
    (∑ i, (X i : MvPolynomial (Fin m) E) • (e (1 ⊗ₜ b i)).map C).det.coeff k ∈
      Set.range (algebraMap F E) := by
  refine (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun σ => ?_
  let s : E ⊗[O] D ≃ₐ[O] E ⊗[O] D :=
    Algebra.TensorProduct.congr (σ.symm.restrictScalars O) AlgEquiv.refl
  let W : Matrix (Fin n) (Fin n) E ≃+* Matrix (Fin n) (Fin n) E :=
    e.symm.toRingEquiv.trans (s.toRingEquiv.trans (e.toRingEquiv.trans σ.toRingEquiv.mapMatrix))
  have hW : ∀ A, W A = (e (s (e.symm A))).map σ := fun A => rfl
  have hs : ∀ (c : E) (d : D), s (c ⊗ₜ[O] d) = σ.symm c ⊗ₜ[O] d := fun c d => rfl
  have hc : ∀ c : E, W (algebraMap E _ c) = algebraMap E _ c := fun c => by
    rw [hW, AlgEquiv.commutes, Algebra.TensorProduct.algebraMap_apply, hs,
      Algebra.algebraMap_self_apply, ← Algebra.algebraMap_self_apply (σ.symm c),
      ← Algebra.TensorProduct.algebraMap_apply, AlgEquiv.commutes]
    ext i j
    rw [Matrix.map_apply, Matrix.algebraMap_matrix_apply, Matrix.algebraMap_matrix_apply]
    split_ifs
    · exact σ.apply_symm_apply c
    · exact map_zero σ
  have h1 := det_sum_smul_algEquiv (AlgEquiv.ofRingEquiv (f := W) hc) fun i => e (1 ⊗ₜ[O] b i)
  have h2 : ∀ i, AlgEquiv.ofRingEquiv (f := W) hc (e (1 ⊗ₜ[O] b i)) =
      (e (1 ⊗ₜ[O] b i)).map (σ : E →+* E) := fun i => by
    refine (hW _).trans ?_
    rw [AlgEquiv.symm_apply_apply, hs, map_one]
    rfl
  simp only [h2] at h1
  rw [← map_det_sum_smul] at h1
  have h3 := congrArg (coeff k) h1
  rwa [coeff_map] at h3

/-- If a finite algebra over an integrally closed domain becomes an algebra of matrices over a
Galois extension of the fraction field, the determinant of a linear combination of its elements has
coefficients in the domain. -/
theorem exists_map_eq_det_of_isGalois [IsDomain O] [IsIntegrallyClosed O] [IsFractionRing O F]
    [IsGalois F E] [Module.Finite O D] (e : E ⊗[O] D ≃ₐ[E] Matrix (Fin n) (Fin n) E)
    (b : Fin m → D) : ∃ P : MvPolynomial (Fin m) O, P.map (algebraMap O E) =
      (∑ i, (X i : MvPolynomial (Fin m) E) • (e (1 ⊗ₜ b i)).map C).det := by
  refine MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun c hc => ?_
  obtain ⟨k, -, rfl⟩ := mem_coeffs_iff.1 hc
  obtain ⟨x, hx⟩ := coeff_det_sum_smul_mem_range (F := F) e b k
  have h1 := isIntegral_coeff_det_sum_smul ((e.toAlgHom.restrictScalars O).comp
    (Algebra.TensorProduct.includeRight : D →ₐ[O] E ⊗[O] D)) b k
  have h2 : IsIntegral O (algebraMap F E x) := hx ▸ h1
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1
    ((isIntegral_algebraMap_iff (algebraMap F E).injective).1 h2)
  exact ⟨y, by rw [IsScalarTower.algebraMap_apply O F E, hy, hx]⟩

end Descent

/-- The base change of an algebra in two steps. -/
theorem exists_algEquiv_baseChange_baseChange (R S A B : Type*) [CommRing R] [CommRing S]
    [CommRing A] [Ring B] [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A]
    [Algebra R B] :
    ∃ u : A ⊗[R] B ≃ₐ[A] A ⊗[S] (S ⊗[R] B), ∀ a b, u (a ⊗ₜ b) = a ⊗ₜ (1 ⊗ₜ b) :=
  ⟨AlgEquiv.ofLinearEquiv (AlgebraTensorModule.cancelBaseChange R S A A B).symm
    (by simp [Algebra.TensorProduct.one_def])
    (LinearMap.map_mul_of_map_mul_tmul fun _ _ _ _ => by simp), fun _ _ => rfl⟩

/-- If an algebra becomes an algebra of matrices over a field, it does so over every extension. -/
theorem exists_algEquiv_matrix_extension {O E L D : Type*} [CommRing O] [Field E] [Field L]
    [Algebra O E] [Algebra E L] [Algebra O L] [IsScalarTower O E L] [Ring D] [Algebra O D] {n : ℕ}
    (e : E ⊗[O] D ≃ₐ[E] Matrix (Fin n) (Fin n) E) :
    ∃ u : L ⊗[O] D ≃ₐ[L] Matrix (Fin n) (Fin n) L,
      ∀ d, u (1 ⊗ₜ d) = (e (1 ⊗ₜ d)).map (algebraMap E L) := by
  let t : L ⊗[E] Matrix (Fin n) (Fin n) E ≃ₐ[L] Matrix (Fin n) (Fin n) L :=
    AlgEquiv.ofRingEquiv (f := (matrixEquivTensor (Fin n) E L).symm.toRingEquiv) fun r => by
      refine (matrixEquivTensor_apply_symm _ _ _ _ _).trans ?_
      rw [Matrix.map_one _ (map_zero _) (map_one _), Algebra.algebraMap_self_apply,
        Algebra.algebraMap_eq_smul_one]
  obtain ⟨c, hc⟩ := exists_algEquiv_baseChange_baseChange O E L D
  refine ⟨c.trans ((Algebra.TensorProduct.congr AlgEquiv.refl e).trans t), fun d => ?_⟩
  rw [AlgEquiv.trans_apply, hc]
  exact (matrixEquivTensor_apply_symm _ _ _ _ _).trans (one_smul L _)

/-- **The reduced norm form of an order.** Let `O` be an integrally closed domain, and `D` a finite
`O`-algebra that becomes a central simple algebra of degree `n` over the fraction field. Over the
algebraic closure `D` becomes an algebra of matrices, and the determinant of a linear combination of
elements of `D`, with indeterminates for coefficients, is a polynomial over `O`. -/
theorem exists_map_eq_det (O : Type*) {D : Type*} [CommRing O] [IsDomain O] [IsIntegrallyClosed O]
    [Ring D] [Algebra O D] [Module.Finite O D] [IsSimpleRing (FractionRing O ⊗[O] D)]
    [Algebra.IsCentral (FractionRing O) (FractionRing O ⊗[O] D)] {n m : ℕ}
    (hn : finrank (FractionRing O) (FractionRing O ⊗[O] D) = n ^ 2) (b : Fin m → D) :
    ∃ (P : MvPolynomial (Fin m) O)
      (u : AlgebraicClosure (FractionRing O) ⊗[O] D ≃ₐ[AlgebraicClosure (FractionRing O)]
        Matrix (Fin n) (Fin n) (AlgebraicClosure (FractionRing O))),
      P.map (algebraMap O (AlgebraicClosure (FractionRing O))) =
        (∑ i, (X i : MvPolynomial (Fin m) (AlgebraicClosure (FractionRing O))) •
          (u (1 ⊗ₜ b i)).map C).det := by
  let F := FractionRing O
  let E := SeparableClosure F
  have : IsScalarTower O E (AlgebraicClosure F) := IsScalarTower.to₁₃₄ O F E (AlgebraicClosure F)
  have := isSimpleRing_baseChange F E (F ⊗[O] D)
  have := isCentral_baseChange F E (F ⊗[O] D)
  obtain ⟨r, -, ⟨e⟩⟩ := exists_algEquiv_matrix_of_isSepClosed E (E ⊗[F] (F ⊗[O] D))
  obtain rfl : r = n := by
    have h := e.toLinearEquiv.finrank_eq
    rw [Module.finrank_baseChange, Module.finrank_matrix, Fintype.card_fin, finrank_self, mul_one,
      ← pow_two, hn] at h
    exact (Nat.pow_left_injective (by norm_num) h).symm
  obtain ⟨c, -⟩ := exists_algEquiv_baseChange_baseChange O F E D
  obtain ⟨P, hP⟩ := exists_map_eq_det_of_isGalois (F := F) (c.trans e) b
  obtain ⟨u, hu⟩ := exists_algEquiv_matrix_extension (L := AlgebraicClosure F) (c.trans e)
  refine ⟨P, u, ?_⟩
  simp only [hu]
  rw [← map_det_sum_smul, ← hP, MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq]

end ComplementaryLemmas.CentralSimple
