import Canon.Lemmas.CategoryTheory.IsometryCoordinate
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The Hopf algebra of functions on the isometries of the coordinate spaces

For a rational matrix `J`, the Gram matrix of a pairing of `ℚⁿ`:

* `IsometryPair J M N`: two matrices with entries in a rational algebra that are inverse to each
  other, the first of which preserves the pairing, `Mᵀ * J * M = J`; such pairs are closed under
  homomorphisms of algebras, products and inverses;
* `IsometryAlgebra J`: the quotient of the polynomials in the entries of two matrices `X`, `Y` by
  the entries of `X * Y - 1`, `Y * X - 1` and `Xᵀ * J * X - J`, with its matrices of coordinates
  `isometryX J`, `isometryY J`; a homomorphism of algebras out of it is an isometry pair
  (`isometryLift`, `isometryAlgebra_algHom_ext`);
* it is a Hopf algebra: the comultiplication is the product of matrices, the counit the identity
  matrix and the antipode the inverse matrix.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct

namespace CategoryTheory.IsometryCoordinate

open GeneralLinearCoordinate

variable {n : ℕ}

/-- A pair of matrices `M`, `N` with entries in a commutative rational algebra that are inverse
to each other, the first of which preserves the pairing with Gram matrix `J`:
`M * N = 1 = N * M` and `Mᵀ * J * M = J`. -/
def IsometryPair (J : Matrix (Fin n) (Fin n) ℚ) {R : Type} [Ring R] [Algebra ℚ R]
    (M N : Matrix (Fin n) (Fin n) R) : Prop :=
  M * N = 1 ∧ N * M = 1 ∧ M.transpose * J.map (algebraMap ℚ R) * M = J.map (algebraMap ℚ R)

section Pair

variable {J : Matrix (Fin n) (Fin n) ℚ} {R S : Type} [Ring R] [Algebra ℚ R] [Ring S]
  [Algebra ℚ S]

theorem map_algHom_mul (f : R →ₐ[ℚ] S) (M N : Matrix (Fin n) (Fin n) R) :
    (M * N).map f = M.map f * N.map f :=
  Matrix.map_mul (f := f.toRingHom)

theorem map_algHom_one (f : R →ₐ[ℚ] S) : (1 : Matrix (Fin n) (Fin n) R).map f = 1 :=
  Matrix.map_one f (map_zero f) (map_one f)

theorem map_algHom_gram (f : R →ₐ[ℚ] S) (J : Matrix (Fin n) (Fin n) ℚ) :
    (J.map (algebraMap ℚ R)).map f = J.map (algebraMap ℚ S) := by
  funext i j
  exact f.commutes (J i j)

/-- The identity matrix preserves every pairing. -/
theorem IsometryPair.one (J : Matrix (Fin n) (Fin n) ℚ) (R : Type) [Ring R] [Algebra ℚ R] :
    IsometryPair J (1 : Matrix (Fin n) (Fin n) R) 1 :=
  ⟨Matrix.one_mul 1, Matrix.one_mul 1, by rw [Matrix.transpose_one, Matrix.one_mul,
    Matrix.mul_one]⟩

/-- The image of an isometry under a homomorphism of algebras is an isometry. -/
theorem IsometryPair.map {M N : Matrix (Fin n) (Fin n) R} (h : IsometryPair J M N)
    (f : R →ₐ[ℚ] S) : IsometryPair J (M.map f) (N.map f) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_algHom_mul, h1, map_algHom_one]
  · rw [← map_algHom_mul, h2, map_algHom_one]
  · rw [← map_algHom_gram f J, ← Matrix.transpose_map, ← map_algHom_mul, ← map_algHom_mul, h3]

/-- Two homomorphisms of algebras that agree on the first matrix of an isometry pair agree on
the second. -/
theorem IsometryPair.map_eq_of_map_eq {M N : Matrix (Fin n) (Fin n) R} (h : IsometryPair J M N)
    {f g : R →ₐ[ℚ] S} (hM : M.map f = M.map g) : N.map f = N.map g := by
  have hf := h.map f
  have hg := h.map g
  calc N.map f = (N.map g * M.map g) * N.map f := by rw [hg.2.1, Matrix.one_mul]
    _ = N.map g * (M.map f * N.map f) := by rw [Matrix.mul_assoc, hM]
    _ = N.map g := by rw [hf.1, Matrix.mul_one]

end Pair

section Comm

variable {J : Matrix (Fin n) (Fin n) ℚ} {R : Type} [CommRing R] [Algebra ℚ R]

/-- The product of two isometries is an isometry. -/
theorem IsometryPair.mul {M N M' N' : Matrix (Fin n) (Fin n) R} (h : IsometryPair J M N)
    (h' : IsometryPair J M' N') : IsometryPair J (M * M') (N' * N) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc M', h1', Matrix.one_mul, h1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc N, h2, Matrix.one_mul, h2']
  · have e : (M * M').transpose * J.map (algebraMap ℚ R) * (M * M') =
        M'.transpose * (M.transpose * J.map (algebraMap ℚ R) * M) * M' := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [e, h3, h3']

/-- The inverse of an isometry is an isometry. -/
theorem IsometryPair.symm {M N : Matrix (Fin n) (Fin n) R} (h : IsometryPair J M N) :
    IsometryPair J N M := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h2, h1, ?_⟩
  have key : N.transpose * (M.transpose * J.map (algebraMap ℚ R) * M) * N =
      J.map (algebraMap ℚ R) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, h1,
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
  rw [h3] at key
  exact key

end Comm

section Algebra

variable (J : Matrix (Fin n) (Fin n) ℚ)

/-- The algebra of functions of the isometries of `ℚⁿ` with a pairing of Gram matrix `J`: the
quotient of the polynomials in the entries of two matrices `X`, `Y` by the entries of
`X * Y - 1` and `Y * X - 1`, and then by the entries of `Xᵀ * J * X - J`. -/
def IsometryAlgebra : Type :=
  (Poly n ⧸ Ideal.span (relSet n)) ⧸ Ideal.span (isometrySet J)

instance : CommRing (IsometryAlgebra J) :=
  inferInstanceAs (CommRing ((Poly n ⧸ Ideal.span (relSet n)) ⧸ Ideal.span (isometrySet J)))

instance : Algebra ℚ (IsometryAlgebra J) :=
  inferInstanceAs (Algebra ℚ ((Poly n ⧸ Ideal.span (relSet n)) ⧸ Ideal.span (isometrySet J)))

/-- The quotient map from the functions on the general linear group of `ℚⁿ`. -/
def isometryMk : (Poly n ⧸ Ideal.span (relSet n)) →ₐ[ℚ] IsometryAlgebra J :=
  Ideal.Quotient.mkₐ ℚ (Ideal.span (isometrySet J))

/-- The matrix of coordinates `X` of the algebra of functions of the isometries. -/
def isometryX : Matrix (Fin n) (Fin n) (IsometryAlgebra J) :=
  (coordX n).map (isometryMk J)

/-- The matrix of coordinates `Y` of the inverse, in the algebra of functions of the
isometries. -/
def isometryY : Matrix (Fin n) (Fin n) (IsometryAlgebra J) :=
  ((matY n).map (Ideal.Quotient.mk (Ideal.span (relSet n)))).map (isometryMk J)

/-- The two matrices of coordinates of the algebra of functions of the isometries are an
isometry pair. -/
theorem isometryPair_isometryX : IsometryPair J (isometryX J) (isometryY J) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (map_algHom_mul (isometryMk J) (coordX n)
      ((matY n).map (Ideal.Quotient.mk (Ideal.span (relSet n))))).symm.trans
        ((congrArg (fun M => M.map (isometryMk J)) (mk_matX_mul_matY n)).trans
          (map_algHom_one (isometryMk J)))
  · exact (map_algHom_mul (isometryMk J)
      ((matY n).map (Ideal.Quotient.mk (Ideal.span (relSet n)))) (coordX n)).symm.trans
        ((congrArg (fun M => M.map (isometryMk J)) (mk_matY_mul_matX n)).trans
          (map_algHom_one (isometryMk J)))
  · rw [← sub_eq_zero]
    have h := map_transpose_mul_mul_sub (isometryMk J) J (coordX n)
    refine h.symm.trans ?_
    funext i j
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, j, rfl⟩)

variable {J} {R : Type} [CommRing R] [Algebra ℚ R]

/-- The homomorphism of algebras from the polynomials in the entries of two matrices that sends
the two matrices of variables to `M` and `N`. -/
def polyLift (M N : Matrix (Fin n) (Fin n) R) : Poly n →ₐ[ℚ] R :=
  MvPolynomial.aeval (Sum.elim (fun p => M p.1 p.2) (fun p => N p.1 p.2))

theorem map_polyLift_matX (M N : Matrix (Fin n) (Fin n) R) : (matX n).map (polyLift M N) = M := by
  funext i j
  exact MvPolynomial.aeval_X _ _

theorem map_polyLift_matY (M N : Matrix (Fin n) (Fin n) R) : (matY n).map (polyLift M N) = N := by
  funext i j
  exact MvPolynomial.aeval_X _ _

theorem polyLift_eq_zero {M N : Matrix (Fin n) (Fin n) R} (h1 : M * N = 1) (h2 : N * M = 1) :
    ∀ a ∈ Ideal.span (relSet n), polyLift M N a = 0 := by
  intro a ha
  refine (RingHom.mem_ker (f := (polyLift M N).toRingHom)).1
    ((Ideal.span_le (I := RingHom.ker (polyLift M N).toRingHom)).2 ?_ ha)
  rintro _ ⟨i, j, rfl | rfl⟩
  · refine (RingHom.mem_ker (f := (polyLift M N).toRingHom)).2 ?_
    have h := congrFun (congrFun (map_mul_sub_one (polyLift M N).toRingHom (matX n) (matY n)) i) j
    refine h.trans ?_
    change ((matX n).map (polyLift M N) * (matY n).map (polyLift M N) - 1) i j = 0
    rw [map_polyLift_matX, map_polyLift_matY, h1, sub_self]
    rfl
  · refine (RingHom.mem_ker (f := (polyLift M N).toRingHom)).2 ?_
    have h := congrFun (congrFun (map_mul_sub_one (polyLift M N).toRingHom (matY n) (matX n)) i) j
    refine h.trans ?_
    change ((matY n).map (polyLift M N) * (matX n).map (polyLift M N) - 1) i j = 0
    rw [map_polyLift_matX, map_polyLift_matY, h2, sub_self]
    rfl

/-- The homomorphism of algebras from the functions on the general linear group of `ℚⁿ` that
sends the two matrices of coordinates to two matrices inverse to each other. -/
def coordLift (M N : Matrix (Fin n) (Fin n) R) (h1 : M * N = 1) (h2 : N * M = 1) :
    Poly n ⧸ Ideal.span (relSet n) →ₐ[ℚ] R :=
  Ideal.Quotient.liftₐ (Ideal.span (relSet n)) (polyLift M N) (polyLift_eq_zero h1 h2)

theorem map_coordLift_coordX (M N : Matrix (Fin n) (Fin n) R) (h1 : M * N = 1)
    (h2 : N * M = 1) : (coordX n).map (coordLift M N h1 h2) = M :=
  map_polyLift_matX M N

theorem coordLift_eq_zero {M N : Matrix (Fin n) (Fin n) R} (h : IsometryPair J M N) :
    ∀ a ∈ Ideal.span (isometrySet J), coordLift M N h.1 h.2.1 a = 0 := by
  intro a ha
  refine (RingHom.mem_ker (f := (coordLift M N h.1 h.2.1).toRingHom)).1
    ((Ideal.span_le (I := RingHom.ker (coordLift M N h.1 h.2.1).toRingHom)).2 ?_ ha)
  rintro _ ⟨i, j, rfl⟩
  refine (RingHom.mem_ker (f := (coordLift M N h.1 h.2.1).toRingHom)).2 ?_
  have e := congrFun (congrFun
    (map_transpose_mul_mul_sub (coordLift M N h.1 h.2.1) J (coordX n)) i) j
  refine e.trans ?_
  rw [map_coordLift_coordX, h.2.2, sub_self]
  rfl

/-- The homomorphism of algebras from the functions on the isometries of `ℚⁿ` that sends the
two matrices of coordinates to an isometry pair. -/
def isometryLift (M N : Matrix (Fin n) (Fin n) R) (h : IsometryPair J M N) :
    IsometryAlgebra J →ₐ[ℚ] R :=
  Ideal.Quotient.liftₐ (Ideal.span (isometrySet J)) (coordLift M N h.1 h.2.1)
    (coordLift_eq_zero h)

theorem map_isometryLift_isometryX (M N : Matrix (Fin n) (Fin n) R) (h : IsometryPair J M N) :
    (isometryX J).map (isometryLift M N h) = M :=
  map_polyLift_matX M N

/-- A homomorphism of algebras out of the functions on the isometries of `ℚⁿ` is determined by
the image of the matrix of coordinates. -/
theorem isometryAlgebra_algHom_ext {f g : IsometryAlgebra J →ₐ[ℚ] R}
    (h : (isometryX J).map f = (isometryX J).map g) : f = g := by
  have hY := (isometryPair_isometryX J).map_eq_of_map_eq h
  refine Ideal.Quotient.algHom_ext _ (Ideal.Quotient.algHom_ext _ (poly_algHom_ext ?_ ?_))
  · exact fun i j => congrFun (congrFun h i) j
  · exact fun i j => congrFun (congrFun hY i) j

/-- A homomorphism of algebras out of the functions on the isometries of `ℚⁿ` is determined by
its values at the entries of the matrix of coordinates. -/
theorem isometryAlgebra_algHom_ext' {f g : IsometryAlgebra J →ₐ[ℚ] R}
    (h : ∀ i j, f (isometryX J i j) = g (isometryX J i j)) : f = g :=
  isometryAlgebra_algHom_ext (funext fun i => funext fun j => h i j)

theorem isometryLift_apply (M N : Matrix (Fin n) (Fin n) R) (h : IsometryPair J M N)
    (i j : Fin n) : isometryLift M N h (isometryX J i j) = M i j :=
  congrFun (congrFun (map_isometryLift_isometryX M N h) i) j

end Algebra

section Hopf

variable (J : Matrix (Fin n) (Fin n) ℚ)

/-- The comultiplication of the functions on the isometries of `ℚⁿ`: the product of
matrices. -/
def isometryComul : IsometryAlgebra J →ₐ[ℚ] IsometryAlgebra J ⊗[ℚ] IsometryAlgebra J :=
  isometryLift
    ((isometryX J).map (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ)
        (A := IsometryAlgebra J) (B := IsometryAlgebra J)) *
      (isometryX J).map (Algebra.TensorProduct.includeRight (R := ℚ)
        (A := IsometryAlgebra J) (B := IsometryAlgebra J)))
    ((isometryY J).map (Algebra.TensorProduct.includeRight (R := ℚ)
        (A := IsometryAlgebra J) (B := IsometryAlgebra J)) *
      (isometryY J).map (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ)
        (A := IsometryAlgebra J) (B := IsometryAlgebra J)))
    (((isometryPair_isometryX J).map _).mul ((isometryPair_isometryX J).map _))

/-- The counit of the functions on the isometries of `ℚⁿ`: the identity matrix. -/
def isometryCounit : IsometryAlgebra J →ₐ[ℚ] ℚ :=
  isometryLift 1 1 (IsometryPair.one J ℚ)

/-- The antipode of the functions on the isometries of `ℚⁿ`: the inverse matrix. -/
def isometryAntipode : IsometryAlgebra J →ₐ[ℚ] IsometryAlgebra J :=
  isometryLift (isometryY J) (isometryX J) (isometryPair_isometryX J).symm

theorem isometryComul_apply (i j : Fin n) :
    isometryComul J (isometryX J i j) = ∑ k, isometryX J i k ⊗ₜ[ℚ] isometryX J k j := by
  refine (isometryLift_apply _ _ _ i j).trans ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (isometryX J i k ⊗ₜ[ℚ] (1 : IsometryAlgebra J)) *
    ((1 : IsometryAlgebra J) ⊗ₜ[ℚ] isometryX J k j) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem isometryCounit_apply (i j : Fin n) :
    isometryCounit J (isometryX J i j) = if i = j then 1 else 0 :=
  (isometryLift_apply _ _ _ i j).trans (Matrix.one_apply)

theorem isometryAntipode_apply (i j : Fin n) :
    isometryAntipode J (isometryX J i j) = isometryY J i j :=
  isometryLift_apply _ _ _ i j

instance : Bialgebra ℚ (IsometryAlgebra J) :=
  Bialgebra.ofAlgHom (isometryComul J) (isometryCounit J)
    (isometryAlgebra_algHom_ext' fun i j => by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        isometryComul_apply, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        TensorProduct.sum_tmul, TensorProduct.tmul_sum, Algebra.TensorProduct.assoc_tmul]
      rw [Finset.sum_comm])
    (isometryAlgebra_algHom_ext' fun i j => by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        isometryComul_apply, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        isometryCounit_apply, Algebra.TensorProduct.lid_symm_apply, TensorProduct.ite_tmul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true])
    (isometryAlgebra_algHom_ext' fun i j => by
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        isometryComul_apply, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        isometryCounit_apply, Algebra.TensorProduct.rid_symm_apply, TensorProduct.tmul_ite,
        Finset.sum_ite_eq', Finset.mem_univ, if_true])

theorem comulAlgHom_isometryX (i j : Fin n) :
    Bialgebra.comulAlgHom ℚ (IsometryAlgebra J) (isometryX J i j) =
      ∑ k, isometryX J i k ⊗ₜ[ℚ] isometryX J k j :=
  isometryComul_apply J i j

theorem counitAlgHom_isometryX (i j : Fin n) :
    Bialgebra.counitAlgHom ℚ (IsometryAlgebra J) (isometryX J i j) = if i = j then 1 else 0 :=
  isometryCounit_apply J i j

instance : HopfAlgebra ℚ (IsometryAlgebra J) :=
  HopfAlgebra.ofAlgHom (isometryAntipode J)
    (isometryAlgebra_algHom_ext' fun i j => by
      have h := congrFun (congrFun (isometryPair_isometryX J).2.1 i) j
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      rw [AlgHom.comp_apply, AlgHom.comp_apply, comulAlgHom_isometryX, counitAlgHom_isometryX,
        map_sum]
      refine (Finset.sum_congr rfl fun k _ => (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans
        (congrArg (· * isometryX J k j) (isometryAntipode_apply J i k))).trans (h.trans ?_)
      split_ifs <;> simp)
    (isometryAlgebra_algHom_ext' fun i j => by
      have h := congrFun (congrFun (isometryPair_isometryX J).1 i) j
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      rw [AlgHom.comp_apply, AlgHom.comp_apply, comulAlgHom_isometryX, counitAlgHom_isometryX,
        map_sum]
      refine (Finset.sum_congr rfl fun k _ => (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans
        (congrArg (isometryX J i k * ·) (isometryAntipode_apply J k j))).trans (h.trans ?_)
      split_ifs <;> simp)

end Hopf

end CategoryTheory.IsometryCoordinate

end
